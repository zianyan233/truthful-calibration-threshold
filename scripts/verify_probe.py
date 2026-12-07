"""Check finite calibration certificates by enumerating transcripts with rational masses."""

from collections import defaultdict
from fractions import Fraction as F
from itertools import product
from math import comb, prod


def bernoulli(p, y):
    return p if y else 1 - p


def transcript(reports, outcomes):
    return tuple(zip(reports, outcomes))


def tensor_mass(law, word):
    return prod(law.get(atom, 0) for atom in word)


def check_identity(u, v, a, t):
    """Construct the dual from actual product experiments and predictable gates."""
    assert 0 < u < 1 and u != v and 0 <= v <= 1 and a > 0
    keep = [1 - a * bernoulli(v, y) / bernoulli(u, y) for y in (0, 1)]
    assert all(0 <= p <= 1 for p in keep)

    signed = defaultdict(F)
    honest = defaultdict(F)
    total_weight = F(0)
    for mask in range(1, 2**t):
        forced = [bool(mask & (1 << i)) for i in range(t)]
        last = max(i for i in range(t) if forced[i])
        reports = tuple(v if marker else u for marker in forced)
        deviating = list(reports)
        deviating[last] = u
        weight = a ** sum(forced)
        total_weight += weight
        for bits in product((0, 1), repeat=t):
            mass = weight * prod(bernoulli(p, y) for p, y in zip(reports, bits))
            if not mass:
                continue
            honest_word = transcript(reports, bits)
            honest[honest_word] += mass
            gate = prod(keep[bits[i]] for i in range(last) if not forced[i])
            signed[honest_word] += mass * gate
            signed[transcript(deviating, bits)] -= mass * gate

    base, offline, envelope = {}, {}, {}
    for y in (0, 1):
        pu, pv = bernoulli(u, y), bernoulli(v, y)
        base[u, y] = pu
        offline[u, y] = pu - a * pv
        offline[v, y] = a * pv
        envelope[u, y] = pu
        envelope[v, y] = a * pv
    assert sum(offline.values()) == 1 and sum(envelope.values()) == 1 + a
    assert total_weight == (1 + a) ** t - 1 == sum(honest.values())
    for word in product(offline, repeat=t):
        base_mass = tensor_mass(base, word)
        assert signed[word] == tensor_mass(offline, word) - base_mass
        assert honest[word] == tensor_mass(envelope, word) - base_mass
    return total_weight


def factor(q, r, y):
    return 1 + (r - y) / (1 - min(r, q))


def check_extremizer(q, a, t, shift):
    """Evaluate the primal, including truthful and optimal strategic errors."""
    for p in sorted({F(0), q / 2, q, (1 + q) / 2, F(1)}):
        assert all(factor(q, p, y) >= 0 for y in (0, 1))
        assert sum(bernoulli(p, y) * factor(q, p, y) for y in (0, 1)) == 1

    # An explicit product experiment attains both sides of the online ratio.
    honest = shift + factor(q, F(1), 1) ** t
    strategic = shift + factor(q, q, 1) ** t
    assert honest == shift + 1 and strategic == shift

    base = {(q, 0): 1 - q, (q, 1): q}
    offline = {(q, 0): 1 - q, (q, 1): q - a, (F(1), 1): a}
    calibrated = {(q, 0): (1 - q) / (1 + a), (q, 1): q / (1 + a),
                  (F(1), 1): a / (1 + a)}

    def risk(law):
        return sum(
            tensor_mass(law, word) * (shift + prod(factor(q, *z) for z in word))
            for word in product(law, repeat=t)
        )

    base_risk, calibrated_risk = risk(base), risk(calibrated)
    assert base_risk == calibrated_risk == honest
    gap = risk(offline) - base_risk
    weight = (1 + a) ** t - 1
    assert gap == weight * (honest - strategic)
    alpha = honest / strategic
    assert gap == (1 - 1 / alpha) * ((1 + a) ** t * calibrated_risk - base_risk)
    return gap, alpha


def check_bounded_test(q, t, cutoff):
    """Enumerate the accepting words and their honest probabilities."""
    gap = F(0)
    max_risk = F(0)
    for bits in product((0, 1), repeat=t):
        zeros = bits.count(0)
        if zeros < cutoff or zeros == t:
            continue
        reports = [F(1) if y else q for y in bits]
        mass = prod(bernoulli(p, y) for p, y in zip(reports, bits))
        max_risk = max(max_risk, mass)
        gap += prod(bernoulli(q, y) for y in bits)
    expected_risk = (1 - q) ** cutoff if cutoff < t else F(0)
    assert max_risk == expected_risk
    assert gap == sum(comb(t, k) * (1 - q) ** k * q ** (t - k)
                      for k in range(cutoff, t))
    return gap, max_risk


def check_stopping(q, t, k):
    """Compare a stopped transcript law to its coupling and its signed rows."""
    p = 1 - q
    base = {(q, 0): p, (q, 1): q}
    offline = {(q, 0): p, (F(1), 1): q}
    stopped = defaultdict(F)
    signed = defaultdict(F)
    for bits in product((0, 1), repeat=t):
        zeros = 0
        word = []
        for y in bits:
            word.append((F(1) if y and zeros < k else q, y))
            zeros += 1 - y
        stopped[tuple(word)] += prod(bernoulli(q, y) for y in bits)

    weight = F(0)
    for m in range(t):
        for prefix in product(offline, repeat=m):
            zeros = sum(y == 0 for _, y in prefix)
            if zeros >= k:
                continue
            row_weight = q ** (1 + m - zeros)
            weight += row_weight
            for suffix in product(base, repeat=t - m - 1):
                mass = row_weight * p**zeros * tensor_mass(base, suffix)
                signed[prefix + ((F(1), 1),) + suffix] += mass
                signed[prefix + ((q, 1),) + suffix] -= mass
    atoms = set(base) | set(offline)
    tv = F(0)
    for word in product(atoms, repeat=t):
        assert signed[word] == stopped[word] - tensor_mass(base, word)
        tv += abs(stopped[word] - tensor_mass(offline, word)) / 2
    tail = sum(comb(t - 1, j) * p**j * q**(t - 1 - j) for j in range(k, t))
    assert tv <= tail
    assert weight == q * sum(comb(m, j) * q**(m - j)
                             for m in range(t) for j in range(min(m + 1, k)))
    assert weight <= p**(-k) - 1
    return weight, tail


def main():
    if not __debug__:
        raise RuntimeError("Verification requires enabled assertions. Run without -O.")

    cases = [
        (F(1, 2), F(1), F(1, 2)),
        (F(1, 3), F(1), F(1, 7)),
        (F(1, 3), F(3, 4), F(1, 4)),
        (F(2, 3), F(1, 3), F(1, 5)),
    ]
    print("Exact dual identities on the full four-atom transcript space")
    for u, v, a in cases:
        for t in range(1, 6):
            weight = check_identity(u, v, a, t)
        print(f"u={u} v={v} a={a} T=1..5 words={sum(4**k for k in range(1, 6))}"
              f" signed=OK truthful=OK weight(T=5)={weight}")

    print("Sharp endpoint certificates, shifted score b=2/3")
    for q, a, t in [(F(1, 2), F(1, 2), 1), (F(1, 2), F(1, 2), 4),
                    (F(2, 3), F(2, 3), 5), (F(1, 3), F(1, 7), 5)]:
        gap, alpha = check_extremizer(q, a, t, F(2, 3))
        assert alpha == F(5, 2) and gap == check_identity(q, F(1), a, t)
        if (q, a, t) == (F(1, 2), F(1, 2), 4):
            previous = (1 - q) ** (t - 1) / (q * t)
            assert 1 / gap == F(16, 65) > previous == F(1, 16)
        print(f"q={q} a={a} T={t} gap={gap} advantage=1"
              f" sharp_coefficient={1/gap} alpha={alpha}")

    print("Bounded positive-gap tests")
    for q, t, cutoff in [(F(1, 2), 8, 5), (F(1, 3), 9, 7)]:
        gap, risk = check_bounded_test(q, t, cutoff)
        bounds = []
        for k in range(t + 1):
            weight, tail = check_stopping(q, t, k)
            bounds.append(tail + risk * weight)
        bound = min(bounds)
        assert gap <= bound < 1
        print(f"q={q} T={t} minimum_zeros={cutoff} gap={gap}"
              f" advantage={risk} stopped_upper={bound} best_k={bounds.index(bound)}")


if __name__ == "__main__":
    main()
