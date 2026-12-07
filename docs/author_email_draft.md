**Local email draft**

**To** Anagha Gokul, Jason Hartline, Lunjia Hu, Jonathan Ullman, and Yifan Wu

**Subject** A sharp coefficient for Theorem 5.1 and the truthfulness exponent

Dear Anagha, Jason, Lunjia, Jonathan, and Yifan,

I’ve been working on the rate question raised by your SODA paper, *Truthful Calibration Measures for Sequential Prediction*. Your Corollary 6.6 gives a multiplicative slack exponentially small in a fixed power of the horizon. I obtain the following characterization under your completeness and soundness definitions. For each prescribed nonnegative exponent \(h(T)\), a factor of at most \(1+e^{-h(T)}\) is attainable exactly when \(h(T)=o(T)\).

The positive direction uses your smooth-calibration threshold and squared-loss construction with a threshold chosen for the desired rate. The converse uses a second calibrated law to control the truthful side of the multiplicative comparison. Independent outcomes suffice, even with the two interior report values fixed in advance.

For the offline test pair in your Theorem 5.1, decomposing the distinguishing gap into predictable one-round deviations gives total weight \((1+q)^T-1\). A shifted product score attains equality. For example, at four rounds and \(q=1/2\), the sharp coefficient of the offline gap is \(16/65\), compared with \(1/16\) from your bound.

I would welcome your thoughts on the connection to Appendix B, particularly whether there is an earlier statement of the full sublinear rate or of the converse for two fixed reports.

Best,

Yuanhongde Wang
