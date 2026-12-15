# m1063 — Weak mixing of Sturmian tilings

**Visual proof**

- [m1063: Sturmian tilings are not weakly mixing](https://raw.githubusercontent.com/luiscnoguera/Topology-Open-Problems/b559fea49bc132bfcc30cd46c323187929810e9e/media/proof-series/m1063-visual-proof.mp4)


**Negative in ZFC.** Chapter 46 Question 10, PDF p.474, author manuscript p.4. The [shared complete written proof](../m1060/README.md) constructs a conjugacy with the constant positive roof suspension by continuous real-intercept recovery. Its factor exp(2πis/c) is a nonconstant continuous circle eigenfunction, which excludes topological weak mixing. The conditional follow-up asking about mixing if weak mixing occurs has a false antecedent. Sadun's 2016 plasticity theorem already implies this result; our direct recovery proof avoids Gottschalk–Hedlund. [Lean source](../m1060/SturmianIntercept.lean) and [shared audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49210839124); the circle-factor argument is written. The author manuscript and inventory crosswalk were checked; book PDF screenshot was unavailable.
