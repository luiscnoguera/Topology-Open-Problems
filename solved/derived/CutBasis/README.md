# Weighted cut basis: lossless reverse comparison

Given a metric pair A⊂X, a finite family b_i:A→R of nonnegative cut coordinates with b_i(a)=0 at a common root, chosen oriented edges (u_i,v_i), and nonnegative weights l_i, assume:

- d(u_i,v_i)≤l_i;
- for every f:A→R, f(x)=f(a)+sum_i (f(v_i)-f(u_i)) b_i(x);
- sum_i l_i |b_i(x)-b_i(y)|≤d(x,y).

If T is a cone-linear extension of pseudometrics of norm C, define g_i(x)=T(|b_i(s)-b_i(t)|)(x,a). It extends b_i; reverse triangle inequality gives |g_i(x)-g_i(y)|≤T(cut_i)(x,y). The formula E(f)=f(a)+sum_i (f(v_i)-f(u_i))g_i is linear and restricts correctly. The coefficient bounds for an L-Lipschitz f are |f(v_i)-f(u_i)|≤L l_i, and the sum of the extended weighted cuts is bounded by C d_X by cone linearity and the third hypothesis. Thus E has norm at most C, proving lambda≤Lambda under the certificate hypothesis. For finite tree path metrics whose domain consists of all tree vertices, root-to-vertex path indicators and the edge lengths satisfy these conditions by telescoping (written observation, not a separate formal tree instantiation). No general comparison claimed. Formal operator acts on all pseudometrics, equivalent to the Lipschitz cone on finite A.

[Lean](CutBasis.lean) · [CI 48395432173](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48395432173), commit a900249bf5bb584aeb351a6cfa9672180a376ce5, three audited theorems and no sorryAx. No priority claim.

[Generalization to a budget of arbitrary stretch S](../StretchCutBasis/README.md), verified in CI 48402238124.
