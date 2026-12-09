# Three-terminal comparison

For a metric pair A⊂X with exactly three points in A, Lambda(A,X) <= lambda(A,X). For each bounded linear scalar extension E with norm C we build a cone-linear pseudometric extension with the same bound.

A pseudometric p on A={0,1,2} has unique nonnegative star weights w_i=(p_ij+p_ik-p_jk)/2, with p_ij=w_i+w_j for distinct i,j. Let mu_i=E(1_{i}). Define Q(p)(x,y)=sum_i w_i |mu_i(x)-mu_i(y)|. Nonnegative coefficients give a pseudometric; the weights are linear in p, and restriction is exact. For each x,y take f_i=w_i sign(mu_i(x)-mu_i(y)), choosing either sign at zero. Then |f_i-f_j|<=w_i+w_j=p_ij for distinct terminals, so if p<=L d_A then f is L-Lipschitz. By linearity, Q(p)(x,y)=E(f)(x)-E(f)(y)<=CL d_X(x,y). This proves the inequality of the infima. No converse is asserted.

For two terminals one may use a 1-Lipschitz real extension of the distance coordinate and its absolute differences to extend any scalar or pseudometric datum, so both optimal constants are 1. For a singleton both seminorms are zero. Combined with the four-terminal counterexample, three_terminal_comparison therefore locates the first possible cardinality of a strict gap Lambda>lambda at four (the one- and two-terminal observations here are written mathematics).

[Lean](ThreeTerminal.lean) · [CI 48394289691](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48394289691). Commit 8ce8cdecfef110703438dc886665d8b425b93f91. Three printed audits, only propext, Classical.choice and Quot.sound. No sorryAx. No novelty claim and no full resolution of P1010.
