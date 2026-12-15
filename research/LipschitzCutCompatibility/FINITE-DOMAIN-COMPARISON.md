# Finite-domain comparison by cancellation of reference-point observations

Luis Noguera research program. Written deduction, not yet formalized.

**Theorem.** For every nonempty finite subset S of a metric space X, λ(S,X) ≤ 2Λ(S,X). For |S|=2 both constants equal 1; for |S|=1 both equal zero under the seminorm convention.

Proof for n=|S|≥3. Let U be any cone-linear extension of pseudometrics of norm C<∞. The finite pseudometric cone spans R^{n choose 2} (the equilateral distance vector is interior), so additivity gives a unique linear extension to the span by differences. Write L_a^x(p)=U(p)(x,a).

If p(a,b)=0 then L_a^x(p)=L_b^x(p) by the triangle inequality. The cone of such p spans the linear subspace p_ab=0, p_aj=p_bj (j≠a,b), by passing to the quotient identifying a,b. For any edge ij, the coefficient of p_ij in L_a^x is therefore independent of a outside {i,j}; call it h_ij. Define h_x(p)=Σ_{i<j}h_ij p_ij. The only remaining coefficients of L_a^x-h_x are on edges aj. Collapsing a,b and comparing the coefficients of the common variable p_aj=p_bj for j≠a,b shows that the coefficient on aj is the same as the coefficient on bj in L_b^x-h_x. Call this coefficient w_j(x). Thus
    L_a^x(p)=h_x(p)+Σ_j w_j(x)p(a,j).
The extraction is unique; if x=s∈S, L_a^s(p)=p(s,a), hence h_s=0 and w(s)=e_s. No sign restrictions on w are assumed.

For a real f on S let p_f(a,b)=|f(a)-f(b)| and choose a,b attaining min f and max f respectively. Subtracting the two observations cancels h_x:
    L_a^x(p_f)-L_b^x(p_f)=2Σ_j w_j(x)(f(j)-mid(f)),
where mid(f)=(min f+max f)/2. For x,y, applying the reverse triangle inequality in U(p_f) to each observation and subtracting yields
    |Σ_j (w_j(x)-w_j(y))(f(j)-mid(f))| ≤ U(p_f)(x,y) ≤ C Lip(f)d(x,y).
Define N(w)=sup_{Lip(f)≤1}|Σ_j w_j(f(j)-mid(f))|. This is a finite norm: the only possible kernel is zero, since testing scaled singleton indicators gives w_j=mass(w)/2 for each j, where mass(w)=Σ_j w_j, forcing mass(w)=0 when n≥3. On the hyperplane mass(w)=0, the centering term drops out. In particular N(w(x)-w(y))≤Cd(x,y).

Choose v of mass 1 minimizing N(v), possible by finite-dimensional compactness of bounded norm sublevel sets. For every w, |mass(w)|N(v)≤N(w). The projection P(w)=w-mass(w)v therefore satisfies N(Pw)≤2N(w). Set u(x)=w(x)+(1-mass(w(x)))v, so mass(u(x))=1 and u(s)=e_s. Define E(f)(x)=Σ_j u_j(x)f(j). The difference u(x)-u(y)=P(w(x)-w(y)) has mass zero. Thus |E(f)(x)-E(f)(y)|≤Lip(f)N(P(w(x)-w(y)))≤2C Lip(f)d(x,y). This gives a linear extension operator with norm ≤2C. Infimize over U; when Λ=∞ the claim is automatic.

For S={a,b} use the scalar coordinate min(d(a,x),d(a,b))/d(a,b) to interpolate f(a),f(b) linearly with norm 1. Extend p by p(a,b)d_X/d(a,b), also with norm 1. The lower bounds follow by restriction. For a singleton use constant functions and the zero pseudometric.

The argument works for arbitrary X but uses finite S in the coefficient extraction. No claim for infinite S or reverse inequality. The book's m1402 asks for a comparison; Repovš and Zarichnyi conjectured universal equality in §5.1 of arXiv:1207.2952. The companion ten-point example refutes that equality, and this bound supplies a general finite-domain comparison. No priority claim and no additional marginal counted.
