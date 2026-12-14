# Effective descent in App by weighted joint two-edge lifting (m833)

Author/project: Luis Noguera — 2026-12-14. Chapter 39 Q13, printed marginal 1013 / draft m833. Source: Clementino–Hofmann, https://sweet.ua.pt/dirk/artigos/2007/opit_CH.pdf p.9. Standard inputs: their Effective descent morphisms in categories of lax algebras (2004), https://sweet.ua.pt/dirk/artigos/2004/effdesc.pdf, Theorems 2.1, 2.2 and Proposition 2.3; ultrafilter relation extension as in Hofmann–Seal (2013), https://arxiv.org/abs/1304.6862. The result below is a weighted joint-witness criterion, not a claim of historical priority.

## Statement

Write a:UX×X->[0,infty] and b:UY×Y->[0,infty] for the numerical convergences of X,Y. U is the ultrafilter functor, e its unit and m its multiplication. For real s>=0 put

 G_X(s) = {(u,x): a(u,x)<=s},     G_Y(s) = {(v,y): b(v,y)<=s}.

Let p_X and p_Y denote root (second-coordinate) projections. A contraction f induces G_f(s):G_X(s)->G_Y(s). Use the natural inclusion G_Y(s)->G_Y(s+eps) to compare ultrafilters in different threshold sets.

THEOREM. A contraction f is effective descent in App iff it is surjective and satisfies the following weighted joint two-edge lifting condition:

 For every finite s,t>=0, y in Y, W in U G_Y(s) with
    b(U p_Y(W),y) <= t,
 and every eps>0, there are Q in U G_X(s+eps) and x in X such that
    f(x)=y,
    U G_f(s+eps)(Q) = U(inclusion)(W),
    a(U p_X(Q),x) <= t+eps.

The equality is equality of JOINT ultrafilters of first convergence and its root, not just separate marginals. All the test sets are explicitly constructed from X,Y and a scalar threshold. The same eps may be used on both edges because the criterion is required for every eps. It is an intrinsic approximate lifting criterion. It includes the topological zero/infinity case, where finite positive tolerances do not change the convergence graphs. For finite s,t there are no issues of infinity in the error estimates.

## Preliminary facts

The numerical extension bar U r(P,p) equals the infimum of xi(Ur(L)) over couplings L on the product of the underlying sets having the prescribed marginals P,p, with xi the usual compact extended-real ultrafilter limit. The infimum is attained. Indeed bar U r is the supremum over rectangles A×B from the marginals of the infimum of r on the rectangle. Every coupling has limit at least that supremum. For a finite value k, the rectangles together with {r<=q} for rational q>k have the finite intersection property, so extend to an ultrafilter attaining k. For k=infinity any coupling attains it. In particular if a coupling has limit <c, its set of pairs of cost <=c belongs to it. Ordinary prescribed compatible ultrafilters amalgamate on a set pullback by the same finite-intersection argument. These facts work also for nested ultrafilters.

App is the full pullback-closed subcategory of PsApp (reflexive numerical convergence) cut out by
   d(m P,z) <= bar U d(P,p)+d(p,z).
Pullback convergence on P=X×_Y Z with projections r,q is c(w,(x,z))=max(a(Ur(w),x),d(Uq(w),z)).
The cited 2004 results imply that a surjective contraction f with
   b(v,y)=inf {a(u,x): Uf(u)=v, f(x)=y}                         (P)
is effective descent in PsApp: the inf formula is regular epimorphy there, PsApp is locally cartesian closed because the ultrafilter functor preserves weak pullbacks and the reversed extended-real chain is a Heyting algebra. Therefore, under (P), f is effective descent in App iff for every pseudo-approach object g:(Z,d)->Y, transitivity of the pullback convergence c forces transitivity of d (Theorem 2.1, or comparison of descent data in the two full categories).

Surjectivity is necessary for effective descent in App by reflection of isomorphisms, testing the empty object -> singleton over a missed point. Condition (P) is necessary too. If it fails, b(v,y)=s is finite and choose a finite s'>s no larger than the infimum on the right. Take Z as a discrete copy of Y plus a new root z labelled y, with the copied ultrafilter v_Z. Give it either of two approach structures with only principal zero convergences and the extra convergence v_Z->z of cost s or s', all other costs infinity. These are approach spaces: on subsets, isolated-point distances are membership distances; the root distance is 0 if the set contains z, otherwise the designated cost if the set in the copy of Y belongs to v_Z, and infinity otherwise. Finite-union follows from the ultrafilter law and enlargements can only add the root when its distance is <= the enlargement parameter. The identity from cost s' to cost s is a contraction but not iso. Its pullbacks are identical: a lift of the extra convergence costs at least s', while the other convergence values agree. This contradicts reflection of isomorphisms. Contraction already gives the reverse inequality in (P); if b is infinity the equality is automatic.

## Sufficiency of the joint lifting test

The lifting test implies (P): for finite b(v,y)=s take W principal at (v,y), final label y, t=0. The resulting Q is concentrated on pairs mapping to (v,y), with cost <=s+eps. Choose any such pair, and let eps decrease to zero.

Let g:(Z,d)->Y be a pseudo-approach object with transitive pullback c. Fix P in UUZ, p in UZ, z in Z and write s=bar U d(P,p), t=d(p,z). If either is infinity the transitivity inequality is automatic. Otherwise choose a coupling L on UZ×Z attaining s. For eta>0 restrict it to the member {d<=s+eta}; denote the resulting ultrafilter on that subset by L_eta. Push L_eta by (v,w)->(Ug(v),g(w)) to W in U G_Y(s+eta), since g is a contraction. Its root marginal is Ug(p) and b(Ug(p),g(z))<=t.

Apply the lifting test at thresholds s+eta,t with tolerance eta. Obtain Q on G_X(s+2eta) and x above g(z), with the prescribed W image and a(Up_X Q,x)<=t+eta. Amalgamate Q and L_eta over G_Y(s+2eta). Each point of the resulting set pullback consists of (u_X,x_1),(u_Z,z_1) having equal images in UY and Y. Choose a joint ultrafilter w on X×_Y Z with these two ultrafilter marginals, and pair it with (x_1,z_1). Push the amalgamated ultrafilter through this choice to J on U(X×_Y Z)×(X×_Y Z). Its marginals are a double ultrafilter P' and a root ultrafilter p', satisfying
 U U q(P')=P, U q(p')=p, U r(p')=Up_X Q.
The coupling is concentrated on c<=s+2eta, so bar U c(P',p')<=s+2eta. Also c(p',(x,z))<=t+eta. By transitivity of c and naturality of multiplication,
 d(m P,z) <= c(m P',(x,z)) <= s+t+3eta.
Let eta decrease to zero. Hence d is transitive, proving effective descent by (P) and the cited comparison theorem.

## Necessity: canonical three-layer test

Assume f is effective descent, hence surjective and (P). Suppose the joint lifting condition fails for finite s,t, y, W and eps>0. Let I=G_Y(s), with q_i=(v_i,y_i). Build a fixed test set Z with three disjoint layers:
 - L0=I×Y;
 - L1={t_i : i in I};
 - L2={z_*}.
Map g:Z->Y by g(i,w)=w, g(t_i)=y_i, g(z_*)=y.
Let u_i be v_i pushed into the copy {i}×Y inside L0. Let p_* be W pushed by i->t_i into L1, P_* be W pushed by i->u_i into UZ. Their images under Ug are the corresponding root and first marginals of W. Put C=s+t+eps.

Define reflexive numerical convergence d on Z, with disjoint types:
 - d(e_z,z)=0 (diagonal).
 - d(u_i,t_i)=s (first edges).
 - d(p_*,z_*)=t (second edge).
 - for every ultrafilter v concentrated on L0, d(v,z_*)=max(C,b(Ug(v),y)) (endpoint edges).
 - all other values infinity.
These four cases are disjoint because the source layers are different where the target coincides. The map g is a contraction by the hypotheses on W and I. The coupling pushed from W to the pairs (u_i,t_i) gives bar U d(P_*,p_*)<=s. Also b(Ug(m P_*),y)<=s+t: apply b's transitivity to the pushforward coupling (v_i,y_i) on UY×Y and the root marginal, and naturality of m. The ultrafilter m P_* is concentrated on L0. Thus d(m P_*,z_*)=C>s+t, so d is not transitive.

### Exhaustion of the possible finite compositions downstairs

Take any P0 in UUZ, p0 in UZ, z in Z for which bar U d(P0,p0)+d(p0,z) is finite, and any coupling L with marginals P0,p0 and finite cost limit. It is concentrated on one of the four finite-value types above: they are a finite partition, the complement has cost infinity. The following analysis uses the actual cost limit of L, so it applies even when L does not minimize it.

D (diagonal): P0=Ue(p0), hence m P0=p0 and the required inequality follows.
F (first): p0 concentrated on L1, P0 obtained by pushing p0 along t_i->u_i; the cost limit is s. A finite second convergence must be either (i) p0=e_{t_i}, z=t_i, cost 0, in which case m P0=u_i and d=s; or (ii) p0=p_*, z=z_*, cost t, in which case P0=P_* and the endpoint cost is C. The latter is the only possible failure.
S (second): P0=e_{p_*}, p0=e_{z_*}, z=z_*; composition has cost t, as required.
E (endpoint): p0=e_{z_*}, z=z_*, P0 concentrated on ultrafilters on L0. Then m P0 is concentrated on L0. Let P_Y=UUg(P0). Transitivity of b with intermediate principal e_y yields
 b(m P_Y,y)<=bar U b(P_Y,e_y)=xi(U(v->b(v,y))(P_Y)).
Thus d(m P0,z_*)=max(C,b(m P_Y,y)) is no greater than the endpoint cost limit (max with a fixed constant is continuous on the compact extended-real interval). This proves the inequality in case E.

### The pullback IS transitive

On B=X×_Y Z put c=max(a,d) as usual. Take any P' in UUB, p' in UB, (x,z) in B with finite
   K=bar U c(P',p')+c(p',(x,z)).
Choose an attaining coupling J of P',p'. The source component of c(m P',(x,z)) is at most K by a's transitivity, monotonicity of cost limits and naturality. For the Z component apply the preceding four-case analysis to the projected coupling L of J on UZ×Z. Its actual d-cost limit is at most bar U c(P',p'); its second d-cost at most c(p',(x,z)). All cases but F(ii) give d<=K.

In case F(ii) we have z=z_*, P0=P_*, p0=p_*, endpoint value C. If K>=C, again d<=K. If K<C=s+t+eps, the two summands are at least s and t respectively, hence the first summand is <s+eps and the second <t+eps. Since J attains its first cost, it is concentrated on source pairs of cost a<=s+eps. It is also concentrated on pairs whose Z projections are (u_i,t_i), with index marginal W (the middle marginal identifies i uniquely). Push J to UX×X by the source projections and restrict to G_X(s+eps). This gives an ultrafilter Q whose image in G_Y(s+eps) is exactly the inclusion-pushforward of W, because on each matched first pair the two base images are exactly (v_i,y_i). Its root marginal is Ur(p'), so a(Up_X Q,x)<=c(p',(x,z_*))<t+eps, with f(x)=y. This is the forbidden lift. Therefore K<C cannot happen. Thus c is transitive on every triple.

We constructed a pseudo-approach object over Y with transitive pullback but nontransitive convergence. Under (P) the comparison theorem contradicts effective descent. Hence the weighted joint lifting condition is necessary. This completes the iff characterization.

## Boundary and verification scope

If Y is empty, X is empty and both conditions are vacuous. If I is empty there is no W, so no obstruction. The proof never replaces joint ultrafilters by their separate marginals; that distinction is why the previous U-3 surjectivity counterexample matters. The approximation tolerances only involve finite costs; infinity cases in transitivity are automatic. The full categorical comparison, ultrafilter constructions and case exhaustion are written proofs. Lean audits the order inequalities and the generic witness-composition kernel; do not describe this as end-to-end formalization.