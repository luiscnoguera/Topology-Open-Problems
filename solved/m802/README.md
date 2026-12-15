# m802 — Ample subcontinua form a strong deformation retract

**Visual proof**

- [m802: Strong deformation onto ample continua](https://raw.githubusercontent.com/luiscnoguera/Topology-Open-Problems/b559fea49bc132bfcc30cd46c323187929810e9e/media/proof-series/m802-visual-proof.mp4)


**Chapter 37, Question 27**, printed p.356, draft PDF p.366. [Original locator](https://carmamaths.org/resources/jon/Preprints/Books/Open%20Probs%20in%20Top/open2.pdf#page=366).

**Answer: affirmative in ZFC, even strongly.** For a homogeneous metric continuum X use a normalized Whitney map mu. The compact ample family A(X) is upward closed and invariant under homeomorphisms. Put c(B)=min{mu(L)-mu(B): B subset L, L ample}. Small Effros homeomorphisms and unions with B_n supply moving competitors for every converging B_n; compactness supplies the reverse limit inequality, so c is continuous and zero exactly on A(X). The union G(B,s) of all continua L containing B with mu(L)<=mu(B)+s is continuous jointly in B,s: shrink a proper L along an order arc for strict slack, move it by a small homeomorphism and adjoin B_n. Closedness gives the upper approximation. The union is a continuum. At s=c(B) it contains a minimizing ample L, hence is ample. H(B,t)=G(B,t*c(B)) starts at B, ends ample, and fixes ample B throughout.

[Complete written proof and explicit finite realization](../../research/InvariantRelative/Proofs.md#4-m802--full-written-affirmative-answer-strong-version). [Shared audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49320234107) (direct and detector jobs passed); moving minimum, stopping composition and boundary kernels compiled, not full hyperspace topology. Credit Effros (1965), Prajs–Whittington (2007), DOI 10.1016/j.topol.2006.12.005, and classical order arcs/Whitney maps. No historical priority claim.
