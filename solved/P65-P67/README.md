# P65–P67 — negative answers to trivial concordance (literature-based reconstruction)

**Visual proof**

- [m64 visual proof (MP4)](https://raw.githubusercontent.com/luiscnoguera/Topology-Open-Problems/530d2cd4971eb8159ea7e01916bb6ca36aa58411/media/proof-series/m64-visual-proof.mp4)
- [m65 visual proof (MP4)](https://raw.githubusercontent.com/luiscnoguera/Topology-Open-Problems/530d2cd4971eb8159ea7e01916bb6ca36aa58411/media/proof-series/m65-visual-proof.mp4)
- [m66 visual proof (MP4)](https://raw.githubusercontent.com/luiscnoguera/Topology-Open-Problems/530d2cd4971eb8159ea7e01916bb6ca36aa58411/media/proof-series/m66-visual-proof.mp4)

## Original questions and terminology

D. N. Georgiou, S. D. Iliadis and F. Mynard, *Function space topologies*, in Elliott Pearl (ed.), *Open Problems in Topology II*, Elsevier 2007, printed pp.18–19, Problem 9, marginal 64–67. [Published-edition preview](https://api.pageplace.de/preview/DT0400.9780080475295_A23516535/preview-9780080475295_A23516535.pdf#page=31); screenshots of printed pp.18–19 inspected. With our numbering by order of the four variants, P64 asks about finite targets, P65 locally finite targets, P66 Alexandrov targets, P67 targets containing Sierpinski. Each asks whether the target makes Z-concordance trivial for all domains. They are not questions about consonance. In what follows X is the domain, Y and Z are targets (the book calls its domain Y).

For open W of Z and a compact family H of open subsets of X (upward closed, finite subunion property), the Isbell subbasic test is [H,W]={f∈C(X,Z): f^-1(W)∈H}. A topology on C(X,Z) is splitting if, for every auxiliary space P and continuous F:P×X→Z, its transpose is continuous. The greatest splitting topology is denoted sigma_Z. Z-concordance of X means Isbell_Z=sigma_Z. The natural topology is the same greatest splitting topology, not the topology of continuous convergence assumed topological without modification.

## Exact published dependency

M. Escardó, J. Lawson, A. Simpson, *Comparing Cartesian closed categories of (core) compactly generated spaces*, Topology Appl. 143 (2004), 105–145, DOI [10.1016/j.topol.2004.02.011](https://doi.org/10.1016/j.topol.2004.02.011), Definition 5.10 and Example 5.12 (published pp.122–123), [author manuscript](https://www.pure.ed.ac.uk/ws/files/12288646/comparing.pdf#page=17). This is reference [18] of the chapter. The example proves that the natural topology is strictly finer than Isbell on C(N^omega,N), N discrete. Its witness is the set of f with f((f(n^omega))_{n∈N})=0, where n^omega denotes the constant sequence. This is natural-open and not Isbell-open. The printed book explicitly quotes the nonconcordance on p.19. The paper text was inspected; the PDF screenshot service did not render the relevant manuscript pages. We use the published inequality, not reprove it or claim priority.

P65 and P66 already have immediate negative answers with Z=N by this source. We reconstruct all three simultaneously using the following transfer.

## The target-retract theorem

Let i:Y→Z and r:Z→Y be continuous, r i=id_Y. Write k_* for postcomposition by a continuous k. For Isbell, k_*^-1[H,W]=[H,k^-1(W)] is subbasic open. Thus i_* and r_* are continuous.

For the greatest splitting topology, equip C(X,Y) with the topology initial under k_* into (C(X,Z),sigma_Z). For any P and continuous F:P×X→Y, k∘F is continuous; hence k_*∘F_hat is continuous into sigma_Z. By the initial topology property F_hat is continuous into the pulled-back topology. That topology is therefore splitting. By maximality of sigma_Y it is contained in sigma_Y. This proves k_* continuous for greatest splitting without assuming evaluation continuous for sigma_Y.

For either pair of function-space topologies write t_Y,t_Z. The equality r_* i_*=id follows pointwise. Since both maps are continuous, t_Y=i_*^-1 t_Z: continuity of i_* proves that the initial topology is contained in t_Y; for any t_Y-open U, r_*^-1(U) is t_Z-open with i_*^-1(r_*^-1(U))=U, giving the converse. In particular both equalities are exact induced-topology statements, not just a continuous injection.

If X is Z-concordant then the Isbell and greatest splitting topologies on C(X,Z) agree, hence their pullbacks on C(X,Y) agree. Therefore X is Y-concordant. Contrapositively, failure of Y-concordance is inherited by any target Z having Y as a retract.

## One simultaneous counterexample

Take X=N^N with the product of discrete topologies and Z=N disjoint union S, where S={p,q} has opens empty,{p},S. The inclusion fixes the natural summand; r fixes every natural and sends p,q to 0. The preimage of an open of N is the corresponding subset of the natural summand, together with the whole S if 0 belongs to it, so r is continuous. Thus r i=id. By Example 5.12 and the retract theorem X is not Z-concordant.

Each point n has the open singleton {n}; p has {p}; q has {p,q}. These are minimum open neighborhoods, respectively, proving the Alexandrov condition. They are finite, proving local finiteness (even each point has a finite clopen neighborhood, since the components are clopen). The S summand is a subspace homeomorphic to the book's Sierpinski space, with p corresponding to 0. Therefore the universal assertions P65, P66, P67 are all false in ZFC. The target is infinite, so this proof does not address P64.

## Prior art and attribution

Francis Jordan, *Range universal spaces*, Topology Appl. 159 (2012), 1304–1317, DOI [10.1016/j.topol.2011.12.010](https://doi.org/10.1016/j.topol.2011.12.010), [publisher record](https://www.sciencedirect.com/science/article/pii/S0166864111006055). The publisher abstract explicitly announces the general classification for equality of Isbell and finest splitting for every domain: after identifying topologically indistinguishable points (Kolmogorov quotient), the target is homeomorphic to a subspace of Sierpinski. Thus the answers to P65–67 are prior art; the project reconstruction above does not rely on that classification. Full text not obtained, so no invented theorem number or full-proof audit. The independent published general classification gives the finite-target negative answer (two discrete points); see [P64](../P64/README.md). P64 is not closed by our infinite-target example. No originality claim for the elementary retract argument. See also D. N. Georgiou and S. D. Iliadis, *On the compact open and finest splitting topologies*, Topology Appl. 154 (2007), 2110–2116, DOI [10.1016/j.topol.2006.04.030](https://doi.org/10.1016/j.topol.2006.04.030), the published version of book reference [21].

## Formal boundary and exact definition

Lean source: [RelationalCertificates.lean](../derived/RelationalCertificates/RelationalCertificates.lean), namespaces FunctionCertificates.Concordance and FunctionCertificates.ConcordanceExample. The existing FunctionCertificates.isTopology is the generated Isbell topology. New splitTopology defines the open sets by all jointly continuous families in the same type universe as the domain and target. Its topological axioms, splitting property and maximality are proved, not assumed. To identify this with the unrestricted mathematical greatest splitting topology, the checked split_le_conjoining proves that every topology making evaluation continuous is finer than splitTopology (test with the identity on the function set given that topology). By Escardó–Lawson–Simpson Proposition 5.13 (published pp.123–124) the intersection of all these topologies is the natural topology. Hence splitTopology is no finer than natural. Conversely natural is splitting for every parameter, in particular the tested universe, so maximality of splitTopology gives the reverse inclusion. This written crosswalk uses Proposition 5.13 externally; no hidden universe-size assumption. The mathematical retract proof above works with arbitrary parameters directly.

The integrated P65_P66_P67 takes the published non-N-concordance of N^N as an explicit premise and proves all three target properties and nonconcordance of the constructed target. Lean proves the concrete continuous retraction, minimal finite opens, exact subspace topology of S, infinitude, and both exact function-space induced-topology equations. The published Example 5.12 and Proposition 5.13 are not internally proved. See [audit and exact commit](https://github.com/luiscnoguera/Topology-Open-Problems/blob/f6024053bd7a21b3e95c1b9d901e42650135f939/RESEARCH_HANDOFF.md). This is a full mathematical reconstruction of three numbered variants, not three new discoveries.
