# P68 — no T1 target detects concordance on all domains

Printed p.19 Q10, marginal 68, Georgiou–Iliadis–Mynard (2007), [published edition](https://api.pageplace.de/preview/DT0400.9780080475295_A23516535/preview-9780080475295_A23516535.pdf#page=32): does some space Z detect concordance, i.e. does Z-concordance imply concordance for every domain? No domain separation axiom is imposed. The result below excludes R and all T1 targets, not all targets.

## Audit of Jordan's examples

Jordan (2010), DOI 10.1016/j.topol.2009.09.002, states in the primary abstract an R-harmonic non-locally compact example and a consistent R-concordant non-R-harmonic example. Full text unavailable despite search; cannot inspect the individual 2010 spaces, their separation hypotheses, or find a second target for them. His later [An infraconsonant nonconsonant completely regular space](https://doi.org/10.1016/j.topol.2011.05.035), Topology Appl. 158(13) (2011), 1695–1698, explicitly provides in ZFC a countable completely regular R-concordant nonconsonant X with one nonisolated point (primary abstract; see existing P75). Such X cannot be locally compact because regular locally compact spaces are consonant; it cannot be corecompact because Hausdorff corecompactness equals local compactness (Escardo–Lawson–Simpson, Comparing Cartesian closed categories of (core) compactly generated spaces, introduction, DOI 10.1016/j.topol.2004.02.011). Non-corecompactness does NOT imply nonconcordance merely from the sufficient condition in the book. Nonconsonance is not nonconcordance. No additional failing target established for Jordan's specific example. To make that route work requires a concrete jointly continuous test/Isbell nonopen splitting set for some target, or a proved characterization of concordance on that domain class. We use an independent unrestricted-domain construction.

## Generic-point operation and T1 observations

For every space X write L(X)=X disjoint union {star}, with opens empty and U^+=U union {star} for U open in X. The original X is a closed subspace with its exact topology; singleton {star} is open. Every nonempty open contains star. If Z is T1, any continuous f:L(X)→Z is constant, since otherwise the preimage of Z minus {f(star)} would be nonempty open without star. The previously verified constant_maps_concordant gives Z-concordance: evaluation at star and assignment of constant maps are inverse continuous maps for both topologies. This is not a claim about Hausdorff domains; L(X) for nonempty X is not T1, hence not metrizable.

## Transport a genuine failure, not an arbitrary subspace claim

**Lemma:** if X is not Y-concordant then L(X) is not L(Y)-concordant.

Extend f∈C(X,Y) by E(f)(star)=star and E(f)(x)=f(x). E(f) is continuous: nonempty open W^+ has preimage (f^-1 W)^+. To prove E continuous for Isbell, for any compact family H of opens in L(X) define H'={U open in X: U^+∈H}. It is upward closed. If union C∈H' for a family C of open sets, and C is empty, take the empty finite subfamily. If C is nonempty, (union C)^+=union {V^+: V∈C}. Compactness of H gives a finite family of lifted opens with union in H. If this finite family is nonempty, take its traces to X; their union lifted belongs to H. If it is empty, the empty set belongs to H, so by upward closure {star} belongs to H and the empty finite subfamily works. Thus H' is compact. A subbasic Isbell set [H,W^+] pulls back to [H',W]. For the empty target open it pulls back to the whole function set or the empty set. Hence E is Isbell-continuous.

Let F={g∈C(L(X),L(Y)): g(x)∈Y for all x∈X}, and for g∈F write d(g)=g|X:X→Y (continuous since Y has the induced topology). No restriction on g(star) is imposed. Given any splitting-open U⊆C(X,Y), set V=F^c union {g∈F:d(g)∈U}. We prove V splitting-open from its defining tests. For arbitrary parameter space P and jointly continuous family g_p:L(X)→L(Y), let D={p:g_p∈F}. For every x∈X, {p:g_p(x)≠star} is closed, because {star} is open and evaluation at a fixed point of a joint family is continuous. Their intersection D is closed. The joint map D×X→Y obtained by restriction is continuous by the subspace property of Y, so {p∈D:d(g_p)∈U} is open in D by splitting. Write it D∩O for O open in P. The preimage of V is (P minus D) union (D∩O)=(P minus D) union O, open. Thus V is splitting-open. For E(f)∈F, d(E(f))=f, so E^-1(V)=U. If lifted Isbell and splitting coincided, every splitting-open U would be Isbell-open by Isbell continuity of E, hence original concordance (Isbell is always splitting). Contradiction.

This is an explicit closed-parameter-slice test proof, not an assertion that a subspace or an arbitrary inclusion preserves greatest splitting. The target-retract lemma can now propagate this established failure to any target having L(Y) as continuous retract, but is not needed for the lift itself.

## Application and limit

Escardo–Lawson–Simpson, [Comparing Cartesian closed categories of (core) compactly generated spaces](https://doi.org/10.1016/j.topol.2004.02.011), Topology Appl. 143 (2004), 105–145, Example 5.12 pp.122–123 (book [18]), proves Baire N^N is not N-concordant. Apply the lemma with X=N^N, Y=N (discrete). D=L(N^N) is Z-concordant for every T1 target Z, but is not L(N)-concordant. This gives a single counterexample domain for all T1 detectors, in particular R. Does not establish the same claim for completely regular domains. If target has an indiscrete T0 quotient it was already excluded by the previous constant-function result; the present argument covers R and all T1 targets, not arbitrary non-T1 targets. General P68 still undecided. Literature search did not locate this exact lift statement; no priority claim. The construction is independent of the Jordan 2010 and 2011 examples; it does not assert these are counterexamples to general concordance.

Formal proof uses exact definitions of Isbell and splitting, with published Example 5.12 as an explicit premise and the established external universe crosswalk. Declarations in FunctionCertificates.GenericPoint and ConcordanceExample, audit in the research handoff.

## Independent two-anchor variant

Alternatively E(X)=X∐{a,b}, with opens whose trace on X is open and which contain all X whenever they contain a or b. Nonempty X forces all continuous functions into a T1 target to be constant. Extend maps to E(Y) by fixing the two anchor labels. A target open meeting an anchor contains all Y, so its test pullback under extension is constant; an open W⊆Y gives pullback via the compact family {U open in X: U (viewed in E(X))∈H}, compact because the open inclusion preserves unions. Thus extension is Isbell-continuous.

On the function space take the slice D of maps g such that g(a)∈E(Y)\{b} and g(b)∈E(Y)\{a}. Both target sets are open; evaluation makes D splitting-open. For g∈D, every g(x) belongs to their intersection Y, because the preimage of either open containing its respective anchor contains X. Hence restriction r:D→C(X,Y) is defined, and r∘e=id. For any jointly continuous family, the slice's parameter preimage is open by evaluation; decoding the family there is jointly continuous. A splitting-open O in C(X,Y) lifts to {g∈D:r(g)∈O}, splitting-open in the entire enlarged function space by this parameter test, and with pullback O under e. The same argument proves nonconcordance of E(X),E(Y). This is a written alternative; the single-generic-point version has a shorter formalization.


The two-anchor argument is independent of the closed-slice implementation and is a written alternative, not an additional problem closure.


The independent two-anchor open-slice proof above gives the same obstruction; only the one-point construction is the formal target. The Jordan 2011 example is also verified bibliographically in the zbMATH review (Zbl review at https://portal.mardi4nfdi.de/wiki/Item:Q554433): countable, completely regular, one nonisolated point, Isbell=natural strictly finer than compact-open. No other-target failure established for that particular regular space.


## Formal archive

[Lean source](RelationalCertificates.lean). The exact source passed the integral audit; bibliographic premises remain explicit hypotheses, not internally proved results. See [RESEARCH_HANDOFF.md](https://github.com/luiscnoguera/Topology-Open-Problems/blob/f6024053bd7a21b3e95c1b9d901e42650135f939/RESEARCH_HANDOFF.md) for verification, dependency boundaries and the remaining questions.
