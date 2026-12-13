# P76: a ZFC counterexample to selection without (M)

Luis Noguera — written counterexample; formal audit status recorded separately.
Starting point b114b81a435ba0d6cafef83fc7084b61adc5cc6e, verified initial branch head.
Use certified core at 92a5bd45e46dd83bb060dd5bba4ed8ce5c83d1f0 (run 49078370376).
Scope: Chapter 3, Problem 16(1), fixed target, arbitrary individual domain. No claim of a complete solution of P76.

## 1. Answer to the precise pending question

In ZFC there is a T0 (not T1) space Y such that C_2(Y), every compact clopen-code trace of Y is finite and consonant, but Y is not consonant. In fact a fixed Scott-open H and U in H fail U∈int_Scott(P_A) for EVERY compact A. Thus the missing implication C_2(Y)+(T) ⇒ tau_tr=sigma_Y is false. The example addresses arbitrary domains as requested; it does not settle the same question restricted to Hausdorff or regular domains.

## 2. Two topologies on one set

Choose an uncountable set I (for example P(N)). Let D=N×I, D_n={n}×I, E=D disjoint union {∞}.

B: points of D are isolated; opens containing ∞ have countable complement in D.

X: points of D are isolated; opens containing ∞ may omit a countable subset of D and subsets of finitely many entire blocks D_n. Equivalently their complements are contained in C∪union_{n∈F}D_n for C countable and F finite.

Both prescriptions are topologies: the respective ideals of omitted sets are downward closed and finite-union closed; in an arbitrary union containing ∞ use a member containing ∞. The identity f:X→B is continuous. Both spaces are Hausdorff with a clopen basis. In B every singleton of D is clopen, and every open containing ∞ is clopen. These distinguish all labels.

Every compact of B is finite: if infinite, choose a countably infinite subset of its isolated points; this is closed in B and discrete, contradicting compactness as a closed subset of the compact. Therefore every compact of X is finite by continuity of f.

### B is consonant

For H Scott-open in O(B), U∈H: if ∞∉U, use the singleton cover and finite selection to get a finite open member of H contained in U, hence a compact generator.

If ∞∈U and no finite subset of U generates H, for each finite F⊆U\{∞} choose O_F open with {∞}∪F⊆O_F⊆U and O_F∉H (intersect the chosen bad neighbourhood with U). U\O_F is countable. Construct E_0=∅ and E_{k+1}=E_k∪union{U\O_F:F finite subset of E_k}. Every E_k is countable and contained in U\{∞}; the set of finite subsets of a countable set is countable. E_*=union_k E_k is countable. V=U\E_* is open, contains ∞. Every finite F⊆E_* lies in some E_k, so U\O_F⊆E_* and V∪F⊆O_F. Hence V∪F∉H. These opens form a directed family with union U, contradicting Scott openness. Thus some finite subset generates H. This proof is entirely in ZFC.

### X is dissonant

H_X={V open in X: ∞∈V and V∩D_n≠∅ for all n}. It is upward closed. If a union is in H_X, pick a member containing ∞. By the definition of X, it meets all blocks except possibly finitely many: an uncountable block outside the finitely many excluded blocks cannot be contained in the countable omission. Add one member meeting each exceptional block. This gives a finite subunion in H_X, proving Scott openness.

X∈H_X but no compact K⊆X generates it: K is finite; choose n with K∩D_n=∅. X\D_n is open, contains K, and misses D_n, hence is bad.

## 3. The two-layer domain and its exact clopen code

As a set take Y=E×{0,1}. Write l(b)=(b,0), h(b)=(b,1), and q(b,i)=b. Declare O open in Y iff its lower trace V=l^{-1}O is open in B, its upper trace W=h^{-1}O is open in X, and V⊆W. These three conditions are preserved by finite intersections and arbitrary unions, so this is a topology. l:B→Y is continuous; h:X→Y is an open embedding, since every open W of X appears as (∅,W). q:Y→B is continuous, since f is continuous and q^{-1}V has traces (V,V). Also q∘l=id_B.

If O is clopen, its complementary traces obey E\V⊆E\W, so W⊆V and V=W. Conversely q^{-1}V is clopen for every clopen V of B. Thus all clopens of Y are exactly pullbacks of clopens of B. They separate labels but never the two points at one label. The lower-to-upper specialization relation is l(b)∈O ⇒ h(b)∈O for every open O, and upper-layer opens distinguish the two points; distinct labels are separated by clopens. Hence Y is T0, not T1. The canonical code has exactly the q-fibres, and its image topology identifies with B because B has a clopen basis.

For any compact A⊆Y, q[A] is compact in B, hence finite. Therefore its closed clopen hull S_A=q^{-1}(q[A]) is finite (two points per label); equality follows by clopen separation of each outside label from the finite set of labels. Every finite space is consonant: every open U is itself compact and is a generator of any upward family containing U. This verifies (T) in full. In fact all compact subsets of Y are finite.

## 4. C_2(Y), for every test, not just the witness

Let H Scott-open in O(Y), U∈H. Define M={V open in B: U∩q^{-1}V∈H}. It is Scott-open by preservation of arbitrary unions and inclusions under U∩q^{-1}(-), and B∈M.

By consonance of B choose compact L⊆B generating M at B. Its continuous lift A=l[L] is compact. For any clopen C⊇A in Y, C=q^{-1}V for V clopen in B, and L⊆V; hence V∈M, i.e. U∩C∈H. This is exactly ConstantClopenTests Y. The certified clopen_tests_iff at discrete 2 proves C_2(Y). No openness, closedness or perfectness of q is used.

## 5. A single fixed test rules out all choices of A

Use U=h[X] (the full upper layer), and H={O open in Y: h^{-1}O∈H_X}. Restriction preserves unions, inclusions and openness, so H is Scott-open, U∈H. For every compact K⊆U, K finite, choose n whose block does not meet q[K]. The upper open G=h[X\D_n] contains K but G∉H. Thus Y is dissonant, with this explicit H,U.

Direct route: the old constant-anchor test does succeed. For A={l(∞)}, any clopen C containing A has co-countable labels containing ∞ and meets every uncountable block; thus U∩C∈H and U∈P_A. More precisely for compact A, U∈P_A iff ∞∈q[A]: if ∞ is missing, the finite label set q[A] is clopen in B and its pullback is a mask making U fail the test.

Joint selection fails for every A, not just the one above. Fix ANY compact A, L=q[A] finite. Choose n with L∩D_n=∅. For each finite F⊆D_n define

    V_F = h[(E\D_n) ∪ F],
    C_F = q^{-1}(E\F).

V_F is open in Y (upper open omitting part of one block), C_F clopen (finite F of isolated labels), A⊆C_F, and

    V_F∩C_F = h[E\D_n] ∉ H.

Thus V_F∈B^A (mask-saturated bad opens) for every F. The V_F themselves form an increasing directed family indexed by finite subsets of D_n, whose union is U. Hence U∈cl_Scott(B^A), equivalently U∉int_Scott(P_A), for every compact A. In fact one directed-union step suffices; we have NOT assumed the original bad opens directed. These V_F need not themselves be bad for H (when F nonempty they are good); only their individual masked intersections are bad. This is the exact failed inference in the direct and dual routes.

The certified trace_recover would also yield a contradiction to the explicit no-generator test if any A had U∈Core H A, because all Hull A are consonant. The explicit directed witness makes the failure independent of that theorem.

To see tau_tr≠sigma_Y without (M): each finite intersection of trace-open neighbourhoods of U has support on finitely many finite label traces. Choose a block avoiding their combined labels. G=h[E\D_n] has exactly the same trace as U on all the selected traces, so lies in the same initial-topology neighbourhood but is not in H. Thus H is not open in tau_tr. Alternatively use the certified recovery and the written initial-topology equivalence from TraceInterior.md.

This is a counterexample to the full proposed implication, not a diagnostic involving an arbitrarily poorly chosen A. The convergent-sequence control of the previous round can be repaired by choosing a point inside U; here every compact observation can be defeated by a fresh block. No larger compact can contain witnesses from all infinitely many blocks, since q[A] is finite.

## 6. Stronger counterexample: even a completely regular Hausdorff domain

The two-layer construction above is the simplest explicit formalization, but the failure is not caused by non-T1 separation. Keep the same B, X, E, and define Y' on E×[0,1] by the topology generated by the product opens of B×[0,1] and all W×J with W open in X and J relatively open in (0,1]. Equivalently the topology is B×[0,1] at the bottom slice and X×(0,1] on the open positive slab. This equivalence follows from the finite-intersection basis and continuity of the identity X→B. The projection q':Y'→B and the height projection are continuous, and the bottom section l'(b)=(b,0) is continuous. The top slice E×{1} is closed (height projection) and homeomorphic to X. Every vertical fibre {b}×[0,1] has exactly its usual interval topology: the restrictions of all generating opens are ordinary interval opens, and the product opens induce all such opens.

Y' is Hausdorff, as its topology refines B×[0,1]. In fact it is completely regular. Both B and X have clopen bases. At a bottom point (b,0) and any given open neighbourhood choose a product neighbourhood V×J inside it, with V clopen in B. A continuous scalar bump in the height coordinate, equal to 1 at 0 and zero off J, multiplied by the characteristic function of V composed with q', gives a continuous function equal to 1 at the point and zero outside the given neighbourhood. At a positive point (b,t), choose W×J inside the neighbourhood with W clopen in X and J open in (0,1], and a scalar bump equal to 1 at t with support in J bounded away from 0. The product with the characteristic function of W is continuous on the positive slab and extends by zero near the bottom; hence it is continuous on Y'. This proves complete regularity by the point/open-neighbourhood characterization.

Since every fibre is connected, each clopen of Y' is a union of whole fibres. Its bottom trace is clopen in B; conversely all clopens of B pull back to clopens of Y'. Therefore the same argument in §4 proves C_2(Y') for all tests, using the continuous bottom section. For any compact A⊆Y', its label image is finite; its closed clopen hull is a finite union of vertical compact intervals, each clopen in the hull and homeomorphic to [0,1]. This hull is compact Hausdorff, hence consonant by local compactness. Thus the trace assumption (T) holds, even with actual compactness of every trace.

But Y' is dissonant: its closed top slice is X, and consonance is closed-hereditary. Here is also a fixed test and explicit directed failure of all compact anchors, independent of closed heredity. Let U=Y' and H'={O open: its top trace belongs to H_X}. This is Scott-open and contains Y'. Given compact K⊆Y', choose n with q'[K]∩D_n=∅. The open G=Y'\(D_n×{1}) contains K but is not in H': the removed set is closed in the closed top slice (X\D_n is open). Given ANY compact A and a block D_n disjoint from q'[A], let F range over finite subsets of D_n, define V_F=Y'\((D_n\F)×{1}) and C_F=(q')^{-1}(E\F). Each V_F is open, since X\(D_n\F) is open; C_F is clopen and contains A; V_F∩C_F misses the entire block D_n at height 1, hence is bad. The V_F form a directed family with union Y'. Therefore U∉int_Scott(P_A) for every compact A in this Hausdorff example as well. The initial trace topology cannot recover H', since any finite list of traces has finitely many labels and a fresh block can be removed without changing those traces.

In summary, C_2(Y)+(T) does not imply consonance or Scott reconstruction even for completely regular Hausdorff Y, and even when EVERY compact-label trace is compact. The map has a continuous compact-covering section and compact connected fibres, but is neither open nor closed: (E\\D_n)×(0,1] is open in Y' with nonopen image in B, and D_n×{1} is closed with nonclosed image D_n in B. This stronger interval construction is a written proof, not a claim of its formalization in the two-layer Lean module.

For a fixed target Z for which every connected subset has topologically indistinguishable points (in particular totally disconnected T1 Z), all continuous g:Y'→Z have fibre-saturated open preimages. The same section argument as in §7 gives C_Z(Y'). This does not apply to the real target; the known real detector on completely regular domains is consistent with this example.

## 7. Other fixed targets

The counterexample even works for every target Z with symmetric specialization: for points a,b, if every open containing a contains b, then every open containing b contains a. This includes all T1 targets (R, [0,1], discrete 2), all indiscrete targets, and also the empty target.

For a continuous g:Y→Z and an open W in Z, the specialization l(b)≤h(b) implies g(l(b))∈W iff g(h(b))∈W by symmetry. Hence g^{-1}W=q^{-1}((g∘l)^{-1}W). To prove C_Z(Y), take H, f, W with f^{-1}W∈H, and M={V open in B:q^{-1}V∈H}. This is Scott-open; (f∘l)^{-1}W∈M. Consonance of B gives a compact K contained in that open generating M. The single observation [l[K],W] at f forces (g∘l)^{-1}W∈M for every continuous g that passes it, and hence g^{-1}W∈H. The archived compression criterion yields C_Z(Y). If no maps exist the condition is vacuous. This does not contradict the real-valued detector on completely regular domains: Y is not T1.

For a target admitting a pair with strict specialization (equivalently containing a Sierpinski subspace), the certified P62–P63 detector already proves C_Z⇒C on arbitrary domains, with or without (T). Therefore the implication over the ENTIRE class of domains satisfying (T) holds for exactly those fixed targets containing a Sierpinski subspace. This is a consequence of the counterexample, not a replacement of the individual-domain question by universal target classification. The classification of detecting individual domains for other targets remains open.

No unrestricted P76 closure. No changes to main or solved counter.


## 8. Formal verification boundary

Local runtime: no lean or lake in PATH, and git ls-remote failed DNS (128). The full handwritten two-layer candidate is TraceCounterexample.lean, with explicit definitions of the prime base, its countable diagonal proof, the block upper topology, the clopen pullback, the finite trace and the fixed no-generator test. It imports the audited TraceInterior module. The stronger interval construction is written mathematics only.

Remote audit [49079743240](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49079743240), exact source commit 70c591d74d0a01b7245f4160f2639f91a3241369: detector job 150971817188 succeeded. All three probes discovered explicit terms and replayed them independently with Mathlib alone:
- sectionCompactLift: IsCompact.image hL hs
- finiteDoubleTrace: Finite.union (Finite.image s hL) (Finite.image t hL)
- countableOmission: Countable.union hC hD

All three independent reports use only propext, Classical.choice, Quot.sound. The integrated proof job 150971816982 subsequently failed. Its logs report an unavailable lemma Set.Infinite.exists_subset_countable_infinite in Mathlib 4.19, a dependent binder in the countable diagonal argument, a negated membership binder, subtype/product membership casts, one unnecessary-simpa lint, and missing Uncountable (Set ℕ) instance. The reports for section_clopen_tests, finite_consonant, block_not_countable, layer_clopen, good_compact and upper_good had only the allowed axioms; the whole file did NOT pass. Commit f3482d6df8e8941cf3345db1d30aaf26592671ba repairs these diagnostics using Set.Infinite.natEmbedding and an explicit Cantor diagonal proof. The new [audit 49080124471](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49080124471) was in progress at the last query, with Mathlib setup not yet complete. Do not claim the entire counterexample is Lean-certified before a successful integrated audit.

Reproduction: bash research/P76MetricPaths/check-trace-counterexample.sh with Lean 4.19.0 and Mathlib c44e0c8ee63ca166450922a373c7409c5d26b00b. Detector: use the separate pinned checkout 16f177aeb6c95e46960547de080a3ec3c0bcb098 and run node research/BridgeProIntake.mjs --frontier-report /absolute/path/to/TraceCounterexampleProbe.lean, followed by replay-counterexample-probes.py. Both are run by the branch-only workflow.


### Subsequent completed audit

The repaired two-layer source at f3482d6df8e8941cf3345db1d30aaf26592671ba **passed** the exact integrated audit [49080124471](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49080124471), replay job 150973008196. All 16 requested named reports, including prime_consonant, layer_two_consonant, layer_traces, all_cores_fail and counterexample, use only propext, Classical.choice and Quot.sound, and the strict audit script completed successfully. Detector job 150973007960 also succeeded. This supersedes the earlier pending-audit notice, but does not certify the interval strengthening.

The next written positive bridge is [RegionalEscape.md](RegionalEscape.md): local projected closed-set separation and relative countable mask compatibility give a joint Scott neighbourhood on a closed region, without assuming perfectness or (M). The refuted implication is not reopened.
