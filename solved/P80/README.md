# P80 · Real consonance by return-patch maps

**Visual proof**

- [m79 visual proof (MP4)](https://raw.githubusercontent.com/luiscnoguera/Topology-Open-Problems/44b026ba30af4d3ece649f6e033cb5f0367049f6/media/proof-series/m79-visual-proof.mp4)

Chapter 3, Question 17, printed p. 20, real-consonant clause (draft marginal 79). [Book draft](https://carmamaths.org/resources/jon/Preprints/Books/Open%20Probs%20in%20Top/open2.pdf#page=30).

**Answer.** For an arbitrary topological space X, equality of the compact-open and Isbell topologies on C(X,ℝ) is equivalent to the existence of a continuous surjection p:L→X from a regular locally compact source satisfying the return-patch condition. No Hausdorff, quotient or compact-covering assumption is imposed on the destination or map.

A return patch D is clopen in L, and every cover of D by inverse images of open sets in X has a finite subcover. Equivalently, its image is compact. In the map condition, finite tests from these patches must recover the relative Scott neighborhoods of cozero opens. The compact images of the selected patches yield the compact generators needed for the Isbell tests. Conversely, given real consonance, use the discrete copy of X: every compact cozero-test generator lifts to a clopen return patch. This proof does not require that the patch be compact in the source. The manuscript includes a compact non-Hausdorff case showing why the stronger requirement on genuine compact Hausdorff source witnesses cannot replace return patches.

[Full proof and limitations](https://github.com/luiscnoguera/Topology-Open-Problems/blob/a600e04e989653ec0122a4045ac35fba1471cfe6/research/P80ReturnPatches.md) · [Integrated Lean equivalence](P80ReturnPatches.lean) · [Exact successful audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49031892873/job/150817583360) · [Replay](../../research/check-archived-function-solutions.sh).

The [cover-tree reformulation](https://github.com/luiscnoguera/Topology-Open-Problems/blob/85443a078f64792166e248653345b8a1e06a52d0/research/P80CoverSelection.md) is an alternative description of the top-profile version, not a second solution. This answers the book by a certificate class of maps; it does not identify a classical quotient class or assert priority.

[Local archive audit for the book-level declarations](../../research/archived-function-solutions-axioms.txt).
