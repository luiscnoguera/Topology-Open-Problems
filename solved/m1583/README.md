# m1583 — When every compact-lift sequence-covering map is biquotient

**Visual proof**

- [m1583 visual proof (MP4)](https://raw.githubusercontent.com/luiscnoguera/Topology-Open-Problems/e180fa7f167223b7f07abd6ffca6cd397a71700d/media/proof-series/m1583-visual-proof.mp4)

[Chapter 68, Q3, draft p. 726](https://carmamaths.org/resources/jon/Preprints/Books/Open%20Probs%20in%20Top/open2.pdf#page=736). The book uses the Gruenhage–Michael–Tanaka compact-lift convention: each set consisting of a convergent sequence and its limit is the image of a compact subset. Such a set is called a sequence set below, including a singleton.

**Answer.** A Hausdorff space has the stated property exactly when every point has a neighborhood that is the set of a sequence converging to it, including its limit. The neighborhood need not be open as a set; it must contain an open neighborhood.

## Project reconstruction

Suppose y has a sequence neighborhood C. For a compact-lift map f and an open cover of its fiber at y, lift C to a compact set K with f[K] = C. Take finitely many cover members whose union W covers K intersected with the fiber. K minus W is compact and its image is closed in the Hausdorff target and misses y. Therefore C minus that image, which is still a neighborhood of y, lies in f[W]. This proves biquotience.

Conversely let X be the disjoint topological sum of one copy of each sequence set in Y, with the natural map f to Y. Singleton copies give surjectivity; each sequence set is compact and its copy supplies the required lift. For each point in the fiber at y, take its entire summand if y is a limit of a sequence enumerating that summand. Otherwise y is isolated in the summand, and its singleton is an open cover member. This isolation holds because the summand is finite or is a convergent sequence set with a different limit in a Hausdorff space. Biquotience gives finitely many such cover members whose images jointly contain a neighborhood of y. Each image is a sequence set converging to y (allowing a singleton), so their finite union is again such a set, by interleaving the finitely many sequences. The empty space satisfies the characterization vacuously.

## Credit and scope

The classification is known: Shou Lin, Kedian Li and Ying Ge, [*Convergent-sequence spaces and sequence-covering mappings*](https://math.uh.edu/~hjm/Vol39-4.html), Houston J. Math. 39(4) (2013), 1367–1384. The [bridge-reuse report](https://github.com/luiscnoguera/Topology-Open-Problems/blob/9070ad63272d89f0f93c16edac3d15b168296021/research/bridge-reuse/VERIFIED-BRIDGE-HANDOFF.md) records the project's compact-remainder bridge. This page gives the complete written reconstruction for the question's convention and does not claim priority or a full Lean formalization. The abstract of the cited article alone is not a substitute for checking which convention is in use.
