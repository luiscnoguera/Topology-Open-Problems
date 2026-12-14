# m129: Why the square of the double arrow has exact rank four

**[Watch the full-width 40-second 3D proof in English](m129-double-arrow-3d-en.mp4)** · [Spanish 3D cut](m129-doble-flecha-3d.mp4) · [Original 36-second animation](m129-doble-flecha.mp4) (on-screen text, no audio) · [Written proof and Lean audit](../../solved/m129/README.md) · [Book draft, Chapter 6, Problem 1](https://carmamaths.org/resources/jon/Preprints/Books/Open%20Probs%20in%20Top/open2.pdf#page=58)

The natural projection gives a presentation with fibers of at most four points. The animation shows the sharp lower bound. At an interior label outside the boundaries of the countably many projected closed network sets, each such set that meets the fiber contains all four directional limits. The outer-network property then forces any carrier meeting that fiber to contain it entirely. The same proof gives exact rank 2^r for D^r. In the 3D diagram the plane holds the projection labels, and the height only marks which of the four sign pairs a point represents. The disk drawn on the plane is a neighborhood inside the projected network member, not the whole projected member. Sequences in that member are shown as dots, not as paths in the double-arrow space. The last step marks a hypothetical carrier meeting at most three of the four points and exhibits the excluded fourth point.

The written proof credits Casarrubias Segura, Okunev and Paniagua Ramírez for documenting the 3-versus-4 question; Avilés and Krupski for the boundary-avoidance method; and Kubiś, Okunev and Szeptycki for the network formulation. See the linked proof for the exact dependencies and scope of the Lean audit.

## Render locally

Install Python, Pillow, FFmpeg with libx264, and DejaVu Sans, Sans Mono and Serif fonts. If those fonts are not in the default Linux path, set `ANIMATION_FONT_DIR` to their directory. Run:

```sh
python -m pip install Pillow
python render_3d_en.py --output m129-double-arrow-3d-en.mp4
python render_3d.py --output m129-doble-flecha-3d.mp4
python render.py --output m129-doble-flecha.mp4
```

Optional: add `--contact-sheet contact.png` to inspect representative frames. No API key or video-generation service is used.
