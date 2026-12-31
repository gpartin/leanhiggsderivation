# C19 Higgs-sector investigation in Lean 4

**Result so far.** The V3.7 vacuum gives the transverse Ψ mode a native mass parameter of 19. The uniform radial χ mode has zero quadratic restoring force there. No positive stationary dent below 19 with fixed uniform Ψ can reproduce both the second and third radial derivatives of the Standard Model tree-level quartic. The full electroweak mechanism remains open.

## Reproduce

Install Lean through elan, Git and Python 3.10 or newer. From the repository root run

~~~sh
lake exe cache get
python verify.py
~~~

The verifier builds the library, checks the two project revisions and audits 20 declarations in [Audit.lean](Audit.lean). It separately compiles the pinned KG companion proof of periodic first-variation agreement and audits that declaration. The build may report Lean module migration warnings. A successful build certifies the stated mathematical results only.

## Starting point

The dependency lock pins [C19Core](https://github.com/gpartin/C19Core/tree/6e13055f085dd4d867eaabdab9ec70e44fb68b7c) and [LeanKleinGordonDerivation](https://github.com/gpartin/LeanKleinGordonDerivation/tree/4b998de2fce96002494dd4073f126c47b00be816). Both fields are complex three-vectors. We use the directed six-face and twelve-edge lattice with weights 2 and 1, the exterior-area energy, the full χ spring and the synchronous centered update. The action specifies χ₀ = 19, B = 1 and κ = 19.

[Root.lean](LeanHiggsDerivation/Root.lean) applies the imported stationarity theorem for both equations. The theorem 'sameAction' verifies equality of the two C19Core encodings before any restriction. On uniform fields the bond energies vanish and the site energy reduces to

$$U(p,c)=\frac{(\|c\|^2-361)^6}{4\cdot19^8}
+\frac{\|c\|^2\|p\|^2}{2}+\frac{\|p\|^4}{4}.$$

Here p denotes Ψ and c denotes χ. For a uniform vacuum with p = 0 and ‖c‖ = 19, the complete quadratic term in any homogeneous displacement (t a, t b) is 361 t² ‖a‖² / 2. Pure χ displacements first contribute at order six or higher. See [Response.lean](LeanHiggsDerivation/Response.lean).

## Eight research stages

| Stage | Verified result | Remaining test |
|---|---|---|
| HIGGS-001 Symmetries | [Phases](LeanHiggsDerivation/Phases.lean) proves independent global phase invariance including both bond types. | Classify remaining symmetries and derive their discrete currents. Global symmetry alone does not establish a local gauge freedom. |
| HIGGS-002 Backgrounds | [Vacuum](LeanHiggsDerivation/Vacuum.lean) classifies all uniform global minima against arbitrary competitors. [Dent](LeanHiggsDerivation/Dent.lean) derives the radial balance condition at fixed Ψ. | Classify and test stability of nonuniform and rotating solutions with both fields live. |
| HIGGS-003 Oscillations | 'jointExpansion' covers every uniform complex displacement of both fields. [Scalar](LeanHiggsDerivation/Scalar.lean) applies the transverse tangent theorem. | Resolve the coupled spectrum at finite momentum on occupied backgrounds. |
| HIGGS-004 Particle content | 'massIdentification' matches the uniform matter curvature to the imported continuum Klein–Gordon operator for finite mode sums. | Identify a massive scalar, three massive vector modes and a massless electromagnetic mode in one state, including the longitudinal degrees of freedom. |
| HIGGS-005 Effective field | 'chiFlat' rules out quadratic restoring energy along every bare uniform χ direction in the quiet vacuum. | Derive a normalized collective field from dynamical response. Show that the same state supplies both the kinetic and potential terms. |
| HIGGS-006 Potential and coupling | 'contrast', 'noExactQuartic', 'dentMismatch' and 'quarticRatio' exclude the proposed bare radial matches within their specified domains. | Recover the effective self-interactions and mass ratios, including normalization and scale dependence. No prediction of 4/31. |
| HIGGS-007 Interactions | 'modulation' derives how changing χ changes the Ψ mass squared. | Derive the electroweak representations, unbroken charge, vector and fermion couplings, and eventually observable production and decay relations. |
| HIGGS-008 History | 'exactTop' gives a stationary counterexample to universal settling. 'noExactMerge' establishes injectivity of the two-layer step. | Test coarse-grained selection only after identifying a successful state. Reversibility allows statistical relaxation. |

## Why Klein–Gordon matters

The free scalar wave equation is a necessary check for a candidate Higgs excitation. It does not identify the particle. The imported polarization is entirely in Ψ and displaces χ by zero. The mass coefficient agrees exactly with the curvature of the Ψ slice. The imported theorem concerns continuum finite mode sums, not exact continuum motion of every nonlinear lattice history. The [upstream bridge](https://github.com/gpartin/LeanKleinGordonDerivation/blob/9b1b2a559751765e9b89bbc8450436ecde3aa734/Bridge/KGBridge.lean) compares first variations on periodic boxes.

## Why a static dent fails

For a tree-level comparison potential b(x²−v²)² plus a constant, the derivatives at its minimum satisfy v U'''(v) = 3 U''(v). At any stationary radial dent 0 < r < 19 with Ψ fixed, V3.7 gives r U'''(r) < 3 U''(r). This excludes matching even if the depth and population are adjustable. Neither proof covers a collective mode in which the matter field responds to the disturbance.

These are native, classical results. There is no internal calibration to GeV, quantization, experimental comparison or identification of χ with the Higgs field. For the comparison theory see the [Particle Data Group review, section 11.2](https://pdg.lbl.gov/2025/reviews/rpp2025-rev-higgs-boson.pdf). See [design notes](DESIGN.md) for scope and provenance.

[Support independent mathematical research](https://emergentphysicslab.com/sponsor)
