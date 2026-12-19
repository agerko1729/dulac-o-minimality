# Triangular graph geometry

Import [SharpPfaffian.Geometry](../Geometry.lean) for `SharpLN.Triangular.geometry_verified`. It proves the closed proposition `Claims`, covering polynomial graph extensions, a universal scalar extension, and locally triangular analytic systems. The branch and combined family results also have separate closed pairs, `branches_verified` with `BranchClaims` and `families_verified` with `FamilyClaims`. These results concern §§6, 10 and 12 of the [sharp LN paper](../../papers/sharp-ln/paper.tex).

| Result | Coverage |
| --- | --- |
| [`Descent.bound`](Estimate.lean) | Bounds the number of components of every prefix over compact tests. It uses clean intersections, compact extrema and transverse crossings on curves. |
| [`polynomial_extension`](SignExtension.lean) | Effective sharpness for polynomial derivative rules on open semialgebraic restrictions, with a direct proof using sign tests. |
| [`scalar_step`](Step.lean) | A single primitive recursive schedule works for every sharp base, including partial scalar coefficients. `scalar_step_family` admits any chosen subfamily at its given charges. |
| [`selected_cost`](BranchCost.lean) | Bounds the union of the fiber components chosen by a continuous section of an open set, without assuming the section is definable. |
| [`AnalyticSystem.output_cost`](AnalyticGraphs.lean) | Joint graphs and arbitrary base output tests have cost at most `(u F, (D+2)^(u F))` at stage `n`, the number of states. The rate `u` is monotone and primitive recursive. |

The [scalar reconstruction](RecoveryCost.lean) follows the continuous graph on open base cells of a thin envelope, then takes relative closure. The [analytic branch proof](Prepare.lean) freezes earlier coordinates and uses the one-variable identity theorem on each selected component. Two cylindrical decompositions identify the selected components from the base cells and their fiber incidences.

[AnalyticRow](LocalRule.lean) charges an open domain in the full input and state space and the scalar coefficient graphs there. Analyticity holds throughout that domain. Local independence of later states is required only near the attained graph. [AnalyticSystem](AnalyticSystem.lean) assumes a C¹ solution on an open base domain. Auxiliary branch choices introduce no named predicates in the resulting reduct. [Supplied](Omitted.lean) permits omitted or repeated arguments in analytic coefficients. [Presented](Families.lean) allows the resulting lower charges and ordinary partial chains in a single tower. The [ordinary chain interface](../Chain/Data.lean) allows arbitrary partial coefficient graphs with omitted or repeated prefix arguments.
