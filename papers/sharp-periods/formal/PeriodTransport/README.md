# Transport of real polynomial moments

The results address the integral differentiation and vertical relations used in
§§4.2 and 4.4, by direct integration on the radius-two ball. Import
`PeriodTransport` and open `SharpPeriods.Transport`.

## What is proved

* `verified : Claims` gives integrability, linearity in the numerator,
  Fréchet differentiability in all label coefficients, the connection
  formula for any polynomial lift of a direction, and the vanishing of
  vertical relations.
* `volume_verified : VolumeClaims` identifies the actual weighted volume
  with a polynomial moment and differentiates its moving numerator.
* `varying_derivative` allows any jointly C¹ numerator. `period_derivative`
  works on arbitrary compact spatial regions with explicit uniform bounds.

The polynomial hypotheses are an open parameter set with `PolyUnits` and
a negative label at each point on the spatial sphere. A unit lift translates
one label by a constant. Its coefficients must vary continuously through
some bounded degree. The formula at a parameter holds for **every** lift
of the chosen direction there. The volume theorem also uses the strict
roof inequality in `Volumes.admissible`.

## Why crossings are integrable

`Factor` and `Density` replace each positive inverse square root by
$t\sqrt t/(t^2+\varepsilon)$. The logarithmic slope lies between
$-1/2$ and $3/2$. The resulting products vanish locally at the boundary.
`Divergence` and `Lift` give integration by parts on the fixed compact
set and the differential identity for the products.

In `Mass`, multiplying a unit field by its label makes it vertical.
The divergence identity bounds the integral by a constant times the
integral with that extra label inserted. Inserting every label gives
a continuous majorant, and Fatou's lemma gives integrability of the
limiting density.

`Deficit` repeats the estimate with the eighth root of
$\varepsilon/(t^2+\varepsilon)$ on one label. Its additional logarithmic
slope is at least $-1/4$. Summing these estimates bounds the missing mass
by a constant times $\varepsilon^{1/8}$. In `Vertical` and `Approximation`
the same deficit controls the error in each differentiated integral.
`Derivative` and `Local` thus obtain locally uniform convergence of
the derivatives in operator norm. `Polynomial`, `Moments`, and `Volume`
specialize these results to the coefficient space and the strict region.

The [finite system and flat reduction](../../../../docs/SharpPeriods.md#flat-equations-for-weighted-volumes)
supply the polynomial lifts on a dense open set and bound the number
of moments. Regularity at singular parameters is a separate question.
