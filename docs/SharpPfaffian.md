# Analytic Pfaffian extension of the log-Noetherian structure

**Start with [`sharp_ln_pfaffian_original`](../SharpPfaffian/Pfaffian/Original.lean).**
It proves the closed proposition `OriginalClaims` in the namespace
`SharpLN.Pfaffian`. This is [Theorem 1.1](../papers/sharp-ln/paper.pdf)
on the paper's reading of (146)–(148).
[Theorem 1.2](SharpLN.md) supplies the LN base. It has a separate
proof and verification record.

## What the theorem says

The language expands the ordered real field with real parameters,
real LN graphs and the output graphs of analytic chains on open LN
cells with analytic walls. Each partial derivative of state $i$
is a base-definable function of states $1,\ldots,i$. The output
is an analytic function given by a base-definable map of the states.
The maps need be defined only at the attained arguments.
The [witness](../SharpPfaffian/Pfaffian/Witness.lean) uses actual
Fréchet derivatives on coordinate vectors. The initial state
images need no definability or cost assumption.

One filtration with monotone primitive-recursive exponents $e,u$
has the following properties.

- It exhausts exactly the first-order definable sets in the chosen
  language. The sharp polynomial, Boolean, cylinder and projection
  rules hold at their stated pairs.
- A set of format $F$ and degree $D$ has at most $(D+2)^{e(F)}$
  connected components, in every arity.
- Any $N\ge1$ sets at that pair admit a compatible cylindrical
  partition with at most $(N+D+2)^{e(F)}$ cells. Each cell costs
  at most $(u(F),(D+2)^{e(F)})$. Every finite wall at every level
  is first-order definable in the same language.
- Original LN graphs of arity $a$ and integer format $k$ cost
  $(\max(2,k,a),1)$. This includes bounds on an unattained infimum
  and all the recursive rounding conventions in `SharpLN`.

Fix a family of Pfaffian graphs and a common primitive-recursive
bound in $k$ on their stage, format and degree in one tower.
Then the same filtration can give the family the original
degree-one charges as well. The [finite-data comparison](../SharpPfaffian/Pfaffian/Counted.lean)
shows how to meet this condition by counting the chain length,
domain, literal prefix rules and output map. The
[scalar counterexample](../papers/sharp-ln/formal/PfaffianCharge.lean)
shows why counting just a small restriction of each rule is insufficient.

## Other closed results

| Name in `SharpLN.Pfaffian` | Range |
| --- | --- |
| [`all_choices`](../SharpPfaffian/Pfaffian/Original.lean) | Every choice of named witnesses, including all supported outputs on arbitrary open definable domains |
| [`input_comparison`](../SharpPfaffian/Pfaffian/Original.lean) | Simultaneous charges from bounds on the actual base data |
| [`o_minimal`](../SharpPfaffian/Pfaffian/Line.lean) | Decomposition into intervals and points over any set of real parameters |
| [`relative_extension`](../SharpPfaffian/Pfaffian/Main.lean) | Arbitrary effectively sharp base, triangular $C^1$ systems, full joint graphs and tests of the states, input and extra free coordinates |

The [analytic branch theorem](../SharpPfaffian/Geometry/README.md)
handles counted analytic extensions locally independent of later
states. Its family theorem combines these with ordinary prefix rules.

## Proof guide

1. [Restrict the LN-exponential theorem](../SharpPfaffian/Extension/LNBase.lean)
   to the LN language. The [reduct proof](../SharpPfaffian/Extension/Reduct.lean)
   keeps the costs and constructs partitions within the reduct.
2. Obtain [differentiable pieces](../SharpPfaffian/Smooth/Geometry.lean)
   with controlled tangent spaces by dimension descent. Use
   [transverse crossings](../SharpPfaffian/Geometry/Estimate.lean)
   to bound components over compact tests. The [uniform partition criterion](../SharpPfaffian/Uniform.lean)
   turns the bounds into effective cells.
3. [Recover a partial scalar graph](../SharpPfaffian/Geometry/RecoveryCost.lean)
   from the regular part and the thin remainder. The [scalar step](../SharpPfaffian/Geometry/Step.lean)
   consults the preceding exponent at a format independent of that exponent.
4. [Iterate the bounds](../SharpPfaffian/Tower/Bounds.lean) by primitive
   recursion jointly in stage and format. [Substitute earlier states](../SharpPfaffian/Chain/Budgets.lean)
   to charge the full graph and its tests. The [union](../SharpPfaffian/Tower/Union.lean)
   bounds all expressions at a given pair in one common stage.
5. [Select the analytic generators](../SharpPfaffian/Pfaffian/Selection.lean),
   [retain all original LN minima](../SharpPfaffian/Pfaffian/OriginalCharges.lean)
   and [identify definability of the cells and walls](../SharpPfaffian/Extension/Language.lean).
   The [filtration fields](../SharpPfaffian/Pfaffian/Claims.lean)
   specify both polynomial bounds and their coefficient lists.

## Verification

From the repository root run

```sh
lake exe cache get
python scripts/check_extensions.py pfaffian --replay
```

The root Lake project builds `SharpPfaffian` and the shared
first-order comparison in `PeriodLanguage`. See the
[replay guide](Extensions.md#rebuild-and-replay) for the checks
on exported bodies, private declarations and forbidden dependencies.
[Target list](pfaffian-targets.txt) · [Export checksum](pfaffian-export.sha256)

On 19 December 2026 all 135 new modules compiled on Windows with
Lean 4.35.0, `autoImplicit=false` and `warningAsError=true`, using
direct Lean builds in import order. The audit checked 95 targets,
2,577 project declarations and 69,842 declarations including
dependencies. Only `propext`, `Classical.choice` and `Quot.sound`
were permitted. Six negative controls passed, including rejection
of an unused private axiom and of the wrong closed theorem type.

Lean's default kernel, `lean4lean` and Nanoda all accepted the
same 567,520,935-byte export. These checks establish the formal
statements. Identifying them with the intended reading of the
manuscript is a separate mathematical review.
