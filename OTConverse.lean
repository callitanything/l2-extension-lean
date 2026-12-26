module

public import OTConverse.MainTheorems

/-!
# A Converse to the Ohsawa–Takegoshi Extension Theorem for Bounded Domains

Import this module for the full library and open `OTConverse`.

## Main results

* `OTConverse.converse` (Theorem 1.3) characterizes extension for all weights.
* `OTConverse.boundedWeights` (Theorem 1.4) treats weights bounded above.
* `OTConverse.separation` (Theorem 1.5) constructs a domain distinguishing them.
* `OTConverse.oneWeight` (Theorem 4.1) compares four tests for a fixed weight.

## Using individual implications

For the implications from qualitative to quantitative extension, see
`OTConverse.ExtendsWeightedLines.hasOT` and `OTConverse.ExtendsLines.hasBoundedOT`.
Both accept `OTConverse.isOTConstant_otConstant` as the proof that a family of
constants works. For a single weight use `OTConverse.HasPointEstimate.lines`
or `OTConverse.ExtendsLines.hasOTAt`.

## Smaller imports

* `OTConverse.Basic.Properties` defines the extension properties and presentations.
* `OTConverse.Envelope.Universal` proves the universal property of a schlicht envelope.
* `OTConverse.Weights.Continuation` treats continuation of functions of finite norm.
* `OTConverse.Weights.Equivalence` proves the implications for one or all weights.
* `OTConverse.Separation.Criterion` separates the properties given a nonextendible weight.

The analytic definitions, including `KahlerExtension.IsPSHOn` and
`KahlerExtension.weightedIntegral`, are shared with the complete Kähler domain library.
-/
