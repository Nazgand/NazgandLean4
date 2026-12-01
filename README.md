# NazgandLean4: Nazgand's Lean4 Math Code

Get started by installing Lean here: https://lean-lang.org/install/

To use this project, follow the instructions at https://leanprover-community.github.io/install/project.html#working-on-an-existing-project

# Favorite Theorems In NazgandLean4

`SymmetricArgumentSumRuleTensor` should be [the most impressive result of NazgandLean4] when paired with `ExistsUniqueArgumentSumRuleTensor`.
- info: NazgandLean4/HomogeneousLinearDifferentialEquationsOfConstantCoefficients/ArgumentSumRule.lean:422:0: 'SymmetricArgumentSumRuleTensor' depends on axioms: [propext, Classical.choice, Quot.sound]

- info: NazgandLean4/HomogeneousLinearDifferentialEquationsOfConstantCoefficients/ArgumentSumRule.lean:385:0: 'ExistsUniqueArgumentSumRuleTensor' depends on axioms: [propext, Classical.choice, Quot.sound]

`SymmetricArgumentSumRuleTensor` superseded `SymmetricArgumentSumRuleMatrix`.
- info: NazgandLean4/HomogeneousLinearDifferentialEquationsOfConstantCoefficients/ArgumentSumRule.lean:240:0: 'SymmetricArgumentSumRuleMatrix' depends on axioms: [propext, Classical.choice, Quot.sound]

`ExistsUniqueArgumentSumRuleTensor` superseded `ExistsUniqueArgumentSumRuleMatrix`.
- info: NazgandLean4/HomogeneousLinearDifferentialEquationsOfConstantCoefficients/ArgumentSumRule.lean:221:0: 'ExistsUniqueArgumentSumRuleMatrix' depends on axioms: [propext, Classical.choice, Quot.sound]

- info: NazgandLean4/HomogeneousLinearDifferentialEquationsOfConstantCoefficients/StandardBasis.lean:245:0: 'SolutionStandardBasisForm' depends on axioms: [propext, Classical.choice, Quot.sound]

`ExistsUniqueArgumentSumRuleMatrix` superseded `RuesDiffArgumentSumRule`.
- info: NazgandLean4/RootOfUnityExponentialSum/Basic.lean:678:0: 'RuesDiffArgumentSumRule' depends on axioms: [propext, choice, Quot.sound]

# Useful Commands

`lake update`
`lake exe cache get`
`lake exe mk_all`
`lake build`
`elan run leanprover/lean4:v4.36.0 lake build`

# Mirrors

https://github.com/Nazgand/NazgandLean4

https://gitlab.com/Nazgand/NazgandLean4

https://codeberg.org/Nazgand/NazgandLean4