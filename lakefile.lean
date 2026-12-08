import Lake
open Lake DSL

package «buildingup-paper-submission» where

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @
  "fc4f59e577feb1a4956671bc04ac18aaaf8cd842" -- Mathlib v4.36.0

/-- Modular components, section entry points, and verification modules. -/
@[default_target]
lean_lib Formalization where
  srcDir := "."

/-- Generated statement-only modules consumed by Comparator. -/
lean_lib ComparatorChallenges where
  srcDir := "."
