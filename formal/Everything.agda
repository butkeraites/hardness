{-# OPTIONS --safe #-}

-- Aggregator module: importing every module in the library so that a single
-- `agda --safe Everything.agda` in CI type-checks the whole development.
-- Add an `import` line here for every new module.

module Everything where

import Smoke
import Reals.Interface
import Hardness.Bounded
import Hardness.MeanViolation
import Reals.Trivial
import Reals.Rational
