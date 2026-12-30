/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import Reference.Map
public import Reference.Sanity

/-!
# Reference root for flagship statement review

This module is the Lake root of the `Reference` library. It imports the
statement map and the sanity lemmas. Challenge and Solution declare the
same names, so they are built separately by comparator rather than from
this root.

The library is not a default target, is not imported by `ValuationTheory`
or `Examples`, and is not scanned by `scripts/check_axioms.py`.
-/
