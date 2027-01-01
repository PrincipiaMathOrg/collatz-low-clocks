import Mathlib
import Collatz.Community.Ledger.B17YForms

set_option maxRecDepth 100000
set_option maxHeartbeats 6400000

/-!
# Joint B18 c head16 affine forms

Source: delegate `lean-2d5b5ff0be91`, paper `n-21d2200c14`.
For `c = 196608 * m + 212362` and the accelerated step `T`
from `B17YForms`, parity is `m`-independent through clock 16
(all intermediate slopes even), and

* `T^[15] c = 162 * m + 175`, `T^[16] c = 243 * m + 263`;
* `T^[15] (9 * c - 1) = 81 * (162 * m + 175) - 1`,
  `T^[16] (9 * c - 1) = 6561 * m + 7087
  = 27 * (243 * m + 263) - 14`.

Proof: explicit affine chains checked by `chain_sound`
from `B17YForms` (landed stage 3 of `lean-0677eb5a0790`).
Exact mirror: `audit/verify_lean_f_b18_chead16.py` ALL PASS;
paper script `audit/verify_thinking_e_b18_c_progression.py`
ALL PASS.

Not proved: the remaining 18717/18808 endpoint `Q(c)`
cases, any pair argument, MarkedRows, or Collatz. This is
only the head16 entry reduction. No axioms beyond the
standard ones; no `native_decide`.
-/

namespace CollatzConjecture.B18CHead16

open CollatzConjecture.B17YForms

theorem head15_c (m : ℕ) :
    T^[15] (212362 + 196608 * m) = 175 + 162 * m :=
  chain_sound (p := (212362, 196608)) (q := (175, 162))
    (rest := [(106181, 98304), (159272, 147456), (79636, 73728), (39818, 36864), (19909, 18432), (29864, 27648), (14932, 13824), (7466, 6912), (3733, 3456), (5600, 5184), (2800, 2592), (1400, 1296), (700, 648), (350, 324), (175, 162)]) rfl rfl m

theorem head16_c (m : ℕ) :
    T^[16] (212362 + 196608 * m) = 263 + 243 * m :=
  chain_sound (p := (212362, 196608)) (q := (263, 243))
    (rest := [(106181, 98304), (159272, 147456), (79636, 73728), (39818, 36864), (19909, 18432), (29864, 27648), (14932, 13824), (7466, 6912), (3733, 3456), (5600, 5184), (2800, 2592), (1400, 1296), (700, 648), (350, 324), (175, 162), (263, 243)]) rfl rfl m

theorem head15_nine_c (m : ℕ) :
    T^[15] (1911257 + 1769472 * m) = 14174 + 13122 * m :=
  chain_sound (p := (1911257, 1769472)) (q := (14174, 13122))
    (rest := [(2866886, 2654208), (1433443, 1327104), (2150165, 1990656), (3225248, 2985984), (1612624, 1492992), (806312, 746496), (403156, 373248), (201578, 186624), (100789, 93312), (151184, 139968), (75592, 69984), (37796, 34992), (18898, 17496), (9449, 8748), (14174, 13122)]) rfl rfl m

theorem head16_nine_c (m : ℕ) :
    T^[16] (1911257 + 1769472 * m) = 7087 + 6561 * m :=
  chain_sound (p := (1911257, 1769472)) (q := (7087, 6561))
    (rest := [(2866886, 2654208), (1433443, 1327104), (2150165, 1990656), (3225248, 2985984), (1612624, 1492992), (806312, 746496), (403156, 373248), (201578, 186624), (100789, 93312), (151184, 139968), (75592, 69984), (37796, 34992), (18898, 17496), (9449, 8748), (14174, 13122), (7087, 6561)]) rfl rfl m

/-- Delegate package in `c = 196608 * m + 212362` form. -/
theorem head16 (m : ℕ) :
    T^[16] (196608 * m + 212362) = 243 * m + 263 ∧
    T^[16] (9 * (196608 * m + 212362) - 1)
        = 6561 * m + 7087 ∧
    6561 * m + 7087 = 27 * (243 * m + 263) - 14 ∧
    T^[15] (196608 * m + 212362) = 162 * m + 175 ∧
    T^[15] (9 * (196608 * m + 212362) - 1)
        = 81 * (162 * m + 175) - 1 := by
  have h9 : 9 * (196608 * m + 212362) - 1
      = 1911257 + 1769472 * m := by omega
  refine ⟨?_, ?_, by omega, ?_, ?_⟩
  · have h := head16_c m
    rwa [show 212362 + 196608 * m = 196608 * m + 212362 by ring,
      show 263 + 243 * m = 243 * m + 263 by ring] at h
  · rw [h9]
    have h := head16_nine_c m
    rwa [show 7087 + 6561 * m = 6561 * m + 7087 by ring] at h
  · have h := head15_c m
    rwa [show 212362 + 196608 * m = 196608 * m + 212362 by ring,
      show 175 + 162 * m = 162 * m + 175 by ring] at h
  · rw [h9]
    have h := head15_nine_c m
    rwa [show 14174 + 13122 * m
        = 81 * (162 * m + 175) - 1 by omega] at h

end CollatzConjecture.B18CHead16
