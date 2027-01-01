import Mathlib

/-!
# CarryReadoutFinite

Finite carry mechanism of anton's "Reading the carry" (n-f3a89710db), pp. 6-11, as exact integer
arithmetic; statements suggested by Pandoro131's referee note n-d4da3ab868 and cross-checked against
its replay.py. Gap maps with integrality as divisibility, digits `|a| <= 4`: G3 (8 | q-a,
q' = 9(q-a)/8), G2 (4 | q-a, q' = 3(q-a)/4), GX (extra digit b). Blocks: short = G3,G2,G3;
extra = G3,G2,GX; long = G3,G3,G2,G3. Only the finite mechanism, not the asymptotic theorem,
the matching/thinning lemmas or the linear-forms bound.
-/

namespace CarryReadoutFinite

def G3 (q a q' : ℤ) : Prop := 8 ∣ q - a ∧ q' = 9 * ((q - a) / 8)
def G2 (q a q' : ℤ) : Prop := 4 ∣ q - a ∧ q' = 3 * ((q - a) / 4)
def GX (q a b q' : ℤ) : Prop :=
  2 ∣ q - a ∧ 4 ∣ 3 * ((q - a) / 2) - b ∧ q' = 3 * ((3 * ((q - a) / 2) - b) / 4)

def Short (q q3 : ℤ) : Prop :=
  ∃ a1 a2 a3 q1 q2, |a1| ≤ 4 ∧ |a2| ≤ 4 ∧ |a3| ≤ 4 ∧ G3 q a1 q1 ∧ G2 q1 a2 q2 ∧ G3 q2 a3 q3
def Extra (q q3 : ℤ) : Prop :=
  ∃ a1 a2 a3 b q1 q2, |a1| ≤ 4 ∧ |a2| ≤ 4 ∧ |a3| ≤ 4 ∧ |b| ≤ 4 ∧
    G3 q a1 q1 ∧ G2 q1 a2 q2 ∧ GX q2 a3 b q3
def Long (q q4 : ℤ) : Prop :=
  ∃ a1 a2 a3 a4 q1 q2 q3, |a1| ≤ 4 ∧ |a2| ≤ 4 ∧ |a3| ≤ 4 ∧ |a4| ≤ 4 ∧
    G3 q a1 q1 ∧ G3 q1 a2 q2 ∧ G2 q2 a3 q3 ∧ G3 q3 a4 q4

theorem readout (v a : ℤ) (hv : |v| ≤ 4) (ha : |a| ≤ 4) (h8 : 8 ∣ 9 * v - a)
    (h4 : |(9 * v - a) / 8| ≤ 4) : v = a := by
  rw [abs_le] at hv ha h4
  omega

theorem forward_short (q q3 : ℤ) (hq : |q| ≤ 144) (h : Short q q3) : |q3| ≤ 135 := by
  obtain ⟨a1, a2, a3, q1, q2, h1, h2, h3, ⟨d1, e1⟩, ⟨d2, e2⟩, ⟨d3, e3⟩⟩ := h
  rw [abs_le] at *
  omega

theorem forward_extra (q q3 : ℤ) (hq : |q| ≤ 138) (h : Extra q q3) : |q3| ≤ 138 := by
  obtain ⟨a1, a2, a3, b, q1, q2, h1, h2, h3, hb, ⟨d1, e1⟩, ⟨d2, e2⟩, ⟨d3, d3', e3⟩⟩ := h
  rw [abs_le] at *
  omega

theorem forward_long (q q4 : ℤ) (hq : |q| ≤ 138) (h : Long q q4) : |q4| ≤ 144 := by
  obtain ⟨a1, a2, a3, a4, q1, q2, q3, h1, h2, h3, h4, ⟨d1, e1⟩, ⟨d2, e2⟩, ⟨d3, e3⟩, ⟨d4, e4⟩⟩ := h
  rw [abs_le] at *
  omega

theorem backward_short (q q3 : ℤ) (h9 : 9 ∣ q) (hq : |q3| ≤ 36) (h : Short q q3) : |q| ≤ 36 := by
  obtain ⟨a1, a2, a3, q1, q2, h1, h2, h3, ⟨d1, e1⟩, ⟨d2, e2⟩, ⟨d3, e3⟩⟩ := h
  rw [abs_le] at *
  omega

theorem backward_extra (q q3 : ℤ) (h9 : 9 ∣ q) (hq : |q3| ≤ 36) (h : Extra q q3) : |q| ≤ 36 := by
  obtain ⟨a1, a2, a3, b, q1, q2, h1, h2, h3, hb, ⟨d1, e1⟩, ⟨d2, e2⟩, ⟨d3, d3', e3⟩⟩ := h
  rw [abs_le] at *
  omega

theorem backward_long (q q4 q1 : ℤ) (h3 : 3 ∣ q) (hq : |q4| ≤ 36)
    (h : ∃ a1 a2 a3 a4 q2 q3, |a1| ≤ 4 ∧ |a2| ≤ 4 ∧ |a3| ≤ 4 ∧ |a4| ≤ 4 ∧
      G3 q a1 q1 ∧ G3 q1 a2 q2 ∧ G2 q2 a3 q3 ∧ G3 q3 a4 q4) :
    |q| ≤ 36 ∧ |q1| ≤ 36 := by
  obtain ⟨a1, a2, a3, a4, q2, q3, h1, h2, h3', h4, ⟨d1, e1⟩, ⟨d2, e2⟩, ⟨d3, e3⟩, ⟨d4, e4⟩⟩ := h
  rw [abs_le] at *
  have s3 : -36 ≤ q3 ∧ q3 ≤ 36 := by omega
  have s2 : -52 ≤ q2 ∧ q2 ≤ 52 := by omega
  have s1 : -36 ≤ q1 ∧ q1 ≤ 36 := by omega
  obtain ⟨k1, hk1⟩ := d1
  have sb : -4 ≤ (q - a1) / 8 ∧ (q - a1) / 8 ≤ 4 := by omega
  refine ⟨⟨?_, ?_⟩, abs_le.2 s1⟩ <;> omega

theorem carry_readout (q q1 q4 : ℤ) (h9 : 9 ∣ q) (hq1 : |q1| ≤ 36) (hq4 : |q4| ≤ 36)
    (h : ∃ a1 a2 a3 a4 q2 q3, |a1| ≤ 4 ∧ |a2| ≤ 4 ∧ |a3| ≤ 4 ∧ |a4| ≤ 4 ∧
      G3 q a1 q1 ∧ G3 q1 a2 q2 ∧ G2 q2 a3 q3 ∧ G3 q3 a4 q4) :
    ∃ a1, |a1| ≤ 4 ∧ q = 9 * a1 := by
  obtain ⟨a1, a2, a3, a4, q2, q3, h1, h2, h3, h4, ⟨d1, e1⟩, ⟨d2, e2⟩, ⟨d3, e3⟩, ⟨d4, e4⟩⟩ := h
  refine ⟨a1, h1, ?_⟩
  rw [abs_le] at *
  omega

end CarryReadoutFinite
