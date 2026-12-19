import Collatz.Community.Ledger.Row314AffineWordReplay

namespace CollatzConjecture.Row314AffineByteReplay
open Row314AffineWordReplay (run)
abbrev Form := ℕ × ℕ

/-- One row per high nibble. Each cell records the true eight-step intercept and stride. -/
def nibbles : ℕ → Array Form
  | 0 => #[(0,1), (1,81), (2,81), (2,81), (1,27), (1,27), (1,27), (8,243), (2,27), (10,243), (2,27), (4,81), (2,27), (2,27), (5,81), (5,81)]
  | 1 => #[(1,9), (2,27), (20,243), (20,243), (1,9), (1,9), (8,81), (8,81), (1,9), (26,243), (1,9), (242,2187), (10,81), (10,81), (10,81), (91,729)]
  | 2 => #[(2,9), (11,81), (4,27), (4,27), (13,81), (13,81), (13,81), (38,243), (2,9), (121,729), (2,9), (14,81), (5,27), (5,27), (5,27), (137,729)]
  | 3 => #[(2,9), (17,81), (17,81), (17,81), (2,9), (2,9), (161,729), (161,729), (20,81), (56,243), (20,81), (19,81), (20,81), (20,81), (182,729), (182,729)]
  | 4 => #[(1,3), (7,27), (22,81), (22,81), (8,27), (8,27), (8,27), (206,729), (26,81), (71,243), (26,81), (8,27), (26,81), (26,81), (76,243), (76,243)]
  | 5 => #[(1,3), (80,243), (242,729), (242,729), (1,3), (1,3), (28,81), (28,81), (10,27), (29,81), (10,27), (263,729), (10,27), (10,27), (91,243), (91,243)]
  | 6 => #[(4,9), (94,243), (11,27), (11,27), (11,27), (11,27), (11,27), (890,2187), (4,9), (101,243), (4,9), (103,243), (107,243), (107,243), (107,243), (319,729)]
  | 7 => #[(13,27), (4,9), (37,81), (37,81), (13,27), (13,27), (38,81), (38,81), (40,81), (350,729), (40,81), (118,243), (121,243), (121,243), (364,729), (1093,2187)]
  | 8 => #[(2,3), (125,243), (14,27), (14,27), (44,81), (44,81), (44,81), (43,81), (5,9), (395,729), (5,9), (134,243), (5,9), (5,9), (137,243), (137,243)]
  | 9 => #[(17,27), (47,81), (47,81), (47,81), (17,27), (17,27), (16,27), (16,27), (17,27), (49,81), (17,27), (445,729), (152,243), (152,243), (152,243), (1367,2187)]
  | 10 => #[(2,3), (155,243), (53,81), (53,81), (161,243), (161,243), (161,243), (479,729), (2,3), (1457,2187), (2,3), (164,243), (56,81), (56,81), (56,81), (167,243)]
  | 11 => #[(20,27), (19,27), (19,27), (19,27), (20,27), (20,27), (175,243), (175,243), (20,27), (59,81), (20,27), (179,243), (182,243), (182,243), (182,243), (1640,2187)]
  | 12 => #[(8,9), (62,81), (188,243), (188,243), (7,9), (7,9), (7,9), (190,243), (22,27), (64,81), (22,27), (65,81), (22,27), (22,27), (593,729), (593,729)]
  | 13 => #[(8,9), (67,81), (202,243), (202,243), (8,9), (8,9), (206,243), (206,243), (71,81), (23,27), (71,81), (209,243), (71,81), (71,81), (638,729), (638,729)]
  | 14 => #[(26,27), (647,729), (8,9), (8,9), (74,81), (74,81), (74,81), (661,729), (26,27), (668,729), (26,27), (674,729), (76,81), (76,81), (76,81), (2051,2187)]
  | 15 => #[(80,81), (26,27), (233,243), (233,243), (80,81), (80,81), (236,243), (236,243), (242,243), (238,243), (242,243), (719,729), (728,729), (728,729), (2186,2187), (6560,6561)]
  | _ => #[]

def byte (r : ℕ) : Form := (nibbles (r/16))[r%16]!

private theorem all_bytes :
    (List.range 256).all (fun r => decide (run 8 r 256 = some (byte r))) = true := by
  decide +kernel

theorem byte_sound {r : ℕ} (hr : r<256) (n : ℕ) :
    (shortcutStep^[8]) (r+256*n) = (byte r).1 + (byte r).2*n := by
  have ok := List.all_eq_true.mp all_bytes r (List.mem_range.mpr hr)
  exact Row314AffineWordReplay.sound _ _ _ _ _ (of_decide_eq_true ok) n

def jump (a s : ℕ) : Option Form :=
  if s%256=0 then
    let p := byte (a%256)
    some (p.1 + p.2*(a/256), p.2*(s/256))
  else none

theorem jump_sound {a s : ℕ} {p : Form} (h : jump a s = some p) (n : ℕ) :
    (shortcutStep^[8]) (a+s*n) = p.1+p.2*n := by
  by_cases hs : s%256=0
  · let r := a%256
    have out : ((byte r).1+(byte r).2*(a/256),(byte r).2*(s/256)) = p := by
      simpa [jump, hs, r] using h
    subst p
    have aa : r+256*(a/256)=a := Nat.mod_add_div _ _
    have ss : 256*(s/256)=s := by
      have div := Nat.mod_add_div s 256
      omega
    have arg : a+s*n = r+256*((a/256)+(s/256)*n) := by
      calc
        _ = (r+256*(a/256))+(256*(s/256))*n :=
          congrArg₂ Nat.add aa.symm (congrArg (fun q => q*n) ss.symm)
        _ = _ := by ring
    rw [arg,byte_sound (r:=r) (Nat.mod_lt _ (by decide : 0<256))]
    ring
  · simp [jump,hs] at h

def walk : ℕ → ℕ → ℕ → ℕ → Option Form
  | 0,tail,a,s => run tail a s
  | blocks+1,tail,a,s => do
    let pair ← jump a s
    walk blocks tail pair.1 pair.2

theorem walk_sound (blocks tail a s : ℕ) {p : Form} (ok : walk blocks tail a s = some p)
    (n : ℕ) : (shortcutStep^[8*blocks+tail]) (a+s*n) = p.1+p.2*n := by
  induction blocks generalizing a s with
  | zero =>
    simpa using Row314AffineWordReplay.sound tail a s p.1 p.2 ok n
  | succ k ih =>
    cases step : jump a s with
    | none => simp [walk,step] at ok
    | some next =>
      have rest : walk k tail next.1 next.2 = some p := by simpa [walk,step] using ok
      rw [show 8*(k+1)+tail=(8*k+tail)+8 by omega,Function.iterate_add_apply,jump_sound step n]
      exact ih next.1 next.2 rest

def replay (h a s : ℕ) : Option Form := walk (h/8) (h%8) a s

theorem sound (h a s p q : ℕ) (ok : replay h a s = some (p,q)) (n : ℕ) :
    (shortcutStep^[h]) (a+s*n)=p+q*n := by
  have result := walk_sound (h/8) (h%8) a s ok n
  rwa [show 8*(h/8)+h%8=h by omega] at result

#print axioms byte_sound
#print axioms sound
end CollatzConjecture.Row314AffineByteReplay
