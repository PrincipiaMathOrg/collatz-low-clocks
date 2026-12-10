import Mathlib
set_option maxRecDepth 8192

namespace CollatzConjecture.PhysicalHigh16Transport

private abbrev Aff := Nat × Nat
private def line (f : Aff) (t : Nat) := f.1 + f.2 * t
private def compose (s : Aff) (f : Aff) : Aff := (s.1 * f.1 + s.2, s.1 * f.2)
private theorem line_compose (s f : Aff) (t : Nat) :
    line (compose s f) t = s.1 * line f t + s.2 := by
  simp [line,compose,Nat.mul_add,Nat.mul_assoc]; omega

private inductive Op | H | D | O | I | G | X deriving DecidableEq
private def spec : Op → Aff × Aff
  | .H => ((2,0),(1,0))
  | .D => ((1,0),(2,0))
  | .O => ((2,1),(3,2))
  | .I => ((3,2),(2,1))
  | .G => ((288,10),(2592,89))
  | .X => ((2592,89),(288,10))

/-- The even and odd ordinary shortcut identities and the actual height-zero fees. -/
private structure Rules (P : Nat → Prop) : Prop where
  even : ∀ n, P (2*n) ↔ P n
  odd : ∀ n, P (2*n+1) ↔ P (3*n+2)
  gate : ∀ n, P (288*n+10) ↔ P (2592*n+89)

private theorem valid {P} (hp : Rules P) (o : Op) (n : Nat) :
    P ((spec o).1.1*n+(spec o).1.2) ↔ P ((spec o).2.1*n+(spec o).2.2) := by
  cases o with
  | H => simpa [spec] using hp.even n
  | D => simpa [spec] using (hp.even n).symm
  | O => exact hp.odd n
  | I => exact (hp.odd n).symm
  | G => exact hp.gate n
  | X => exact (hp.gate n).symm

private def preimage (s f : Aff) : Aff := ((f.1-s.2)/s.1, f.2/s.1)
private def advance (o : Op) (f : Aff) : Option Aff :=
  let g := preimage (spec o).1 f
  if compose (spec o).1 g = f then some (compose (spec o).2 g) else none

private theorem advance_sound {P} (hp : Rules P) (o : Op) (f g : Aff)
    (h : advance o f = some g) (t : Nat) : P (line f t) ↔ P (line g t) := by
  simp only [advance] at h
  split at h
  next hg =>
    injection h with he
    exact (show P (line f t) ↔ P (line g t) from by
      calc
        P (line f t) ↔ P (line (compose (spec o).1 (preimage (spec o).1 f)) t) := by rw [hg]
        _ ↔ P (line (compose (spec o).2 (preimage (spec o).1 f)) t) := by
            rw [line_compose, line_compose]; apply valid hp
        _ ↔ P (line g t) := by rw [he])
  next => contradiction

private def run : List Op → Aff → Option Aff
 | [], f => some f
 | o::os, f => (advance o f).bind (run os)
private theorem run_sound {P} (hp : Rules P) (os : List Op) (f g : Aff)
    (h : run os f = some g) (t : Nat) : P (line f t) ↔ P (line g t) := by
  induction os generalizing f with
  | nil => simp [run] at h; subst g; rfl
  | cons o os ih =>
    cases h1 : advance o f with
    | none => simp [run,h1] at h
    | some mid =>
      simp only [run,h1,Option.bind_some] at h
      exact (advance_sound hp o f mid h1 t).trans (ih mid h)

private def parse (s : String) : List Op := s.toList.map fun c =>
  match c with
  | 'H' => .H | 'D' => .D | 'O' => .O | 'I' => .I | 'G' => .G | _ => .X

private def word := parse "DHIDDDDDDDDHIDDDDDHIDGODHHODHODHHODHHHHODHHHHHHHHHODHHHHDIDIDIDDDDDDDIDIDIIDDDDIDGOHOOHOHOHHHOOHHHHHHHHHHOHHHDIDIDIDDDIDDDDDDDDDDIIDIXHOHHHOHHHHOOHHHOHDDDIDDDDIDGOHOOHOHHHOOOHHHHHHHHHDIDIDIDIDIDIDIDIDDDIDDIIDIDDDIDGOHOOHHHOHOOHHHHOOOHHHHOHHHDIDIDIDIDIDIDIDIDI"

/-- A whole-ray Low0 path from the physical lower arm to its grade-23 representative. -/
theorem lower16_to_grade23 {P : Nat → Prop}
    (even : ∀ n, P (2*n) ↔ P n) (odd : ∀ n, P (2*n+1) ↔ P (3*n+2))
    (low0 : ∀ n, P (288*n+10) ↔ P (2592*n+89)) (t : Nat) :
    P (1+8192*(95+243*t)) ↔ P (1+8388608*(95+243*t)) := by
  have h := run_sound ⟨even,odd,low0⟩ word (778241,1990656) (796917761,2038431744)
    (by decide +kernel) t
  have a : 1+8192*(95+243*t) = 778241+1990656*t := by omega
  have b : 1+8388608*(95+243*t) = 796917761+2038431744*t := by omega
  simpa only [line,a,b] using h


private theorem quarterWord {P} (h : Rules P) (t : Nat) :
    P (line (1,4194304) t) ↔ P (line (1,67108864) t) :=
  run_sound h (parse "OHOHOHDDDIDGOHOOHHHOOHHOOHOHHOHHHDIDIDIDIDIDIDIDIDIDIDIDIDI") _ _ (by decide +kernel) t

private theorem quarters {P} (h : Rules P) (n w : Nat) :
    P (1 + 2^23*w) ↔ P (1 + 2^(23+4*n)*w) := by
  induction n with
  | zero => simp
  | succ n ih =>
    apply ih.trans
    have e := quarterWord h (2^(1+4*n)*w)
    have a : 23+4*n = 22+(1+4*n) := by omega
    have b : 23+4*(n+1) = 26+(1+4*n) := by omega
    rw [a,b,Nat.pow_add 2 22 (1+4*n),Nat.pow_add 2 26 (1+4*n)]
    simpa only [line,Nat.mul_assoc] using e

/-- Physical parent with coordinate f=17+243k. -/
def parent (f : Nat) := (16*f-2)/27
def Q (P : Nat → Prop) (f : Nat) := P (parent f) ↔ P (9*parent f-1)

private theorem lower16 {P} (h : Rules P) (t : Nat) :
    P (line (3689434,9437184) t) ↔ P (line (778241,1990656) t) :=
  run_sound h (parse "HOHHOHO") _ _ (by decide +kernel) t

private theorem upper16 {P} (h : Rules P) (t : Nat) :
    P (line (33204905,84934656) t) ↔ P (line (6225920,15925248) t) :=
  run_sound h (parse "OHOODHODHODHODHODHODHODHODDDDDHIDDDDDDHIDDDDDDDHIDHIDDDHIDHIDDHIDHIDDHIXHODHHHHHHHODHODHHHHODHODHHODHODDDDDHIDDDDHIDGODHHODHODHHHHHHHODHHODHHHHHODHHHIDDHIDHIDDHIDHIDDHIDHIDDHIDHIDDHIXHODHHHHHHH") _ _ (by decide +kernel) t

private theorem physical16 {P} (h : Rules P) (t : Nat) :
    Q P (65536*(95+243*t)) ↔
      (P (1+8192*(95+243*t)) ↔ P (95+243*t)) := by
  have hl := lower16 h t
  have hu := upper16 h t
  have peel (n v : Nat) : P (2^n*v) ↔ P v := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.pow_succ, Nat.mul_comm (2^n) 2, Nat.mul_assoc]
      exact (h.even _).trans ih
  have e := peel 16 (95+243*t)
  change P (65536*(95+243*t)) ↔ P (95+243*t) at e
  simp only [line] at hl hu
  unfold Q parent
  have l : (16*(65536*(95+243*t))-2)/27 = 3689434+9437184*t := by omega
  have r : 9*(3689434+9437184*t)-1 = 33204905+84934656*t := by omega
  have z : 1+8192*(95+243*t) = 778241+1990656*t := by omega
  have y : 65536*(95+243*t) = 6225920+15925248*t := by omega
  rw [l,r,z]
  rw [y] at e
  exact iff_congr hl (hu.trans e)

private theorem lower178 {P} (h : Rules P) (t : Nat) :
    P (line (21568455760334732080598958159893240362041513571472919514,55169839471171998900900492977411130610274608398609678336) t) ↔ P (line (4549596136945607548251342736852480388868131768982568961,11637388013450343518158697737422660363104800209081729024) t) :=
  run_sound h (parse "HOHHOHO") _ _ (by decide +kernel) t

private theorem upper178 {P} (h : Rules P) (t : Nat) :
    P (line (194116101843012588725390623439039163258373622143256275625,496528555240547990108104436796700175492471475587487105024) t) ↔ P (line (36396769095564860386010741894819843110945054151860551680,93099104107602748145269581899381282904838401672653832192) t) :=
  run_sound h (parse "OHOODHODHODHODHODHODHODHODDDDDHIDDDDDDHIDDDDDDDHIDHIDDDHIDHIDDHIDHIDDHIXHODHHHHHHHODHODHHHHODHODHHODHODDDDDHIDDDDHIDGODHHODHODHHHHHHHODHHODHHHHHODHHHIDDHIDHIDDHIDHIDDHIDHIDDHIDHIDDHIXHODHHHHHHH") _ _ (by decide +kernel) t

private theorem physical178 {P} (h : Rules P) (t : Nat) :
    Q P (383123885216472214589586756787577295904684780545900544*(95+243*t)) ↔
      (P (1+47890485652059026823698344598447161988085597568237568*(95+243*t)) ↔ P (95+243*t)) := by
  have hl := lower178 h t
  have hu := upper178 h t
  have peel (n v : Nat) : P (2^n*v) ↔ P v := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.pow_succ, Nat.mul_comm (2^n) 2, Nat.mul_assoc]
      exact (h.even _).trans ih
  have e := peel 178 (95+243*t)
  change P (383123885216472214589586756787577295904684780545900544*(95+243*t)) ↔ P (95+243*t) at e
  simp only [line] at hl hu
  unfold Q parent
  have l : (16*(383123885216472214589586756787577295904684780545900544*(95+243*t))-2)/27 = 21568455760334732080598958159893240362041513571472919514+55169839471171998900900492977411130610274608398609678336*t := by omega
  have r : 9*(21568455760334732080598958159893240362041513571472919514+55169839471171998900900492977411130610274608398609678336*t)-1 = 194116101843012588725390623439039163258373622143256275625+496528555240547990108104436796700175492471475587487105024*t := by omega
  have z : 1+47890485652059026823698344598447161988085597568237568*(95+243*t) = 4549596136945607548251342736852480388868131768982568961+11637388013450343518158697737422660363104800209081729024*t := by omega
  have y : 383123885216472214589586756787577295904684780545900544*(95+243*t) = 36396769095564860386010741894819843110945054151860551680+93099104107602748145269581899381282904838401672653832192*t := by omega
  rw [l,r,z]
  rw [y] at e
  exact iff_congr hl (hu.trans e)

/-- An exact change of physical input. All paid comparisons have height zero. -/
theorem transport {P : Nat → Prop}
    (even : ∀ n, P (2*n) ↔ P n) (odd : ∀ n, P (2*n+1) ↔ P (3*n+2))
    (low0 : ∀ n, P (288*n+10) ↔ P (2592*n+89)) (t : Nat) :
    Q P (2^16*(95+243*t)) ↔ Q P (2^178*(95+243*t)) := by
  let h : Rules P := ⟨even,odd,low0⟩
  apply (physical16 h t).trans
  apply Iff.trans _ (physical178 h t).symm
  apply iff_congr _ Iff.rfl
  exact (lower16_to_grade23 even odd low0 t).trans (quarters h 38 (95+243*t))

/-- Reduce the published height-25 premise to obtain the height-16 conclusion. -/
theorem high16_of_high25 {P : Nat → Prop}
    (even : ∀ n, P (2*n) ↔ P n) (odd : ∀ n, P (2*n+1) ↔ P (3*n+2))
    (low0 : ∀ n, P (288*n+10) ↔ P (2592*n+89))
    (high25 : ∀ k : Nat, 2^25 ∣ 17+243*k → Q P (17+243*k))
    (k : Nat) (hk : 2^16 ∣ 17+243*k) : Q P (17+243*k) := by
  obtain ⟨w,hw⟩ := hk
  change 17+243*k = 65536*w at hw
  have hmod : w % 243 = 95 := by
    have id : 220*(17+243*k) = 220*(65536*w) := congrArg (220*·) hw
    omega
  let t := w / 243
  have wt : w = 95+243*t := by dsimp [t]; omega
  rw [hw,wt]
  apply (transport even odd low0 t).mpr
  let j := 149780942780102306115270542777036391403066066468561941+383123885216472214589586756787577295904684780545900544*t
  have hj : 2^178*(95+243*t) = 17+243*j := by dsimp [j]; change 383123885216472214589586756787577295904684780545900544*(95+243*t) = _; omega
  rw [hj]
  apply high25
  rw [←hj]
  exact ⟨2^153*(95+243*t), (congrArg (fun z : Nat => z * (95+243*t)) (show (2:Nat)^178 = 2^25 * 2^153 by decide +kernel)).trans (Nat.mul_assoc _ _ _)⟩

#print axioms lower16_to_grade23
#print axioms transport
#print axioms high16_of_high25
end CollatzConjecture.PhysicalHigh16Transport
