import Collatz.Community.Ledger.Row314TwoFamilyIndependentFootprints
import Collatz.Community.Ledger.Row314ConditionalInteriorCore
import Collatz.Community.Ledger.Row314RebookCompSix
import Collatz.Community.Ledger.Row314WideSixData
import Collatz.Community.Ledger.Row314RepriceLower
import Collatz.Community.Ledger.Row314FootData
import Collatz.Community.Ledger.Row314RebookedFootprints
import Collatz.Community.Ledger.Row314CarrySixCatalog
import Collatz.Community.Ledger.Row314TwoFamilyLower
import Collatz.Community.Ledger.Row314TwoFamilyIndependentOneBooks

namespace CollatzConjecture.Row314Bridge65ShieldTables
open ThreeHeightSixGateCertificates (Form value Gate)

set_option maxRecDepth 100000
set_option maxHeartbeats 100000000
set_option exponentiation.threshold 4096

/- Finite tables for the H65 helper exclusion (Row314Bridge65Shield):
catalog books whose gates meet a helper form pull back into 32 residue
classes modulo 42467328, disjoint from every CheapSix wing. -/

/-- The exact H65 helper forms (Row314Bridge65PositiveTable helpers). -/
def forms : List Form := [
  ⟨160880987026,173946175488⟩, ⟨7722287378578,8349416423424⟩,
  ⟨4343786623378,4696546738176⟩, ⟨34750292987026,37572373905408⟩,
  ⟨241321479058,260919263232⟩, ⟨1199615579601535378,1297036692682702848⟩,
  ⟨3935338908882836819986,4254928870345606692864⟩,
  ⟨398003658537879028441810,430325645751496420098048⟩,
  ⟨7547328635977557872675218,8160249282398746929266688⟩,
  ⟨8490744715474752606762130,9180280442698590295425024⟩,
  ⟨27328742422797470482,29548117155177824256⟩,
  ⟨2399231159203070098,2594073385365405696⟩,
  ⟨10796540216413389202,11673330234144325632⟩,
  ⟨86372321731307113618,93386641873154605056⟩,
  ⟨18219161615197594258,19698744770118549504⟩,
  ⟨777350895581764130194,840479776858391445504⟩,
  ⟨1171499589454546,1266637395197952⟩,
  ⟨9371996715636370,10133099161583616⟩,
  ⟨41185532441746,44530220924928⟩,
  ⟨50903749522,55037657088⟩]

theorem value_mod (f : Form) {d : ℕ} (hd : d ∣ f.slope) (t : ℕ) :
    (value f t) % d = f.constant % d := by
  obtain ⟨u, hu⟩ := hd
  unfold value
  rw [hu, Nat.mul_assoc, Nat.add_mul_mod_self_left]

/-- The helper progression and the affine progression `A + B * _` are disjoint
modulo `gcd B f.slope`. -/
def Pe (A B : ℕ) (f : Form) : Prop :=
  f.constant % Nat.gcd B f.slope ≠ A % Nat.gcd B f.slope

instance (A B : ℕ) (f : Form) : Decidable (Pe A B f) := by
  unfold Pe; infer_instance

theorem ne_of_Pe {A B : ℕ} {f : Form} (h : Pe A B f) (t0 t : ℕ) :
    A + B * t0 ≠ value f t := by
  intro eq
  apply h
  have e := congrArg (fun n => n % Nat.gcd B f.slope) eq
  have h1 : (A + B * t0) % Nat.gcd B f.slope = A % Nat.gcd B f.slope :=
    value_mod ⟨A, B⟩ (Nat.gcd_dvd_left _ _) t0
  rw [h1, value_mod f (Nat.gcd_dvd_right _ _) t] at e
  exact e.symm

/-- The 32 residue classes modulo 42467328 hit by the bad pulls. -/
def badClasses : List ℕ := [1503154, 1641394, 2973106, 7230898, 8857522, 8866738, 9157042,
  10226098, 13046194, 16046002, 16806322, 16870834, 22335922, 25473970, 26308018, 26390962,
  27008434, 28031410, 28072882, 28395442, 31141810, 32455090, 32667058, 33316786, 34851250,
  35846578, 37468594, 38680498, 40214962, 40551346, 40592818, 42187186]

/-- The 30 catalog source forms whose gate lists meet a helper form. -/
def badSources : List Form := [
  ⟨1152946,1119744⟩, ⟨1420210,1119744⟩, ⟨1526194,1119744⟩, ⟨1530802,1119744⟩, ⟨1669042,1119744⟩,
  ⟨1696690,1119744⟩, ⟨1890226,1119744⟩, ⟨2056114,1119744⟩, ⟨2166706,1119744⟩, ⟨3397042,3359232⟩,
  ⟨4143538,3359232⟩, ⟨4429234,3359232⟩, ⟨5240242,3359232⟩, ⟨6383026,3359232⟩, ⟨6562738,3359232⟩,
  ⟨6668722,3359232⟩, ⟨6710194,3359232⟩, ⟨13078450,10077696⟩, ⟨13184434,10077696⟩,
  ⟨14576050,10077696⟩, ⟨15340978,10077696⟩, ⟨15949234,10077696⟩, ⟨17350066,10077696⟩,
  ⟨34187698,30233088⟩, ⟨42892210,30233088⟩, ⟨59010994,30233088⟩, ⟨150115762,90699264⟩,
  ⟨310953394,272097792⟩, ⟨425167282,272097792⟩, ⟨462118834,272097792⟩]

def badHelpers (A B : ℕ) : List Form :=
  forms.filter (fun f => !decide (Pe A B f))

theorem pe_or_mem {A B : ℕ} {f : Form} (hf : f ∈ forms) :
    Pe A B f ∨ f ∈ badHelpers A B := by
  by_cases h : Pe A B f
  · exact Or.inl h
  · refine Or.inr ?_
    simp only [badHelpers, List.mem_filter]
    exact ⟨hf, by simp [h]⟩

theorem class_ne {g : Gate} {C σ : ℕ}
    (hclass : (value g.form σ) % 42467328 = C)
    (hwing : g.form.constant % Nat.gcd g.form.slope 42467328 ≠
      C % Nat.gcd g.form.slope 42467328) : False := by
  apply hwing
  rw [← value_mod g.form (Nat.gcd_dvd_left _ _) σ, ← hclass,
    Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_right _ _)]

theorem not_mod_of_gcd {A B C t : ℕ}
    (h : (A + B * t) % 42467328 = C)
    (hdec : A % Nat.gcd B 42467328 ≠ C % Nat.gcd B 42467328) : False := by
  apply hdec
  have e := congrArg (fun n => n % Nat.gcd B 42467328) h
  rw [Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_right _ _)] at e
  have h1 : (A + B * t) % Nat.gcd B 42467328 = A % Nat.gcd B 42467328 :=
    value_mod ⟨A, B⟩ (Nat.gcd_dvd_left _ _) t
  rw [h1] at e
  exact e

end CollatzConjecture.Row314Bridge65ShieldTables
