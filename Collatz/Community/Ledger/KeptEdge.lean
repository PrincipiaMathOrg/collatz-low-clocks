import Collatz.Community.Ledger.Row314MiddleFootprints
import Collatz.Community.Ledger.Original54Crossed
import Collatz.Community.Ledger.RebookedCrossedCuts

/-! No earlier companion-six purchase points at crossed callers 25 or 33.
Separate the six possible edge sources from the cheap catalogue by three
coarser congruences, then put the sources in the five-free selection. -/
namespace CollatzConjecture.KeptEdge
open ThreeHeightSixGateCertificates
open Original54Crossed (B)
open Row314TwoFamilyIndependentFootprints (CheapSix)
open Row314SixWithoutFive (Selected)
open Row314MiddleFootprints (SixDonor)
open RebookedCrossedCuts (separated excludes)

set_option maxHeartbeats 0
set_option maxRecDepth 100000

private abbrev b25 := 143436361358386
private abbrev h25 := 1266637395197952
private abbrev b33 := 152817770515762
private abbrev h33 := 316659348799488

private def apart (a h : ℕ) (g : Form) := separated a h g.constant g.slope
private instance (a h : ℕ) (g : Form) : Decidable (apart a h g) := inferInstanceAs (Decidable (separated a h g.constant g.slope))

private theorem miss {a h : ℕ} {g : Form} (ok : apart a h g) (q t : ℕ) :
    a+h*q ≠ value g t := by
  intro eq
  apply excludes ok q
  rw [eq]
  simp [value]

private theorem rawMiss {a h q c s t : ℕ} (eq : c+s*t = a+h*q)
    (ok : separated a h c s) : False :=
  miss (g := ⟨c,s⟩) ok q t eq.symm

private def SourcesClear (g : Form) := decide (
  apart 2279620018 2717908992 g ∧ apart 16202674 42467328 g ∧ apart 227184562 339738624 g)

private def Source (b : ℕ) :=
  (∃ q, b=2279620018+2717908992*q) ∨
  (∃ q, b=16202674+42467328*q) ∨ ∃ q, b=227184562+339738624*q

private def gateOK (f g : Form) := decide (
  (apart b25 h25 g ∨
    (f.constant=141918130 ∧ f.slope=90699264 ∧ g.constant=45981473842 ∧ g.slope=29386561536)) ∧
  (apart b33 h33 g ∨
    (f.constant=19561906 ∧ f.slope=10077696 ∧ g.constant=2310221974834 ∧ g.slope=1190155742208) ∨
    (f.constant=5129650 ∧ f.slope=3359232 ∧ g.constant=9972038962 ∧ g.slope=6530347008) ∨
    (f.constant=572259250 ∧ f.slope=272097792 ∧ g.constant=67582672906546 ∧ g.slope=32134205039616) ∨
    (f.constant=662958514 ∧ f.slope=272097792 ∧ g.constant=78294074586418 ∧ g.slope=32134205039616) ∨
    (f.constant=783890866 ∧ f.slope=272097792 ∧ g.constant=92575943492914 ∧ g.slope=32134205039616)))

private theorem bookTest {f gs} (reg : Row314CarrySix.Book f gs) :
    gs.all (fun g => SourcesClear g.form && gateOK f g.form) = true := by
  cases reg <;> decide +kernel

private theorem ticketsTest {rs} (reg : Row314TwoFamilyIndependentOne.Used rs) :
    rs.all (fun r => SourcesClear r.gate.form) = true := by
  cases reg <;> decide +kernel

private theorem noSource {g : Form} (ok : SourcesClear g = true) (t : ℕ) :
    ¬Source (value g t) := by
  obtain ⟨a,b,c⟩ := of_decide_eq_true ok
  rintro (⟨q,h⟩ | ⟨q,h⟩ | ⟨q,h⟩)
  · exact miss a q t h.symm
  · exact miss b q t h.symm
  · exact miss c q t h.symm

private theorem noCheap {b : ℕ} (cheap : CheapSix b) : ¬Source b := by
  rcases cheap with ⟨_,rs,reg,r,mem,t,rfl⟩ | ⟨_,a,f,gs,reg,g,mem,t,_,rfl⟩ | image
  · exact noSource (List.all_eq_true.mp (ticketsTest reg) r mem) t
  · exact noSource (Bool.and_eq_true_iff.mp (List.all_eq_true.mp (bookTest reg) g mem)).1 t
  · intro src
    rcases src with ⟨q,h⟩ | ⟨q,h⟩ | ⟨q,h⟩ <;> cases image <;> exact rawMiss h (by decide +kernel)

/-- Solve the forced gate parameter by cancelling the common slope factor. -/
private theorem solve {a h c m t q : ℕ} (hit : c+m*t=a+h*q)
    (u s : ℕ) (pos : 0 < h) (step : h / h.gcd m = s)
    (small : u < s) (base : (c+m*u)%h=a%h) : ∃ k, t=u+s*k := by
  have e : c+m*t ≡ c+m*u [MOD h] := by
    rw [hit]
    show (a+h*q)%h=(c+m*u)%h
    rw [base, Nat.add_mul_mod_self_left]
  have r := (Nat.ModEq.add_left_cancel' c e).cancel_left_div_gcd pos
  rw [step] at r
  have ht : t%s = u := Eq.trans (show t%s=u%s from r) (Nat.mod_eq_of_lt small)
  exact ⟨t/s,by rw [← ht, Nat.mod_add_div]⟩

private def Target (b : ℕ) := (∃ q, b=b25+h25*q) ∨ ∃ q, b=b33+h33*q

private theorem sourceOfEdge {b c : ℕ} (edge : Row314CarrySix.Edge b c) (tar : Target c) :
    Source b ∧ Selected ((b-946)/4608) := by
  obtain ⟨f,gs,reg,g,mem,t,rfl,rfl⟩ := edge
  obtain ⟨a,b⟩ := of_decide_eq_true (Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp (bookTest reg) g mem)).2
  rcases tar with ⟨q,h⟩ | ⟨q,h⟩
  · rcases a with sep | ⟨fc,fs,gc,gs'⟩
    · exact False.elim (miss sep q t h.symm)
    · -- b19683_11115, gate 3
      simp only [value,gc,gs',b25,h25] at h
      obtain ⟨k,rfl⟩ := solve h 58027233560 68719476736 (by decide) (by decide +kernel)
        (by decide) (by decide +kernel)
      simp only [value,fc,fs]
      constructor
      · exact Or.inr (Or.inr ⟨15491401342+18345885696*k,by omega⟩)
      · rw [show (141918130+90699264*(58027233560+68719476736*k)-946)/4608 =
          11115+19683*(58027233561+68719476736*k) by omega]
        exact .of29 (.ray19683_11115 _)
  · rcases b with sep | ⟨fc,fs,gc,gs'⟩ | ⟨fc,fs,gc,gs'⟩ | ⟨fc,fs,gc,gs'⟩ | ⟨fc,fs,gc,gs'⟩ | ⟨fc,fs,gc,gs'⟩
    · exact False.elim (miss sep q t h.symm)
    · -- b2187_2058, gate 5
      simp only [value,gc,gs',b33,h33] at h
      obtain ⟨k,rfl⟩ := solve h 14043910048 34359738368 (by decide) (by decide +kernel)
        (by decide) (by decide +kernel)
      simp only [value,fc,fs]
      constructor
      · exact Or.inl ⟨52073213+127401984*k,by omega⟩
      · rw [show (19561906+10077696*(14043910048+34359738368*k)-946)/4608 =
          2058+2187*(14043910049+34359738368*k) by omega]
        exact .of18 (.ray2187_2058 _)
    · -- b729_384, gate 5
      simp only [value,gc,gs',b33,h33] at h
      obtain ⟨k,rfl⟩ := solve h 3704207515 8589934592 (by decide) (by decide +kernel)
        (by decide) (by decide +kernel)
      simp only [value,fc,fs]
      constructor
      · exact Or.inr (Or.inl ⟨293008602+679477248*k,by omega⟩)
      · rw [show (5129650+3359232*(3704207515+8589934592*k)-946)/4608 =
          384+729*(3704207516+8589934592*k) by omega]
        exact .of8 (.ray729_384 _)
    · -- b59049_6090, gate 14
      simp only [value,gc,gs',b33,h33] at h
      obtain ⟨k,rfl⟩ := solve h 23311423793 34359738368 (by decide) (by decide +kernel)
        (by decide) (by decide +kernel)
      simp only [value,fc,fs]
      constructor
      · exact Or.inl ⟨2333774589+3439853568*k,by omega⟩
      · rw [show (572259250+272097792*(23311423793+34359738368*k)-946)/4608 =
          6090+59049*(23311423795+34359738368*k) by omega]
        exact .of31 (.ray59049_6090 _)
    · -- b59049_25773, gate 14
      simp only [value,gc,gs',b33,h33] at h
      obtain ⟨k,rfl⟩ := solve h 11858177670 34359738368 (by decide) (by decide +kernel)
        (by decide) (by decide +kernel)
      simp only [value,fc,fs]
      constructor
      · exact Or.inl ⟨1187156733+3439853568*k,by omega⟩
      · rw [show (662958514+272097792*(11858177670+34359738368*k)-946)/4608 =
          25773+59049*(11858177672+34359738368*k) by omega]
        exact .of33 (.ray59049_25773 _)
    · -- b59049_52017, gate 14
      simp only [value,gc,gs',b33,h33] at h
      obtain ⟨k,rfl⟩ := solve h 8040428962 34359738368 (by decide) (by decide +kernel)
        (by decide) (by decide +kernel)
      simp only [value,fc,fs]
      constructor
      · exact Or.inl ⟨804950781+3439853568*k,by omega⟩
      · rw [show (783890866+272097792*(8040428962+34359738368*k)-946)/4608 =
          52017+59049*(8040428964+34359738368*k) by omega]
        exact .of34 (.ray59049_52017 _)
private theorem noSix {c : ℕ} (target : Target c) : ¬SixDonor c := by
  rintro ⟨b,early,edge⟩
  obtain ⟨source,sel⟩ := sourceOfEdge edge target
  exact early.elim (fun cheap => noCheap cheap source) (fun reject => reject sel)

theorem noSix25 (q : ℕ) : ¬SixDonor (B 25 q) :=
  noSix (Or.inl ⟨q,rfl⟩)

theorem noSix33 (q : ℕ) : ¬SixDonor (B 33 q) :=
  noSix (Or.inr ⟨q,rfl⟩)

end CollatzConjecture.KeptEdge
