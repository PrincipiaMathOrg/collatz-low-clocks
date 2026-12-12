import Collatz.Community.Ledger.Row314MiddleFootprints
import Collatz.Community.Ledger.Original54Crossed
import Collatz.Community.Ledger.RebookedCrossedCuts

/-! No earlier companion-six purchase points at crossed callers 26 or 29.
Separate the nine possible edge sources from the cheap catalogue by three
coarser congruences, then put the sources in the five-free selection. -/
namespace CollatzConjecture.Edge2629
open ThreeHeightSixGateCertificates
open Original54Crossed (B)
open Row314TwoFamilyIndependentFootprints (CheapSix)
open Row314SixWithoutFive (Selected)
open Row314MiddleFootprints (SixDonor)
open RebookedCrossedCuts (separated excludes)

set_option maxHeartbeats 0
set_option maxRecDepth 100000

private abbrev b26 := 3787610604850
private abbrev h26 := 4947802324992
private abbrev b29 := 4672295750962
private abbrev h29 := 19791209299968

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
  apart 3332530 14155776 g ∧ apart 182795698 339738624 g ∧ apart 290913202 339738624 g)

private def Source (b : ℕ) :=
  (∃ q, b=3332530+14155776*q) ∨
  (∃ q, b=182795698+339738624*q) ∨ ∃ q, b=290913202+339738624*q

private def gateOK (f g : Form) := decide (
  (apart b26 h26 g ∨
    (f.constant=19561906 ∧ f.slope=10077696 ∧ g.constant=2310221974834 ∧ g.slope=1190155742208) ∨
    (f.constant=572259250 ∧ f.slope=272097792 ∧ g.constant=67582672906546 ∧ g.slope=32134205039616) ∨
    (f.constant=662958514 ∧ f.slope=272097792 ∧ g.constant=78294074586418 ∧ g.slope=32134205039616) ∨
    (f.constant=783890866 ∧ f.slope=272097792 ∧ g.constant=92575943492914 ∧ g.slope=32134205039616)) ∧
  (apart b29 h29 g ∨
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

private def Target (b : ℕ) := (∃ q, b=b26+h26*q) ∨ ∃ q, b=b29+h29*q

private theorem sourceOfEdge {b c : ℕ} (edge : Row314CarrySix.Edge b c) (tar : Target c) :
    Source b ∧ Selected ((b-946)/4608) := by
  obtain ⟨f,gs,reg,g,mem,t,rfl,rfl⟩ := edge
  obtain ⟨a,b⟩ := of_decide_eq_true (Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp (bookTest reg) g mem)).2
  rcases tar with ⟨q,h⟩ | ⟨q,h⟩
  · rcases a with sep | ⟨fc,fs,gc,gs'⟩ | ⟨fc,fs,gc,gs'⟩ | ⟨fc,fs,gc,gs'⟩ | ⟨fc,fs,gc,gs'⟩
    · exact False.elim (miss sep q t h.symm)
    · -- b2187_2058, gate 5
      simp only [value,gc,gs',b26,h26] at h
      obtain ⟨k,rfl⟩ := solve h 276744314 536870912 (by decide) (by decide +kernel)
        (by decide) (by decide +kernel)
      simp only [value,fc,fs]
      constructor
      · exact Or.inl ⟨197018170+382205952*k,by omega⟩
      · rw [show (19561906+10077696*(276744314+536870912*k)-946)/4608 =
          2058+2187*(276744315+536870912*k) by omega]
        exact .of18 (.ray2187_2058 _)
    · -- b59049_6090, gate 14
      simp only [value,gc,gs',b26,h26] at h
      obtain ⟨k,rfl⟩ := solve h 93877599 536870912 (by decide) (by decide +kernel)
        (by decide) (by decide +kernel)
      simp only [value,fc,fs]
      constructor
      · exact Or.inl ⟨1804485178+10319560704*k,by omega⟩
      · rw [show (572259250+272097792*(93877599+536870912*k)-946)/4608 =
          6090+59049*(93877601+536870912*k) by omega]
        exact .of31 (.ray59049_6090 _)
    · -- b59049_25773, gate 14
      simp only [value,gc,gs',b26,h26] at h
      obtain ⟨k,rfl⟩ := solve h 451791540 536870912 (by decide) (by decide +kernel)
        (by decide) (by decide +kernel)
      simp only [value,fc,fs]
      constructor
      · exact Or.inl ⟨8684192314+10319560704*k,by omega⟩
      · rw [show (662958514+272097792*(451791540+536870912*k)-946)/4608 =
          25773+59049*(451791542+536870912*k) by omega]
        exact .of33 (.ray59049_25773 _)
    · -- b59049_52017, gate 14
      simp only [value,gc,gs',b26,h26] at h
      obtain ⟨k,rfl⟩ := solve h 392139216 536870912 (by decide) (by decide +kernel)
        (by decide) (by decide +kernel)
      simp only [value,fc,fs]
      constructor
      · exact Or.inl ⟨7537574458+10319560704*k,by omega⟩
      · rw [show (783890866+272097792*(392139216+536870912*k)-946)/4608 =
          52017+59049*(392139218+536870912*k) by omega]
        exact .of34 (.ray59049_52017 _)
  · rcases b with sep | ⟨fc,fs,gc,gs'⟩ | ⟨fc,fs,gc,gs'⟩ | ⟨fc,fs,gc,gs'⟩ | ⟨fc,fs,gc,gs'⟩ | ⟨fc,fs,gc,gs'⟩
    · exact False.elim (miss sep q t h.symm)
    · -- b2187_2058, gate 5
      simp only [value,gc,gs',b29,h29] at h
      obtain ⟨k,rfl⟩ := solve h 2059553568 2147483648 (by decide) (by decide +kernel)
        (by decide) (by decide +kernel)
      simp only [value,fc,fs]
      constructor
      · exact Or.inr (Or.inl ⟨61092714+63700992*k,by omega⟩)
      · rw [show (19561906+10077696*(2059553568+2147483648*k)-946)/4608 =
          2058+2187*(2059553569+2147483648*k) by omega]
        exact .of18 (.ray2187_2058 _)
    · -- b729_384, gate 5
      simp only [value,gc,gs',b29,h29] at h
      obtain ⟨k,rfl⟩ := solve h 324883579 536870912 (by decide) (by decide +kernel)
        (by decide) (by decide +kernel)
      simp only [value,fc,fs]
      constructor
      · exact Or.inr (Or.inr ⟨3212349+5308416*k,by omega⟩)
      · rw [show (5129650+3359232*(324883579+536870912*k)-946)/4608 =
          384+729*(324883580+536870912*k) by omega]
        exact .of8 (.ray729_384 _)
    · -- b59049_6090, gate 14
      simp only [value,gc,gs',b29,h29] at h
      obtain ⟨k,rfl⟩ := solve h 1551795121 2147483648 (by decide) (by decide +kernel)
        (by decide) (by decide +kernel)
      simp only [value,fc,fs]
      constructor
      · exact Or.inr (Or.inl ⟨1242837866+1719926784*k,by omega⟩)
      · rw [show (572259250+272097792*(1551795121+2147483648*k)-946)/4608 =
          6090+59049*(1551795123+2147483648*k) by omega]
        exact .of31 (.ray59049_6090 _)
    · -- b59049_25773, gate 14
      simp only [value,gc,gs',b29,h29] at h
      obtain ⟨k,rfl⟩ := solve h 835967238 2147483648 (by decide) (by decide +kernel)
        (by decide) (by decide +kernel)
      simp only [value,fc,fs]
      constructor
      · exact Or.inr (Or.inl ⟨669528938+1719926784*k,by omega⟩)
      · rw [show (662958514+272097792*(835967238+2147483648*k)-946)/4608 =
          25773+59049*(835967240+2147483648*k) by omega]
        exact .of33 (.ray59049_25773 _)
    · -- b59049_52017, gate 14
      simp only [value,gc,gs',b29,h29] at h
      obtain ⟨k,rfl⟩ := solve h 1313185826 2147483648 (by decide) (by decide +kernel)
        (by decide) (by decide +kernel)
      simp only [value,fc,fs]
      constructor
      · exact Or.inr (Or.inl ⟨1051734890+1719926784*k,by omega⟩)
      · rw [show (783890866+272097792*(1313185826+2147483648*k)-946)/4608 =
          52017+59049*(1313185828+2147483648*k) by omega]
        exact .of34 (.ray59049_52017 _)
private theorem noSix {c : ℕ} (target : Target c) : ¬SixDonor c := by
  rintro ⟨b,early,edge⟩
  obtain ⟨source,sel⟩ := sourceOfEdge edge target
  exact early.elim (fun cheap => noCheap cheap source) (fun reject => reject sel)

theorem noSix26 (q : ℕ) : ¬SixDonor (B 26 q) :=
  noSix (Or.inl ⟨q,rfl⟩)

theorem noSix29 (q : ℕ) : ¬SixDonor (B 29 q) :=
  noSix (Or.inr ⟨q,rfl⟩)

end CollatzConjecture.Edge2629
