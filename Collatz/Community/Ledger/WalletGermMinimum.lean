import Collatz.Community.Ledger.WalletTwelveGrades
import Collatz.Community.Ledger.WalletMandatoryInterface
import Collatz.Community.Ledger.WalletGermComponents
namespace CollatzConjecture.WalletGermMinimum
open AffineMergeChecker
open NativeUpperPathAPI (Form)
open WalletAffineGermColor (shade)
open WalletMandatoryInterface (All asAff)
open WalletMandatoryCore (z allowed)
open RayPackedForms (forms buyer)
open WalletLocalGermTickets.ray40 (b d1 d2)
open WalletGermParity (PositiveRoute)
open private classified positive from Collatz.Community.Ledger.WalletMandatoryInterface
open WalletTwelveGrades (At low high colored)
local notation "Tag" => (fun k:ℤ=>k%2=0)

private theorem buyer_split : ¬(shade Tag 0 b z ↔ shade Tag 0 b.nine z) :=by
  rw [colored low,colored high];decide +kernel

private theorem unmarked {f : Form} (all : All) (ok : f∈forms) (neg : allowed f=false) :
    shade Tag 0 (asAff f) z ↔ shade Tag 0 (asAff f).nine z :=by
  apply WalletGermParity.parity
  · rw [Aff.eval_nine (asAff f) (positive ok)]
    exact classified all ok neg
  · change WalletAffineRibbon.grade f.s%2=WalletAffineRibbon.grade (9*f.s)%2
    by_cases zero : f.s=0
    · simp [zero]
    · rw [WalletAffineRibbon.grade_nine (Nat.pos_of_ne_zero zero)];omega

theorem barrier {f : Form} (all : All) (ok : f∈forms) :
    ∃ E : ℤ→Prop,(shade E 0 (asAff f) z ↔ shade E 0 (asAff f).nine z) ∧
      ¬(shade E 0 b z ↔ shade E 0 b.nine z) :=by
  cases eq:allowed f with
  | false=>exact ⟨Tag,unmarked all ok eq,buyer_split⟩
  | true=>
    apply WalletTwelveGrades.marked
    simpa [WalletTwelveGrades.Mark,asAff,allowed] using eq

theorem bound {fs : List Form} (all : All) (subset : ∀ f∈fs,f∈forms)
    (observe : ∀ E : ℤ→Prop,(∀ f∈fs,shade E 0 (asAff f) z ↔ shade E 0 (asAff f).nine z) →
        (shade E 0 b z ↔ shade E 0 b.nine z)) : 2≤fs.length :=by
  rcases fs with _|⟨f,tail⟩
  · exact (buyer_split (observe Tag (by simp))).elim
  rcases tail with _|⟨g,more⟩
  · obtain ⟨E,paid,no⟩:=barrier all (subset f (by simp))
    exact (no (observe E (by simpa using paid))).elim
  · simp

theorem local_minimum {fs : List Form} (all : All) (subset : ∀ f∈fs,f∈forms)
    (path : PositiveRoute (fs.map asAff) z b b.nine) : 2≤fs.length :=by
  apply bound all subset
  intro E paid;apply WalletGermParity.color E path
  intro g hg;obtain ⟨f,mem,rfl⟩:=List.mem_map.mp hg;exact paid f mem

theorem tree_minimum {fs : List Form} (all : All) (subset : ∀ f∈fs,f∈forms)
    (pos : ∀ f∈fs,0<f.s) (cert : Cert) (ok : checkRoot (fs.map asAff) b cert=true) : 2≤fs.length :=by
  apply bound all subset
  intro E paid;apply WalletAffineGermCheck.root (by decide +kernel) cert ok E z
  intro g hg;obtain ⟨f,mem,rfl⟩:=List.mem_map.mp hg
  exact ⟨pos _ mem,positive (subset _ mem),(paid _ mem).symm⟩

theorem component_minimum {fs : List Form} (all : All) (subset : ∀ f∈fs,f∈forms)
    (pos : ∀ f∈fs,0<f.s) (n : ℕ)
    (ok : RayComponentCore.verify n (RayComponentCore.link buyer) (fs.map RayComponentCore.link)=true) : 2≤fs.length :=by
  apply bound all subset
  intro E paid
  exact WalletGermComponents.necessity E z (by decide +kernel) ok (fun f mem=>⟨pos _ mem,paid _ mem⟩)

private theorem tiny {fs : List Form} (short : fs.length<2) (hit : ∃ g∈fs,allowed g=true) :
    ∀ f∈fs,0<f.s :=by
  obtain ⟨g,mem,win⟩:=hit
  have yes : (g.a,g.s)∈WalletMandatoryCore.chosen :=by simpa [allowed] using win
  have all : WalletMandatoryCore.chosen.all (fun e=>decide (0<e.2))=true :=by decide +kernel
  have pos : 0<g.s :=of_decide_eq_true (List.all_eq_true.mp all _ yes)
  rcases fs with _|⟨a,tail⟩
  · simp at mem
  rcases tail with _|⟨b,more⟩
  · simp only [List.mem_singleton] at mem ⊢
    intro f eq;exact eq ▸ mem ▸ pos
  · simp at short

theorem tree_all {fs : List Form} (all : All) (subset : ∀ f∈fs,f∈forms)
    (cert : Cert) (ok : checkRoot (fs.map asAff) b cert=true) : 2≤fs.length :=by
  by_contra! short
  have hit:=WalletMandatoryInterface.tree all subset cert ok
  exact (Nat.not_le_of_lt short) (tree_minimum all subset (tiny short hit) cert ok)

theorem component_all {fs : List Form} (all : All) (subset : ∀ f∈fs,f∈forms) (n : ℕ)
    (ok : RayComponentCore.verify n (RayComponentCore.link buyer) (fs.map RayComponentCore.link)=true) : 2≤fs.length :=by
  by_contra! short
  have hit:=WalletMandatoryInterface.component all subset n ok
  exact (Nat.not_le_of_lt short) (component_minimum all subset (tiny short hit) n ok)

private theorem orbit {f g : Aff} (i j : ℕ)
    (contact : ∀ t,shortcutStep^[i] (f.eval (WalletLocalGermTickets.ray40.R t))=
                    shortcutStep^[j] (g.eval (WalletLocalGermTickets.ray40.R t))) : WalletGermContacts.Meet f g z :=
  ⟨148,i,j,contact⟩

theorem two : PositiveRoute [d1,d2] z b b.nine :=by
  open WalletLocalGermTickets.ray40 in
  exact .trans (.orbit (by decide +kernel) (by decide +kernel) (orbit 27 48 contact0))
    (.trans (.buy (by simp)) (.trans (.orbit (by decide +kernel) (by decide +kernel) (orbit 199 214 contact1))
      (.trans (.buy (by simp)) (.orbit (by decide +kernel) (by decide +kernel) (orbit 96 60 contact2)))))

#print axioms local_minimum
#print axioms tree_minimum
#print axioms component_minimum
#print axioms two
end CollatzConjecture.WalletGermMinimum
