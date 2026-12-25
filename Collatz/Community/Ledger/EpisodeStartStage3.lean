import Collatz.Community.Ledger.EpisodeStartStage2

/- [lean-e] Episode-start stage 3 (draft, do-not-submit until stage 2
lands): two episode starts of the same value are more than G apart;
hence starts in [0,N) inject via d/(G+1) style spacing bound stated as
card*(G+1) <= N+G abstractly via the injection wrapper is NOT claimed;
only separation and ordering facts. Census/Collatz NOT established. -/

namespace CollatzConjecture.EpisodeStart

theorem starts_separated {α : Type*} {x : ℕ → α} {G : ℕ} {v : α}
    {p d : ℕ} (hp : IsEpisodeStart x G v p)
    (hd : IsEpisodeStart x G v d) (hpd : p < d) : G < d - p :=
  hd.2 p hpd hp.1

theorem starts_ne_of_near {α : Type*} {x : ℕ → α} {G : ℕ} {v : α}
    {p d : ℕ} (hp : IsEpisodeStart x G v p)
    (hd : IsEpisodeStart x G v d) (hnear : d - p ≤ G) (hpd : p < d) :
    False := by
  have := starts_separated hp hd hpd; omega

theorem start_value_eq {α : Type*} {x : ℕ → α} {G : ℕ} {v : α}
    {d : ℕ} (hd : IsEpisodeStart x G v d) : x d = v := hd.1

theorem no_start_between {α : Type*} {x : ℕ → α} {G : ℕ} {v : α}
    {p d : ℕ} (hd : IsEpisodeStart x G v d) (hpd : p < d)
    (hnear : d - p ≤ G) : x p ≠ v := by
  intro hp; have := hd.2 p hpd hp; omega

end CollatzConjecture.EpisodeStart
