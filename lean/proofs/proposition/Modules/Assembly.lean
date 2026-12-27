import Skeleton
import Mathlib.Combinatorics.SimpleGraph.Metric

/-! Passing from local certificates on strips to the original graph. -/
namespace Packing
variable {V : Type}

def SquareAt (G : SimpleGraph V) (f : V → Fin 5) (v : V) : Prop :=
  ∀ x y, (x = v ∨ G.Adj v x) → (y = v ∨ G.Adj v y) → f x = f y → x = y

def Sparse (L : List V) (f : V → Fin 5) :=
  ∀ x ∈ L, ∀ y ∈ L, f x = 4 → f y = 4 → x = y

structure Patch (G : SimpleGraph V) (T : Finset (Finset V)) (out : V → V)
    (c e : V → Fin 5) (s : Strip V) (g : V → Fin 5) : Prop where
  paint : ∀ f : V → Fin 5, (∀ x ∈ s.nodes, f x = g x) →
    (∀ x, Full T x → f x = c x) → ∀ x ∈ s.nodes, SquareAt G f x
  sparse : Sparse s.nodes g
  ends : ∀ x, Full T x → Touch s x → g (out x) = e x
  guard : ∀ x, Full T x → Touch s x → ∀ y ∈ s.nodes, g y = 4 → Ordinary T c x
  shared : ∀ x y, Full T x → Full T y → Joins s x y → out x = out y → Ordinary T c x
  far : ∀ x y, Full T x → Full T y → Joins s x y → c x = 4 → c y = 4 → ¬ G.Adj (out x) (out y)

structure Coherent (G : SimpleGraph V) (T : Finset (Finset V)) (P : Finset (Strip V))
    (out : V → V) (c e f : V → Fin 5) : Prop where
  core : ∀ x, Full T x → f x = c x
  strips : ∀ s ∈ P, Patch G T out c e s f

variable {G : SimpleGraph V} {T : Finset (Finset V)} {P : Finset (Strip V)}
  {out : V → V} {c e f : V → Fin 5} {s : Strip V} {x y a b : V}

theorem Schema.assemble (d : Schema G T P out)
    (patch : ∀ s ∈ P, ∃ g, Patch G T out c e s g) :
    ∃ f, Coherent G T P out c e f := by
  classical
  choose! g hg using patch
  have pick : ∀ x, ¬ Full T x → ∃ s ∈ P, x ∈ s.nodes := d.cover
  let f : V → Fin 5 := fun x =>
    if h : ¬ Full T x then g (pick x h).choose x else c x
  have core : ∀ x, Full T x → f x = c x := by
    intro x h
    simp [f, h]
  refine ⟨f, core, fun s hs => ?_⟩
  have eq : ∀ z ∈ s.nodes, f z = g s z := by
    intro z hz
    have hn := d.disj _ hs _ hz
    obtain ⟨ht, hzt⟩ := (pick z hn).choose_spec
    dsimp [f]
    rw [dite_eq_left hn, d.uniq _ ht _ hs _ hzt hz]
  have h := hg s hs
  refine ⟨fun F he => h.paint F (fun z hz => (he z hz).trans (eq z hz)), ?_, ?_, ?_, h.shared, h.far⟩
  · intro x hx y hy
    rw [eq _ hx, eq _ hy]
    exact h.sparse x hx y hy
  · intro x hx ht
    exact (eq _ ((d.touch hs hx).mp ht)).trans (h.ends x hx ht)
  · intro x hx ht y hy
    rw [eq _ hy]
    exact h.guard x hx ht y hy

namespace Coherent
variable (d : Schema G T P out) (p : Plan T (Links T P) c e) (u : Coherent G T P out c e f)
include d u

theorem outer (hx : Full T x) : f (out x) = e x := by
  obtain ⟨s, hs, ht⟩ := d.cover _ (d.outside hx)
  exact (u.strips s hs).ends _ hx ((d.touch hs hx).mpr ht)

include p in
theorem square (v : V) : SquareAt G f v := by
  by_cases hv : Full T v
  · obtain ⟨t, ht, hvt⟩ := hv
    have hv' : Full T v := ⟨t,ht,hvt⟩
    have split (z : V) (hz : z = v ∨ G.Adj v z) : z ∈ t ∨ z = out v := by
      rcases hz with rfl|hz
      · exact .inl hvt
      exact ((d.adj _ ht v hvt z).mp hz).imp And.right id
    have co (z : V) (hz : z ∈ t) := u.core z ⟨t,ht,hz⟩
    intro x y hx hy he
    rcases split x hx with h | rfl <;> rcases split y hy with k | rfl
    · rw [co _ h, co _ k] at he
      exact p.inj t ht h k he
    · rw [co _ h, u.outer d hv'] at he
      exact (p.avoid t ht _ hvt _ h he.symm).elim
    · rw [co _ k, u.outer d hv'] at he
      exact (p.avoid t ht _ hvt _ k he).elim
    · rfl
  obtain ⟨s, hs, hv⟩ := d.cover v hv
  exact (u.strips s hs).paint f (fun _ _ => rfl) u.core v hv

include p

private theorem common_triangle {t : Finset V} (ht : t ∈ T)
    (ha : a ∈ t) (hb : b ∈ t) (hax : G.Adj a x) (hby : G.Adj b y)
    (hx : f x = 4) (hy : f y = 4) : x = y := by
  have co (z : V) (hz : z ∈ t) := u.core z ⟨t,ht,hz⟩
  rcases (d.adj _ ht _ ha _).mp hax with ⟨_, h⟩ | rfl <;>
    rcases (d.adj _ ht _ hb _).mp hby with ⟨_, k⟩ | rfl
  · rw [co _ h] at hx
    rw [co _ k] at hy
    exact p.inj t ht h k (hx.trans hy.symm)
  · rw [co _ h] at hx
    rw [u.outer d ⟨t,ht,hb⟩] at hy
    exact (p.avoid _ ht _ hb _ h (hy.trans hx.symm)).elim
  · rw [co _ k] at hy
    rw [u.outer d ⟨t,ht,ha⟩] at hx
    exact (p.avoid _ ht _ ha _ k (hx.trans hy.symm)).elim
  · rw [u.outer d ⟨t,ht,ha⟩] at hx
    rw [u.outer d ⟨t,ht,hb⟩] at hy
    exact congrArg out (p.single _ ht _ ha _ hb hx hy)

private theorem through_hub (ha : Full T a) (hax : G.Adj a x) (hab : G.Adj a b)
    (hby : G.Adj b y) (hx : f x = 4) (hy : f y = 4) : x = y := by
  obtain ⟨t,ht,hat⟩ := ha
  have ha : Full T a := ⟨t,ht,hat⟩
  rcases (d.adj _ ht _ hat _).mp hab with ⟨_,hb⟩ | rfl
  · exact u.common_triangle d p ht hat hb hax hby hx hy
  rcases (d.adj _ ht _ hat _).mp hax with ⟨_,h⟩ | rfl
  · obtain ⟨s,hs,hm⟩ := d.cover _ (d.outside ha)
    have touch := (d.touch hs ha).mpr hm
    rw [u.core x ⟨t,ht,h⟩] at hx
    suffices Ordinary T c a from (this _ ht hat _ h hx).elim
    by_cases fy : Full T y
    · have eq := d.external fy (d.outside ha) hby.symm
      have ne : a ≠ y := by
        rintro rfl
        rw [u.core a ha] at hy
        exact hax.ne (p.inj _ ht hat h (hy.trans hx.symm))
      have ty := (d.touch hs fy).mpr (eq ▸ hm)
      exact (u.strips s hs).shared _ _ ha fy (touch.joins ty ne) eq
    · exact (u.strips s hs).guard _ ha touch _ (d.within hs hm fy hby) hy
  · exact u.square d p _ _ _ (.inl rfl) (.inr hby) (hx.trans hy.symm)

theorem triple (hxa : G.Adj x a) (hab : G.Adj a b) (hby : G.Adj b y)
    (hx : f x = 4) (hy : f y = 4) : x = y := by
  by_cases ha : Full T a
  · exact u.through_hub d p ha hxa.symm hab hby hx hy
  by_cases hb : Full T b
  · exact (u.through_hub d p hb hby hab.symm hxa.symm hy hx).symm
  obtain ⟨s,hs,hma⟩ := d.cover a ha
  have hmb := d.within hs hma hb hab
  have h := u.strips s hs
  by_cases fx : Full T x
  · have e₁ := d.external fx ha hxa
    have tx := (d.touch hs fx).mpr (e₁ ▸ hma)
    rw [u.core x fx] at hx
    by_cases fy : Full T y
    · have e₂ := d.external fy hb hby.symm
      have ty := (d.touch hs fy).mpr (e₂ ▸ hmb)
      rw [u.core y fy] at hy
      by_contra ne
      exact h.far _ _ fx fy (tx.joins ty ne) hx hy (e₁ ▸ e₂ ▸ hab)
    · have o := h.guard _ fx tx _ (d.within hs hmb fy hby) hy
      obtain ⟨t,ht,hxt⟩ := fx
      exact (o _ ht hxt _ hxt hx).elim
  have mx := d.within hs hma fx hxa.symm
  by_cases fy : Full T y
  · have e₂ := d.external fy hb hby.symm
    have ty := (d.touch hs fy).mpr (e₂ ▸ hmb)
    have o := h.guard _ fy ty _ mx hx
    rw [u.core y fy] at hy
    obtain ⟨t,ht,hyt⟩ := fy
    exact (o _ ht hyt _ hyt hy).elim
  exact h.sparse _ mx _ (d.within hs hmb fy hby) hx hy

end Coherent
end Packing

/-! Extended distance also covers pairs in different components. -/
namespace Packing
variable {V : Type} {G : SimpleGraph V} {x y : V}

private theorem walk_three (w : G.Walk x y) (len : w.length = 3) :
    ∃ a b, G.Adj x a ∧ G.Adj a b ∧ G.Adj b y := by
  cases w with
  | nil => simp at len
  | cons h w =>
    cases w with
    | nil => simp at len
    | cons k w =>
      cases w with
      | nil => simp at len
      | cons m w =>
        cases w with
        | nil => exact ⟨_, _, h, k, m⟩
        | cons => simp only [SimpleGraph.Walk.length_cons] at len; omega

theorem separated {f : V → Fin 5}
    (pair : ∀ v, SquareAt G f v)
    (three : ∀ {x a b y : V}, G.Adj x a → G.Adj a b → G.Adj b y →
      f x = 4 → f y = 4 → x = y)
    (ne : x ≠ y) (eq : f x = f y) :
    if f x = 4 then (3 : ℕ∞) < G.edist x y else (2 : ℕ∞) < G.edist x y := by
  have two : (2 : ℕ∞) < G.edist x y := by
    refine SimpleGraph.two_lt_edist_iff.mpr ⟨ne, ?_, Set.eq_empty_of_forall_notMem ?_⟩
    · intro h
      exact ne (pair x x y (.inl rfl) (.inr h) eq)
    · intro z hz
      obtain ⟨h,k⟩ := G.mem_commonNeighbors.mp hz
      exact ne (pair z x y (.inr h.symm) (.inr k.symm) eq)
  split
  · next hx =>
    have le : (3 : ℕ∞) ≤ G.edist x y := by
      convert (ENat.add_one_le_iff (by simp)).mpr two using 1
      rfl
    refine lt_of_le_of_ne le ?_
    intro e
    obtain ⟨w, hw⟩ := SimpleGraph.exists_walk_of_edist_ne_top
      (show G.edist x y ≠ ⊤ by rw [← e]; simp)
    rw [← e] at hw
    obtain ⟨a,b,h,k,m⟩ := walk_three w (by exact_mod_cast hw)
    exact ne (three h k m hx (eq.symm.trans hx))
  · exact two

end Packing
