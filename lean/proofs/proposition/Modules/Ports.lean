import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
Inside a triangle its three ports need distinct colours. The external
constraints form disjoint sets of two or three ports. Pairs require
distinct colours, while triples require a repetition.
-/

namespace Packing.Ports
open Finset
variable {V : Type} {T E : Finset (Finset V)}

structure Data (T E : Finset (Finset V)) : Prop where
  td : (↑T : Set (Finset V)).PairwiseDisjoint id
  ts : ∀ t ∈ T, t.card = 3
  ed : (↑E : Set (Finset V)).PairwiseDisjoint id
  es : ∀ e ∈ E, e.card = 2 ∨ e.card = 3
  diff : ∀ e ∈ E, e ∉ T

def Good (T E : Finset (Finset V)) (c : V → Fin 3) : Prop :=
  (∀ t ∈ T, Set.InjOn c ↑t) ∧
  (∀ e ∈ E, e.card = 2 → Set.InjOn c ↑e) ∧
  (∀ e ∈ E, e.card = 3 → ¬ Set.InjOn c ↑e)

def Thin (T E : Finset (Finset V)) : Prop :=
  ∀ e ∈ E, e.card = 3 → ∀ t ∈ T, ∀ x ∈ e, x ∈ t → ∀ y ∈ e, y ∈ t → x = y

theorem same_block (dis : (↑T : Set (Finset V)).PairwiseDisjoint id)
    {a b : Finset V} (ha : a ∈ T) (hb : b ∈ T) {x : V} (xa : x ∈ a) (xb : x ∈ b) :
    a = b := by
  by_contra ne
  exact disjoint_left.mp (show Disjoint a b from dis ha hb ne) xa xb

theorem fresh (s : Finset (Fin 3)) (h : s.card ≤ 2) : ∃ d : Fin 3, d ∉ s := by
  have lt : s.card < (univ : Finset (Fin 3)).card := by
    rw [card_univ, Fintype.card_fin]
    omega
  obtain ⟨d, _, hd⟩ := exists_mem_notMem_of_card_lt_card lt
  exact ⟨d, hd⟩

/-- Mark a port of each triangle without marking two ports of any external block. -/
structure Marks (T E : Finset (Finset V)) (M : Finset V) : Prop where
  inside : ∀ t ∈ T, ∃ x ∈ t, x ∈ M
  outside : ∀ e ∈ E, ∀ x ∈ e, x ∈ M → ∀ y ∈ e, y ∈ M → x = y

/-- Ports without an external constraint receive singleton blocks. -/
private theorem boxes (h : Data T E) :
    ∃ b : V → Finset V, (∀ x, x ∈ b x) ∧ (∀ x, (b x).card ≤ 3) ∧
      ∀ e ∈ E, ∀ x ∈ e, b x = e := by
  classical
  have chooseBox (x : V) :
      ∃ s : Finset V, x ∈ s ∧ s.card ≤ 3 ∧ ∀ e ∈ E, x ∈ e → s = e := by
    by_cases ex : ∃ e ∈ E, x ∈ e
    · obtain ⟨e, he, xe⟩ := ex
      have sz := h.es e he
      exact ⟨e, xe, by omega, fun _ hf xf => same_block h.ed he hf xe xf⟩
    · exact ⟨{x}, mem_singleton_self _, by simp, fun e he xe => (ex ⟨e, he, xe⟩).elim⟩
  choose b hb using chooseBox
  exact ⟨b, fun x => (hb x).1, fun x => (hb x).2.1, fun e he x hx => (hb x).2.2 e he hx⟩

/-- Hall's condition follows by counting ports. Each triangle contributes
three, and each available block accounts for at most three. -/
theorem marks (h : Data T E) : ∃ M, Marks T E M := by
  classical
  obtain ⟨b, own, size, block⟩ := boxes h
  let choices : T → Finset (Finset V) := fun t => t.val.image b
  have hall (S : Finset T) : S.card ≤ (S.biUnion choices).card := by
    let R := S.biUnion choices
    have sep : (↑S : Set T).PairwiseDisjoint (fun t => t.val) := by
      intro t _ u _ ne
      exact h.td t.property u.property (fun eq => ne (Subtype.ext eq))
    have sub : S.biUnion (fun t => t.val) ⊆ R.biUnion id := by
      intro x hx
      obtain ⟨t, ht, xt⟩ := mem_biUnion.mp hx
      have mb : b x ∈ R := mem_biUnion.mpr ⟨t, ht, mem_image_of_mem b xt⟩
      exact mem_biUnion.mpr ⟨b x, mb, own x⟩
    have cap : ∀ r ∈ R, (id r).card ≤ 3 := by
      intro r hr
      obtain ⟨t, _, tr⟩ := mem_biUnion.mp hr
      obtain ⟨x, _, rfl⟩ := mem_image.mp tr
      exact size x
    have le := (card_le_card sub).trans (card_biUnion_le.trans (sum_le_sum cap))
    rw [card_biUnion sep] at le
    simp only [show ∀ t : T, t.val.card = 3 from fun t => h.ts _ t.property,
      sum_const, nsmul_eq_mul, Nat.cast_id] at le
    change S.card ≤ R.card
    omega
  obtain ⟨f, inj, avail⟩ := (all_card_le_biUnion_card_iff_existsInjective' choices).mp hall
  have pick (t : T) : ∃ x ∈ t.val, b x = f t := mem_image.mp (avail t)
  choose m hm using pick
  refine ⟨univ.image m, ?_, ?_⟩
  · intro t ht
    exact ⟨m ⟨t, ht⟩, (hm ⟨t, ht⟩).1, mem_image_of_mem _ (mem_univ _)⟩
  · intro e he x xe xm y ye ym
    obtain ⟨t, _, rfl⟩ := mem_image.mp xm
    obtain ⟨u, _, rfl⟩ := mem_image.mp ym
    apply congrArg m
    apply inj
    rw [← (hm t).2, ← (hm u).2, block e he _ xe, block e he _ ye]

end Packing.Ports

/-! On a thin family, each external triple can reserve two unmarked ports
in different triangles. Give these two the same colour. -/

namespace Packing.Ports
open Finset
variable {V : Type} {T E : Finset (Finset V)} {M : Finset V}

/-- A partial colouring on a set of ports. -/
def Proper (T : Finset (Finset V)) (S : Set V) (c : V → Fin 3) : Prop :=
  ∀ t ∈ T, ∀ x ∈ t, x ∈ S → ∀ y ∈ t, y ∈ S → c x = c y → x = y

/-- Any partial proper colouring extends independently in each triangle. -/
theorem complete (h : Data T E) {S : Set V} {c : V → Fin 3} (p : Proper T S c) :
    ∃ g : V → Fin 3, (∀ t ∈ T, Set.InjOn g ↑t) ∧ Set.EqOn g c S := by
  classical
  have step (A : Finset V) :
      ∃ g : V → Fin 3, Proper T (S ∪ ↑A) g ∧ Set.EqOn g c S := by
    induction A using Finset.induction_on with
    | empty => exact ⟨c, by simpa using p, fun _ _ => rfl⟩
    | @insert a A _ ih =>
      obtain ⟨g, pg, same⟩ := ih
      by_cases old : a ∈ S ∪ (↑A : Set V)
      · have eq : S ∪ (↑(insert a A) : Set V) = S ∪ ↑A := by
          ext u
          simp only [Set.mem_union, mem_coe, mem_insert]
          rcases old with ha | ha <;> grind
        rw [eq]
        exact ⟨g, pg, same⟩
      have avoid : ∃ d : Fin 3, ∀ t ∈ T, a ∈ t → ∀ y ∈ t, y ≠ a → g y ≠ d := by
        by_cases ex : ∃ t ∈ T, a ∈ t
        · obtain ⟨t, ht, at'⟩ := ex
          obtain ⟨d, hd⟩ := fresh ((t.erase a).image g) (card_image_le.trans
            (by rw [card_erase_of_mem at', h.ts _ ht]))
          refine ⟨d, ?_⟩
          intro u hu au y yu ne eq
          have ut := same_block h.td hu ht au at'
          subst u
          exact hd (mem_image.mpr ⟨y, mem_erase.mpr ⟨ne, yu⟩, eq⟩)
        · exact ⟨0, fun t ht at' => (ex ⟨t, ht, at'⟩).elim⟩
      obtain ⟨d, hd⟩ := avoid
      refine ⟨fun x => if x = a then d else g x, ?_, ?_⟩
      · intro t ht x xt xs y yt ys eq
        by_cases xa : x = a
        · subst x
          by_contra ay
          exact hd t ht xt y yt (Ne.symm ay) (by simpa [Ne.symm ay] using eq.symm)
        by_cases ya : y = a
        · subst y
          exact (hd t ht yt x xt xa (by simpa [xa] using eq)).elim
        exact pg t ht x xt (by simpa [xa] using xs) y yt (by simpa [ya] using ys)
          (by simpa [xa, ya] using eq)
      · intro x hx
        have ne : x ≠ a := fun eq => old (.inl (eq ▸ hx))
        simpa [ne] using same hx
  obtain ⟨g, pg, same⟩ := step (T.biUnion id)
  exact ⟨g, fun t ht x hx y hy => pg t ht x hx (.inr (mem_biUnion.mpr ⟨t, ht, hx⟩))
    y hy (.inr (mem_biUnion.mpr ⟨t, ht, hy⟩)), same⟩

/-- Each unmarked port has at most one other unmarked port in its triangle. -/
private theorem avoid_one (h : Data T E) (m : Marks T E M) {x : V} (xm : x ∉ M)
    (c : V → Fin 3) :
    ∃ D : Finset (Fin 3), D.card ≤ 1 ∧
      ∀ t ∈ T, x ∈ t → ∀ y ∈ t, y ∉ M → x ≠ y → c y ∈ D := by
  classical
  by_cases ex : ∃ t ∈ T, x ∈ t
  · obtain ⟨t, ht, xt⟩ := ex
    obtain ⟨z, zt, zm⟩ := m.inside _ ht
    have zx : z ≠ x := fun eq => xm (eq ▸ zm)
    refine ⟨((t.erase x).erase z).image c, card_image_le.trans ?_, ?_⟩
    · rw [card_erase_of_mem (mem_erase.mpr ⟨zx, zt⟩), card_erase_of_mem xt, h.ts _ ht]
    · intro u hu xu y yu ym ne
      have ut := same_block h.td hu ht xu xt
      subst u
      exact mem_image_of_mem _ (mem_erase.mpr ⟨fun eq => ym (eq.symm ▸ zm),
        mem_erase.mpr ⟨ne.symm, yu⟩⟩)
  · exact ⟨∅, by simp, fun t ht xt => (ex ⟨t, ht, xt⟩).elim⟩

def Repeated (E : Finset (Finset V)) (M : Finset V) (c : V → Fin 3) : Prop :=
  ∀ e ∈ E, e.card = 3 → ∃ x ∈ e, x ∉ M ∧ ∃ y ∈ e, y ∉ M ∧ x ≠ y ∧ c x = c y

/-- Two unmarked ports of a triple have at most two forbidden colours together.
Recolouring them does not affect earlier disjoint triples. -/
theorem paired (h : Data T E) (th : Thin T E) (m : Marks T E M) :
    ∃ c : V → Fin 3, (∀ t ∈ T, Set.InjOn c ↑t) ∧ Repeated E M c := by
  classical
  have aux (F : Finset (Finset V)) (sub : F ⊆ E) :
      ∃ c : V → Fin 3, Proper T (↑M)ᶜ c ∧ Repeated F M c := by
    induction F using Finset.induction_on with
    | empty =>
      obtain ⟨g, pg, _⟩ := complete h (S := ∅) (c := fun _ => 0)
        (fun _ _ _ _ hx => hx.elim)
      exact ⟨g, fun t ht x hx _ y hy _ => pg t ht hx hy, by simp [Repeated]⟩
    | @insert e F ef ih =>
      obtain ⟨he, sub'⟩ := insert_subset_iff.mp sub
      obtain ⟨c, pc, rep⟩ := ih sub'
      by_cases sz : e.card = 3
      swap
      · refine ⟨c, pc, ?_⟩
        intro f hf fs
        rcases mem_insert.mp hf with rfl | hf
        · exact (sz fs).elim
        · exact rep f hf fs
      have cap : (e ∩ M).card ≤ 1 := by
        apply card_le_one.mpr
        intro x hx y hy
        exact m.outside _ he _ (mem_inter.mp hx).1 (mem_inter.mp hx).2 _
          (mem_inter.mp hy).1 (mem_inter.mp hy).2
      obtain ⟨x, hx, y, hy, xy⟩ := one_lt_card.mp
        (show 1 < (e \ M).card by have := card_sdiff_add_card_inter e M; omega)
      obtain ⟨xe, xm⟩ := mem_sdiff.mp hx
      obtain ⟨ye, ym⟩ := mem_sdiff.mp hy
      obtain ⟨D, d1, dx⟩ := avoid_one h m xm c
      obtain ⟨R, r1, ry⟩ := avoid_one h m ym c
      obtain ⟨d, fresh'⟩ := fresh (D ∪ R) ((card_union_le _ _).trans (by omega))
      let g (z : V) := if z = x ∨ z = y then d else c z
      have avoid {t : Finset V} (ht : t ∈ T) {a b : V} (at' : a ∈ t) (bt : b ∈ t)
          (bm : b ∉ M) (ab : a ≠ b) (ha : a = x ∨ a = y) : g b ≠ d := by
        have hb : ¬(b = x ∨ b = y) := by
          intro hb
          exact ab (th _ he sz t ht _ (ha.elim (by rintro rfl; exact xe)
            (by rintro rfl; exact ye)) at' _ (hb.elim (by rintro rfl; exact xe)
            (by rintro rfl; exact ye)) bt)
        intro eq
        have cb : c b = d := by simpa [g, hb] using eq
        apply fresh'
        rw [← cb]
        rcases ha with rfl | rfl
        · exact mem_union_left _ (dx t ht at' b bt bm ab)
        · exact mem_union_right _ (ry t ht at' b bt bm ab)
      refine ⟨g, ?_, ?_⟩
      · intro t ht a at' am b bt bm eq
        by_contra ne
        by_cases ha : a = x ∨ a = y
        · exact avoid ht at' bt bm ne ha (by simpa [g, ha] using eq.symm)
        by_cases hb : b = x ∨ b = y
        · exact avoid ht bt at' am (Ne.symm ne) hb (by simpa [g, hb] using eq)
        exact ne (pc t ht a at' am b bt bm (by simpa [g, ha, hb] using eq))
      · intro f hf fs
        rcases mem_insert.mp hf with rfl | hf
        · exact ⟨x, xe, xm, y, ye, ym, xy, by simp [g]⟩
        obtain ⟨a, af, am, b, bf, bm, ab, eq⟩ := rep f hf fs
        have keep (z : V) (zf : z ∈ f) : g z = c z := by
          have out : z ∉ e := fun ze => ef ((same_block h.ed (sub' hf) he zf ze) ▸ hf)
          have zx : z ≠ x := fun eq => out (eq.symm ▸ xe)
          have zy : z ≠ y := fun eq => out (eq.symm ▸ ye)
          simp [g, zx, zy]
        exact ⟨a, af, am, b, bf, bm, ab, by rw [keep _ af, keep _ bf, eq]⟩
  obtain ⟨c, pc, rep⟩ := aux E (Subset.refl _)
  obtain ⟨g, pg, same⟩ := complete h pc
  refine ⟨g, pg, ?_⟩
  intro e he sz
  obtain ⟨x, xe, xm, y, ye, ym, xy, eq⟩ := rep e he sz
  exact ⟨x, xe, xm, y, ye, ym, xy, (same xm).trans (eq.trans (same ym).symm)⟩

end Packing.Ports

/-! Remove monochromatic pairs one colour at a time. A swap giving the
new colour to a marked port cannot create a conflict in an earlier colour. -/

namespace Packing.Ports
open Finset
variable {V : Type} {T E : Finset (Finset V)} {M : Finset V}

def Covered (T E : Finset (Finset V)) : Prop :=
  ∀ e ∈ E, e.card = 2 → ∀ x ∈ e, ∃ t ∈ T, x ∈ t

structure Ready (T E : Finset (Finset V)) (M : Finset V) (P : Finset (Fin 3))
    (c : V → Fin 3) : Prop where
  proper : ∀ t ∈ T, Set.InjOn c ↑t
  triples : Repeated E M c
  pairs : ∀ e ∈ E, e.card = 2 → ∀ a ∈ P, ¬ ∀ z ∈ e, c z = a

variable {P : Finset (Fin 3)} {d : Fin 3} {c : V → Fin 3}

/-- If d is still the colour of both ends, exchange one of the ends
with a marked port of the same triangle. -/
private theorem improve (h : Data T E) (cov : Covered T E) (m : Marks T E M)
    (ok : Ready T E M P c) (dp : d ∉ P)
    {e : Finset V} (he : e ∈ E) (se : e.card = 2) (bad : ∀ z ∈ e, c z = d) :
    ∃ g : V → Fin 3, Ready T E M P g ∧
      (M.filter (fun z => g z ≠ d)) ⊂ M.filter (fun z => c z ≠ d) := by
  classical
  have pick : ∃ x ∈ e, x ∉ M := by
    by_contra! sub
    have le := card_le_one.mpr
      (show ∀ a ∈ e, ∀ b ∈ e, a = b from fun a ha b hb =>
        m.outside _ he a ha (sub a ha) b hb (sub b hb))
    omega
  obtain ⟨x, xe, xm⟩ := pick
  obtain ⟨t, ht, xt⟩ := cov e he se x xe
  obtain ⟨q, qt, qm⟩ := m.inside t ht
  have cx := bad _ xe
  have cq : c q ≠ d := by
    intro eq
    have qx : q = x := ok.proper t ht qt xt (eq.trans cx.symm)
    exact xm (qx ▸ qm)
  let g := c ∘ Equiv.swap x q
  have gq : g q = d := by simp [g, cx]
  have fix {z : V} (zx : z ≠ x) (zq : z ≠ q) : g z = c z := by
    simp only [g, Function.comp_apply, Equiv.swap_apply_of_ne_of_ne zx zq]
  refine ⟨g, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro u hu
    apply (ok.proper u hu).comp (Equiv.swap x q).injective.injOn
    intro z zu
    by_cases zx : z = x
    · subst z
      rw [Equiv.swap_apply_left, same_block h.td hu ht zu xt]
      exact qt
    by_cases zq : z = q
    · subst z
      rw [Equiv.swap_apply_right, same_block h.td hu ht zu qt]
      exact xt
    rw [Equiv.swap_apply_of_ne_of_ne zx zq]
    exact zu
  · intro f hf sf
    obtain ⟨a, af, am, b, bf, bm, ab, eq⟩ := ok.triples f hf sf
    have keep (z : V) (zf : z ∈ f) (zm : z ∉ M) : g z = c z := by
      apply fix (z := z) _ (fun eq => zm (eq.symm ▸ qm))
      rintro rfl
      have fe := same_block h.ed hf he zf xe
      rw [fe] at sf
      omega
    exact ⟨a, af, am, b, bf, bm, ab, by rw [keep _ af am, keep _ bf bm, eq]⟩
  · intro f hf sf a ap all
    have ad : a ≠ d := fun eq => dp (eq ▸ ap)
    have noQ (z : V) (zf : z ∈ f) : z ≠ q := by
      rintro rfl
      exact ad ((all _ zf).symm.trans gq)
    have noX : x ∉ f := by
      intro xf
      obtain ⟨y, yf, yx⟩ := exists_mem_notMem_of_card_lt_card
        (show ({x} : Finset V).card < f.card by simp [sf])
      have fe := same_block h.ed hf he xf xe
      have ne : y ≠ x := fun eq => yx (mem_singleton.mpr eq)
      exact ad (((all _ yf).symm.trans (fix ne (noQ _ yf))).trans (bad _ (fe ▸ yf)))
    apply ok.pairs f hf sf a ap
    intro z zf
    exact (fix (fun eq => noX (eq ▸ zf)) (noQ _ zf)).symm.trans (all _ zf)
  · intro z hz
    obtain ⟨zm, ne⟩ := mem_filter.mp hz
    have zx : z ≠ x := fun eq => xm (eq ▸ zm)
    have zq : z ≠ q := fun eq => ne (eq.symm ▸ gq)
    exact mem_filter.mpr ⟨zm, by rwa [← fix zx zq]⟩
  · intro sub
    exact (mem_filter.mp (sub (mem_filter.mpr ⟨qm, cq⟩))).2 gq

/-- Among colourings respecting the previous requirements, minimize
the number of marked ports missing the next colour. -/
theorem thin_good (h : Data T E) (th : Thin T E) (cov : Covered T E) :
    ∃ c, Good T E c := by
  classical
  obtain ⟨M, m⟩ := marks h
  have aux (P : Finset (Fin 3)) : ∃ c, Ready T E M P c := by
    induction P using Finset.induction_on with
    | empty =>
      obtain ⟨c, pc, rep⟩ := paired h th m
      exact ⟨c, pc, rep, by simp⟩
    | @insert d P dp ih =>
      let score (c : V → Fin 3) := (M.filter (fun z => c z ≠ d)).card
      have existsScore : ∃ n : ℕ, ∃ c, Ready T E M P c ∧ score c = n := by
        obtain ⟨c, hc⟩ := ih
        exact ⟨_, c, hc, rfl⟩
      obtain ⟨c, ok, best⟩ := Nat.find_spec existsScore
      refine ⟨c, ok.proper, ok.triples, ?_⟩
      intro e he se a ap bad
      rcases mem_insert.mp ap with rfl | ap
      · obtain ⟨g, hg, less⟩ := improve h cov m ok dp he se bad
        have minimal := Nat.find_min' existsScore (m := score g) ⟨g, hg, rfl⟩
        exact (card_lt_card less).not_ge (best.le.trans minimal)
      · exact ok.pairs _ he se _ ap bad
  obtain ⟨c, ok⟩ := aux univ
  refine ⟨c, ok.proper, ?_, ?_⟩
  · intro e he se x hx y hy eq
    by_contra ne
    have pair : ({x, y} : Finset V) = e :=
      eq_of_subset_of_card_le (insert_subset_iff.mpr ⟨hx, singleton_subset_iff.mpr hy⟩)
        (by rw [se, card_pair ne])
    apply ok.pairs _ he se (c y) (mem_univ _)
    intro z hz
    rw [← pair, mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact eq
    · rfl
  · intro e he se inj
    obtain ⟨x, xe, _, y, ye, _, xy, eq⟩ := ok.triples e he se
    exact xy (inj xe ye eq)

end Packing.Ports

/-! Local reductions for a free port or a triangle sharing two ports
with an external triple. Both reduce the number of external constraints. -/

namespace Packing.Ports
open Finset
variable {V : Type} {T E : Finset (Finset V)} {e t : Finset V}
  {x y : V} {c g : V → Fin 3}

def Rule (e : Finset V) (c : V → Fin 3) : Prop :=
  (e.card = 2 → Set.InjOn c ↑e) ∧ (e.card = 3 → ¬ Set.InjOn c ↑e)

theorem Good.rule (ok : Good T E c) (he : e ∈ E) : Rule e c :=
  ⟨ok.2.1 e he, ok.2.2 e he⟩

theorem Rule.congr (ok : Rule e c) (same : Set.EqOn c g ↑e) : Rule e g :=
  ⟨fun sz => (ok.1 sz).congr same, fun sz inj => ok.2 sz (inj.congr same.symm)⟩

theorem rules (p : ∀ t ∈ T, Set.InjOn c ↑t) (r : ∀ e ∈ E, Rule e c) : Good T E c :=
  ⟨p, fun e he => (r e he).1, fun e he => (r e he).2⟩

theorem Data.sub (h : Data T E) {S F} (st : S ⊆ T) (fe : F ⊆ E) : Data S F := by
  refine ⟨?_, fun t ht => h.ts t (st ht), ?_, fun e he => h.es e (fe he),
    fun e he hes => h.diff e (fe he) (st hes)⟩
  · intro t ht u hu ne
    exact h.td (st ht) (st hu) ne
  · intro e he f hf ne
    exact h.ed (fe he) (fe hf) ne

/-- With the other ports fixed, at least two colours work at any one
port of an external block. Thus we may additionally avoid one colour. -/
private theorem choice_in (sz : e.card = 2 ∨ e.card = 3) (xe : x ∈ e)
    (c : V → Fin 3) (d : Fin 3) :
    ∃ a : Fin 3, a ≠ d ∧ ∀ g : V → Fin 3, g x = a →
      (∀ u ∈ e, u ≠ x → g u = c u) → Rule e g := by
  classical
  rcases sz with sz | sz
  · obtain ⟨y, ys⟩ := card_eq_one.mp
      (show (e.erase x).card = 1 by rw [card_erase_of_mem xe, sz])
    obtain ⟨a, ha⟩ := fresh {d, c y} card_le_two
    simp only [mem_insert, mem_singleton, not_or] at ha
    refine ⟨a, ha.1, ?_⟩
    intro g gx same
    have ym := mem_erase.mp (show y ∈ e.erase x by simp [ys])
    have gy := same _ ym.2 ym.1
    refine ⟨fun _ => ?_, fun s => by omega⟩
    rw [← insert_erase xe, ys, coe_insert, coe_singleton, Set.injOn_pair]
    exact fun eq => (ha.2 (gx.symm.trans (eq.trans gy))).elim
  · obtain ⟨y, z, yz, ys⟩ := card_eq_two.mp
      (show (e.erase x).card = 2 by rw [card_erase_of_mem xe, sz])
    have ym := mem_erase.mp (show y ∈ e.erase x by simp [ys])
    have zm := mem_erase.mp (show z ∈ e.erase x by simp [ys])
    have pick : ∃ a : Fin 3, a ≠ d ∧ (a = c y ∨ a = c z ∨ c y = c z) := by
      by_cases ny : c y = d
      · by_cases nz : c z = d
        · obtain ⟨a, ha⟩ := fresh {d} (by simp)
          exact ⟨a, fun eq => ha (mem_singleton.mpr eq), .inr (.inr (ny.trans nz.symm))⟩
        · exact ⟨c z, nz, .inr (.inl rfl)⟩
      · exact ⟨c y, ny, .inl rfl⟩
    obtain ⟨a, ad, eq⟩ := pick
    refine ⟨a, ad, ?_⟩
    intro g gx same
    have gy := same _ ym.2 ym.1
    have gz := same _ zm.2 zm.1
    refine ⟨fun s => by omega, ?_⟩
    intro _ inj
    rcases eq with eq | eq | eq
    · exact ym.1 (inj ym.2 xe (gy.trans (eq.symm.trans gx.symm)))
    · exact zm.1 (inj zm.2 xe (gz.trans (eq.symm.trans gx.symm)))
    · exact yz (inj ym.2 zm.2 (gy.trans (eq.trans gz.symm)))

theorem choice_at (h : Data T E) (x : V) (c : V → Fin 3) (d : Fin 3) :
    ∃ a : Fin 3, a ≠ d ∧ ∀ e ∈ E, x ∈ e → ∀ g : V → Fin 3, g x = a →
      (∀ u ∈ e, u ≠ x → g u = c u) → Rule e g := by
  by_cases ex : ∃ e ∈ E, x ∈ e
  · obtain ⟨e, he, xe⟩ := ex
    obtain ⟨a, ad, ok⟩ := choice_in (h.es _ he) xe c d
    refine ⟨a, ad, ?_⟩
    intro f hf xf
    rw [same_block h.ed hf he xf xe]
    exact ok
  · obtain ⟨a, ha⟩ := fresh {d} (by simp)
    exact ⟨a, fun eq => ha (mem_singleton.mpr eq), fun e he xe => (ex ⟨e, he, xe⟩).elim⟩

/-- A pair with a port outside all triangles can be dealt with last. -/
theorem uncovered (h : Data T E) (he : e ∈ E) (xe : x ∈ e)
    (out : ∀ t ∈ T, x ∉ t) [DecidableEq V] (ok : Good T (E.erase e) c) :
    ∃ g, Good T E g := by
  obtain ⟨a, _, valid⟩ := choice_at h x c 0
  let g (u : V) := if u = x then a else c u
  have fix (u : V) (ux : u ≠ x) : g u = c u := by simp [g, ux]
  refine ⟨g, rules ?_ ?_⟩
  · intro t ht
    exact (ok.1 _ ht).congr (fun u hu => (fix u (fun eq => out t ht (eq ▸ hu))).symm)
  · intro f hf
    by_cases fe : f = e
    · subst f
      exact valid _ he xe g (by simp [g]) (fun u _ => fix u)
    · apply (ok.rule (mem_erase.mpr ⟨fe, hf⟩)).congr
      intro u hu
      exact (fix u (fun eq => fe (same_block h.ed hf he (eq ▸ hu) xe))).symm

theorem third [DecidableEq V] (sz : e.card = 3) (xe : x ∈ e) (ye : y ∈ e)
    (xy : x ≠ y) : ∃ z, z ≠ x ∧ z ≠ y ∧ e = {x, y, z} := by
  obtain ⟨z, ze, no⟩ := exists_mem_notMem_of_card_lt_card
    (show ({x, y} : Finset V).card < e.card by rw [card_pair xy, sz]; decide)
  simp only [mem_insert, mem_singleton, not_or] at no
  refine ⟨z, no.1, no.2, (eq_of_subset_of_card_le ?_ ?_).symm⟩
  · simp [insert_subset_iff, xe, ye, ze]
  · simp [sz, xy, Ne.symm no.1, Ne.symm no.2]

/-- If an external triple uses two ports x and y of the same triangle,
its remaining colour must occur on one of them. Give that colour to x.
Only the third port q of the triangle may have another constraint. -/
theorem doubled [DecidableEq V] (h : Data T E) (he : e ∈ E) (sz : e.card = 3)
    (ht : t ∈ T) (xe : x ∈ e) (xt : x ∈ t) (ye : y ∈ e) (yt : y ∈ t) (xy : x ≠ y)
    (ok : Good (T.erase t) (E.filter (fun f => Disjoint f t)) c) :
    ∃ g, Good T E g := by
  obtain ⟨z, zx, zy, ez⟩ := third sz xe ye xy
  obtain ⟨q, qx, qy, tq⟩ := third (h.ts _ ht) xt yt xy
  have zq : z ≠ q := by
    intro eq
    apply h.diff e he
    rw [ez, eq, ← tq]
    exact ht
  obtain ⟨a, az, valid⟩ := choice_at h q c (c z)
  obtain ⟨b, hb⟩ := fresh {a, c z} card_le_two
  simp only [mem_insert, mem_singleton, not_or] at hb
  let g (u : V) := if u = q then a else if u = x then c z else if u = y then b else c u
  have fix {u : V} (ut : u ∉ t) : g u = c u := by
    simp only [tq, mem_insert, mem_singleton, not_or] at ut
    simp [g, ut.2.2, ut.1, ut.2.1]
  have gx : g x = c z := by simp [g, qx.symm]
  have gy : g y = b := by simp [g, qy.symm, xy.symm]
  have gq : g q = a := by simp [g]
  refine ⟨g, rules ?_ ?_⟩
  · intro u hu
    by_cases ut : u = t
    · subst u
      apply card_image_iff.mp
      simp [tq, gx, gy, gq, xy, qx.symm, qy.symm, az.symm, hb.1, Ne.symm hb.2]
    · apply (ok.1 _ (mem_erase.mpr ⟨ut, hu⟩)).congr
      intro v vu
      exact (fix (fun vt => ut (same_block h.td hu ht vu vt))).symm
  · intro f hf
    by_cases fe : f = e
    · subst f
      refine ⟨fun s => by omega, ?_⟩
      intro _ inj
      have ze : z ∈ e := by simp [ez]
      exact zx (inj ze xe ((fix (by simp [tq, zx, zy, zq])).trans gx.symm))
    have shared (u : V) (uf : u ∈ f) (ut : u ∈ t) : u = q := by
      rw [tq, mem_insert, mem_insert, mem_singleton] at ut
      rcases ut with rfl | rfl | eq
      · exact (fe (same_block h.ed hf he uf xe)).elim
      · exact (fe (same_block h.ed hf he uf ye)).elim
      · exact eq
    by_cases dis : Disjoint f t
    · apply (ok.rule (mem_filter.mpr ⟨hf, dis⟩)).congr
      intro u uf
      exact (fix (disjoint_left.mp dis uf)).symm
    · obtain ⟨u, uf, ut⟩ := not_disjoint_iff.mp dis
      apply valid f hf ((shared u uf ut) ▸ uf) g gq
      exact fun v vf vq => fix (fun vt => vq (shared v vf vt))

end Packing.Ports

/-! Simultaneous three-colouring for disjoint triangles and disjoint
external constraints of sizes two and three. -/

namespace Packing.Ports
open Finset
variable {V : Type} {T E : Finset (Finset V)}

theorem solve (h : Data T E) : ∃ c, Good T E c := by
  classical
  induction E using Finset.strongInductionOn generalizing T with
  | _ E ih =>
    by_cases th : Thin T E
    · by_cases cov : Covered T E
      · exact thin_good h th cov
      unfold Covered at cov
      push Not at cov
      obtain ⟨e, he, _, x, xe, out⟩ := cov
      obtain ⟨_, ok⟩ := ih _ (erase_ssubset he)
        (h.sub (Subset.refl _) (erase_subset _ _))
      exact uncovered h he xe out ok
    · unfold Thin at th
      push Not at th
      obtain ⟨e, he, sz, t, ht, x, xe, xt, y, ye, yt, xy⟩ := th
      have less : E.filter (fun f => Disjoint f t) ⊂ E := by
        refine ⟨filter_subset _ _, ?_⟩
        intro sub
        exact disjoint_left.mp (mem_filter.mp (sub he)).2 xe xt
      obtain ⟨_, ok⟩ := ih _ less (h.sub (erase_subset t T) less.1)
      exact doubled h he sz ht xe xt ye yt xy ok

end Packing.Ports

namespace Packing

/-- The internal triples and external blocks are each pairwise disjoint.
Each triangle receives three distinct colours. The same colouring
separates every external pair and repeats a colour in every external triple. -/
theorem port_coloring {V : Type} {T E : Finset (Finset V)}
    (td : (↑T : Set (Finset V)).PairwiseDisjoint id)
    (ts : ∀ t ∈ T, t.card = 3)
    (ed : (↑E : Set (Finset V)).PairwiseDisjoint id)
    (es : ∀ e ∈ E, e.card = 2 ∨ e.card = 3)
    (diff : ∀ e ∈ E, e ∉ T) :
    ∃ c : V → Fin 3, (∀ t ∈ T, Set.InjOn c ↑t) ∧
      (∀ e ∈ E, e.card = 2 → Set.InjOn c ↑e) ∧
      (∀ e ∈ E, e.card = 3 → ¬ Set.InjOn c ↑e) :=
  Ports.solve ⟨td, ts, ed, es, diff⟩

end Packing
