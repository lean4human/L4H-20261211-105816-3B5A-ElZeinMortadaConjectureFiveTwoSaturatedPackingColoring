import Ports
import Skeleton
import Mathlib.Data.Finset.Max

/-! Record each opposite port and the number of intermediate vertices.
Length zero indicates the absence of a short chain. -/
namespace Packing.Hubs
open Finset
variable {V : Type} {T : Finset (Finset V)} {R : V → V → ℕ → Prop}

structure Frame (T : Finset (Finset V)) (R : V → V → ℕ → Prop) where
  td : (↑T : Set (Finset V)).PairwiseDisjoint id
  ts : ∀ t ∈ T, t.card = 3
  short : Short T R
  p : V → V
  k : V → ℕ
  lookup : ∀ x y n, R x y n → p x = y ∧ k x = n
  edge : ∀ x, k x ≠ 0 → R x (p x) (k x)

theorem frames (td : (↑T : Set (Finset V)).PairwiseDisjoint id)
    (ts : ∀ t ∈ T, t.card = 3) (h : Short T R) : Nonempty (Frame T R) := by
  classical
  have pick (x : V) : ∃ y n, (∀ z j, R x z j → y = z ∧ n = j) ∧ (n ≠ 0 → R x y n) := by
    by_cases ex : ∃ y n, R x y n
    · obtain ⟨y, n, hy⟩ := ex
      exact ⟨y, n, fun z j => h.2.2 x y n z j hy, fun _ => hy⟩
    · exact ⟨x, 0, fun z j hz => (ex ⟨z, j, hz⟩).elim, fun h0 => (h0 rfl).elim⟩
  choose p k hp using pick
  exact ⟨⟨td, ts, h, p, k, fun x => (hp x).1, fun x => (hp x).2⟩⟩

variable (f : Frame T R) {x y : V} {n : ℕ}

def Frame.deep (x : V) : Prop := f.k x = 2 ∨ f.k x = 3

theorem Frame.back (edge : R x y n) : f.p y = x ∧ f.k y = n :=
  f.lookup _ _ _ (f.short.1 _ _ _ edge)

theorem Frame.flip (pos : f.k x ≠ 0) : f.p (f.p x) = x ∧ f.k (f.p x) = f.k x :=
  f.back (f.edge _ pos)

theorem Frame.not_self (pos : f.k x ≠ 0) : x ≠ f.p x :=
  (f.short.2.1 _ _ _ (f.edge _ pos)).2.1

theorem Frame.opp (pos : f.k x ≠ 0) : Full T (f.p x) :=
  (f.short.2.1 _ _ _ (f.short.1 _ _ _ (f.edge _ pos))).1

theorem Frame.cover (pos : f.k x ≠ 0) : Full T x :=
  (f.short.2.1 _ _ _ (f.edge _ pos)).1

theorem Frame.deep_pos (d : f.deep x) : f.k x ≠ 0 := by
  unfold deep at d
  omega

theorem Frame.deep_other (d : f.deep x) : f.deep (f.p x) := by
  unfold deep
  rw [(f.flip (f.deep_pos d)).2]
  exact d

theorem Frame.inj {s : Finset V} (d : ∀ x ∈ s, f.deep x) : Set.InjOn f.p ↑s := by
  intro a ha b hb eq
  exact (f.flip (f.deep_pos (d _ ha))).1.symm.trans
    ((congrArg f.p eq).trans (f.flip (f.deep_pos (d _ hb))).1)

/-- The selected triangles face only chains of lengths two and three.
No two different selected triangles are neighbours. -/
structure Eligible (B : Finset (Finset V)) : Prop where
  sub : B ⊆ T
  deep : ∀ t ∈ B, ∀ x ∈ t, f.deep x
  sep : ∀ t ∈ B, ∀ x ∈ t, ∀ u ∈ B, f.p x ∈ u → t = u

def Frame.internal (B : Finset (Finset V)) (x : V) : Prop :=
  f.deep x ∧ ¬ Full B x ∧ ¬ Full B (f.p x)

structure Chosen (B : Finset (Finset V)) : Prop extends Eligible f B where
  spare : ∀ t ∈ T, ∃ x ∈ t, ¬ f.internal B x

/-- A maximal choice leaves at most two ports per triangle for chains
of length two or three between unselected triangles. -/
theorem chooseB : ∃ B, Chosen f B := by
  classical
  let S := T.powerset.filter (Eligible f)
  have empty : ∅ ∈ S := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), ?_⟩
    exact ⟨empty_subset _, by simp, by simp⟩
  obtain ⟨B, hb, maximal⟩ := exists_max_image S Finset.card ⟨_, empty⟩
  have b := (mem_filter.mp hb).2
  refine ⟨B, b, ?_⟩
  intro t ht
  by_contra! all
  have out : t ∉ B := by
    obtain ⟨x, xt⟩ := card_pos.mp (show 0 < t.card by rw [f.ts _ ht]; decide)
    exact fun tb => (all x xt).2.1 ⟨t, tb, xt⟩
  have ext : Eligible f (insert t B) := by
    refine ⟨insert_subset ht b.sub, ?_, ?_⟩
    · intro u hu x xu
      rcases mem_insert.mp hu with rfl | hu
      · exact (all _ xu).1
      · exact b.deep _ hu _ xu
    · intro u hu x xu v hv yv
      rcases mem_insert.mp hu with eq | hu'
      · subst u
        rcases mem_insert.mp hv with eq | hv'
        · exact eq.symm
        · exact ((all _ xu).2.2 ⟨_, hv', yv⟩).elim
      · rcases mem_insert.mp hv with eq | hv'
        · subst v
          have flip := (f.flip (f.deep_pos (b.deep _ hu' _ xu))).1
          exact ((all _ yv).2.2 ⟨_, hu', flip.symm ▸ xu⟩).elim
        · exact b.sep _ hu' _ xu _ hv' yv
  have le := maximal _ (mem_filter.mpr ⟨mem_powerset.mpr ext.sub, ext⟩)
  rw [card_insert_of_notMem out] at le
  omega

variable {f} {B : Finset (Finset V)} {t : Finset V}

theorem Chosen.out (b : Chosen f B) (ht : t ∈ B) (xt : x ∈ t)
    (notin : f.p x ∉ t) : ¬ Full B (f.p x) := by
  rintro ⟨u, hu, yu⟩
  exact notin ((b.sep _ ht _ xt _ hu yu).symm ▸ yu)

theorem Chosen.mem (b : Chosen f B) (ht : t ∈ T) (xt : x ∈ t) (xb : Full B x) :
    t ∈ B := by
  obtain ⟨u, hu, xu⟩ := xb
  exact (Ports.same_block f.td (b.sub hu) ht xu xt) ▸ hu

theorem Chosen.deep_at (b : Chosen f B) (xb : Full B x) : f.deep x := by
  obtain ⟨u, hu, xu⟩ := xb
  exact b.deep _ hu _ xu

end Packing.Hubs

/-! Orient the chains of length two and three between unselected
triangles so that each triangle receives at most one. -/

namespace Packing.Hubs
open Finset
variable {V : Type} {T B : Finset (Finset V)} {R : V → V → ℕ → Prop} {f : Frame T R}
  {x y : V} {e : Finset V}

theorem Frame.other_internal (a : f.internal B x) : f.internal B (f.p x) := by
  refine ⟨f.deep_other a.1, a.2.2, ?_⟩
  rw [(f.flip (f.deep_pos a.1)).1]
  exact a.2.1

variable [DecidableEq V]

theorem Frame.pair_eq (a : f.k x ≠ 0) (yx : y ∈ ({x, f.p x} : Finset V)) :
    ({x, f.p x} : Finset V) = {y, f.p y} := by
  rcases mem_insert.mp yx with eq | eq
  · rw [eq]
  · rw [mem_singleton.mp eq, (f.flip a).1, pair_comm]

structure Heads (f : Frame T R) (B : Finset (Finset V)) (M : Finset V) : Prop where
  domain : ∀ x ∈ M, f.internal B x
  exact_one : ∀ x, f.internal B x → (x ∈ M ↔ f.p x ∉ M)
  atMost : ∀ t ∈ T, ∀ x ∈ t, ∀ y ∈ t, x ∈ M → y ∈ M → x = y

/-- The matching assigns each chain a triangle containing one of its
two ports. A returning chain also uses exactly one triangle. -/
theorem orient [Fintype V] (b : Chosen f B) : ∃ M, Heads f B M := by
  classical
  let A := univ.filter (f.internal B)
  let E := A.image (fun x => ({x, f.p x} : Finset V))
  have endpoints {e : Finset V} (he : e ∈ E) {x : V} (xe : x ∈ e) :
      f.internal B x ∧ e = {x, f.p x} := by
    obtain ⟨y, hy, rfl⟩ := mem_image.mp he
    have ay := (mem_filter.mp hy).2
    refine ⟨?_, Frame.pair_eq (f.deep_pos ay.1) xe⟩
    rcases mem_insert.mp xe with rfl | eq
    · exact ay
    · rw [mem_singleton.mp eq]
      exact Frame.other_internal ay
  have has {x : V} (ax : f.internal B x) : ({x, f.p x} : Finset V) ∈ E :=
    mem_image.mpr ⟨x, mem_filter.mpr ⟨mem_univ _, ax⟩, rfl⟩
  let L (e : E) := T.filter (fun t => ¬ Disjoint e.val t)
  have hall (S : Finset E) : S.card ≤ (S.biUnion L).card := by
    have sep : (↑S : Set E).PairwiseDisjoint (fun e => e.val) := by
      intro e _ g _ diff
      apply disjoint_left.mpr
      intro x xe xg
      exact diff (Subtype.ext ((endpoints e.property xe).2.trans
        (endpoints g.property xg).2.symm))
    have pair (e : E) : e.val.card = 2 := by
      obtain ⟨x, hx, eq⟩ := mem_image.mp e.property
      have ax := (mem_filter.mp hx).2
      rw [← eq, card_pair (f.not_self (f.deep_pos ax.1))]
    let J := S.biUnion L
    let active (t : Finset V) := t.filter (f.internal B)
    have sub : S.biUnion (fun e => e.val) ⊆ J.biUnion active := by
      intro x hx
      obtain ⟨e, he, xe⟩ := mem_biUnion.mp hx
      have ax := (endpoints e.property xe).1
      obtain ⟨t, ht, xt⟩ := f.cover (f.deep_pos ax.1)
      have tl : t ∈ L e := mem_filter.mpr ⟨ht, not_disjoint_iff.mpr ⟨x, xe, xt⟩⟩
      exact mem_biUnion.mpr ⟨t, mem_biUnion.mpr ⟨e, he, tl⟩, mem_filter.mpr ⟨xt, ax⟩⟩
    have cap : ∀ t ∈ J, (active t).card ≤ 2 := by
      intro t tj
      obtain ⟨_, _, tl⟩ := mem_biUnion.mp tj
      have ht := (mem_filter.mp tl).1
      obtain ⟨x, xt, notAct⟩ := b.spare _ ht
      have le : active t ⊆ t.erase x := by
        intro y hy
        obtain ⟨yt, ay⟩ := mem_filter.mp hy
        exact mem_erase.mpr ⟨fun eq => notAct (eq ▸ ay), yt⟩
      exact (card_le_card le).trans (by rw [card_erase_of_mem xt, f.ts _ ht])
    have le := (card_le_card sub).trans (card_biUnion_le.trans (sum_le_sum cap))
    rw [card_biUnion sep] at le
    simp only [pair, sum_const, nsmul_eq_mul, Nat.cast_id] at le
    change S.card ≤ J.card
    omega
  obtain ⟨r, ri, rh⟩ := (all_card_le_biUnion_card_iff_existsInjective' L).mp hall
  have pick (e : E) : ∃ x ∈ e.val, x ∈ r e :=
    not_disjoint_iff.mp (mem_filter.mp (rh e)).2
  choose q qh using pick
  let M := univ.image q
  have only (e : E) {x : V} (xe : x ∈ e.val) (xm : x ∈ M) : q e = x := by
    obtain ⟨g, _, rfl⟩ := mem_image.mp xm
    have eq : e = g := Subtype.ext ((endpoints e.property xe).2.trans
      (endpoints g.property (qh g).1).2.symm)
    rw [eq]
  refine ⟨M, ?_, ?_, ?_⟩
  · intro x xm
    obtain ⟨e, _, rfl⟩ := mem_image.mp xm
    exact (endpoints e.property (qh e).1).1
  · intro x ax
    let e : E := ⟨_, has ax⟩
    constructor
    · intro xm ym
      exact f.not_self (f.deep_pos ax.1) ((only e (by simp [e]) xm).symm.trans
        (only e (by simp [e]) ym))
    · intro ym
      have qm : q e ∈ M := mem_image_of_mem _ (mem_univ _)
      rcases mem_insert.mp (qh e).1 with eq | eq
      · exact eq ▸ qm
      · exact (ym ((mem_singleton.mp eq) ▸ qm)).elim
  · intro t ht x xt y yt xm ym
    obtain ⟨e, _, rfl⟩ := mem_image.mp xm
    obtain ⟨g, _, rfl⟩ := mem_image.mp ym
    have eq := Ports.same_block f.td (mem_filter.mp (rh e)).1 ht (qh e).2 xt
    have eq' := Ports.same_block f.td (mem_filter.mp (rh g)).1 ht (qh g).2 yt
    exact congrArg q (ri (eq.trans eq'.symm))

end Packing.Hubs

/-! First give ordinary colours to the unselected triangles. The
non-rainbow constraints keep a missing colour available for a selected
triangle incident with three chains of length two. -/
namespace Packing.Hubs
open Finset
variable {V : Type} [DecidableEq V] {T B : Finset (Finset V)} {R : V → V → ℕ → Prop}
  {f : Frame T R} {t : Finset V} {x : V}

structure Initial (f : Frame T R) (B : Finset (Finset V)) (a : V → Fin 3) : Prop where
  proper : ∀ t ∈ T, Set.InjOn a ↑t
  one : ∀ x, f.k x = 1 → a x ≠ a (f.p x)
  nonrainbow : ∀ t ∈ B, (∀ x ∈ t, f.k x = 2) → t.image f.p ∉ T →
    ¬ Set.InjOn a ↑(t.image f.p)

private def Request (f : Frame T R) (B : Finset (Finset V)) (e : Finset V) : Prop :=
  (∃ x, f.k x = 1 ∧ e = {x, f.p x}) ∨
  (∃ t ∈ B, (∀ x ∈ t, f.k x = 2) ∧ t.image f.p ∉ T ∧ e = t.image f.p)

theorem initial (b : Chosen f B) : ∃ a, Initial f B a := by
  classical
  let E := (T.biUnion id).powerset.filter (Request f B)
  have mem {e : Finset V} : e ∈ E ↔ Request f B e := by
    refine ⟨fun he => (mem_filter.mp he).2, fun req => mem_filter.mpr ⟨?_, req⟩⟩
    apply mem_powerset.mpr
    intro x xe
    apply mem_biUnion.mpr
    rcases req with ⟨y, ky, rfl⟩ | ⟨t, ht, _, _, rfl⟩
    · have pos : f.k y ≠ 0 := by omega
      rcases mem_insert.mp xe with rfl | eq
      · exact f.cover pos
      · rw [mem_singleton.mp eq]
        exact f.opp pos
    · obtain ⟨y, yt, rfl⟩ := mem_image.mp xe
      exact f.opp (f.deep_pos (b.deep _ ht _ yt))
  have sizes (e : Finset V) (he : e ∈ E) : e.card = 2 ∨ e.card = 3 := by
    rcases mem.mp he with ⟨x, kx, rfl⟩ | ⟨t, ht, _, _, rfl⟩
    · exact .inl (card_pair (f.not_self (by omega)))
    · exact .inr ((card_image_iff.mpr (f.inj (b.deep _ ht))).trans (f.ts _ (b.sub ht)))
  have diff (e : Finset V) (he : e ∈ E) : e ∉ T := by
    rcases mem.mp he with ⟨x, kx, rfl⟩ | ⟨_, _, _, ne, rfl⟩
    · intro ht
      have sz := f.ts _ ht
      rw [card_pair (f.not_self (by omega))] at sz
      omega
    · exact ne
  have info {x : V} {e : Finset V} (he : e ∈ E) (xe : x ∈ e) :
      (f.k x = 1 ∧ e = {x, f.p x}) ∨
      (f.k x = 2 ∧ ∃ t ∈ T, f.p x ∈ t ∧ e = t.image f.p) := by
    rcases mem.mp he with ⟨y, ky, rfl⟩ | ⟨t, ht, kt, _, rfl⟩
    · have pos : f.k y ≠ 0 := by omega
      refine .inl ⟨?_, Frame.pair_eq pos xe⟩
      rcases mem_insert.mp xe with rfl | eq
      · exact ky
      · rw [mem_singleton.mp eq, (f.flip pos).2, ky]
    · obtain ⟨y, yt, rfl⟩ := mem_image.mp xe
      have flip := f.flip (f.deep_pos (b.deep _ ht _ yt))
      exact .inr ⟨flip.2.trans (kt _ yt), t, b.sub ht, flip.1.symm ▸ yt, rfl⟩
  have ed : (↑E : Set (Finset V)).PairwiseDisjoint id := by
    intro e he g hg ne
    apply disjoint_left.mpr
    intro x xe xg
    rcases info he xe with ⟨ke, ee⟩ | ⟨ke, t, ht, xt, ee⟩
    · rcases info hg xg with ⟨kg, eg⟩ | ⟨kg, _⟩
      · exact ne (ee.trans eg.symm)
      · omega
    · rcases info hg xg with ⟨kg, _⟩ | ⟨kg, u, hu, xu, eg⟩
      · omega
      · have eq := Ports.same_block f.td ht hu xt xu
        subst u
        exact ne (ee.trans eg.symm)
  obtain ⟨a, pa, pairs, triples⟩ := port_coloring f.td f.ts ed sizes diff
  refine ⟨a, pa, ?_, ?_⟩
  · intro x kx
    have ne := f.not_self (x := x) (by omega)
    have he : ({x, f.p x} : Finset V) ∈ E := mem.mpr (.inl ⟨x, kx, rfl⟩)
    exact fun eq => ne (pairs _ he (card_pair ne) (by simp) (by simp) eq)
  · intro t ht kt diff'
    have he : t.image f.p ∈ E := mem.mpr (.inr ⟨t, ht, kt, diff', rfl⟩)
    exact triples _ he ((card_image_iff.mpr (f.inj (b.deep _ ht))).trans (f.ts _ (b.sub ht)))

end Packing.Hubs

/-! A triangle outside B normally receives the colours zero, one and two.
The only exception is a pair of triangles joined by three chains of length
two. On its unselected side, change colour two to four. -/
namespace Packing.Hubs
open Finset
variable {V : Type} [DecidableEq V] {T B : Finset (Finset V)} {R : V → V → ℕ → Prop}
  {f : Frame T R} {t : Finset V} {x y : V} {a : V → Fin 3}

def inc (j : Fin 3) : Fin 5 := ⟨j.val, by omega⟩

def patch (j : Fin 3) : Fin 5 := if j = 2 then 4 else inc j

theorem inc_lt (j : Fin 3) : inc j < 3 := by
  exact j.isLt

theorem inc_inj : Function.Injective inc := by
  intro j k eq
  exact Fin.ext (congrArg (fun i : Fin 5 => i.val) eq)

theorem patch_inj : Function.Injective patch := by
  intro j k eq
  unfold patch at eq
  have hj := inc_lt j
  have hk := inc_lt k
  split at eq <;> split at eq
  · exact by omega
  · omega
  · omega
  · exact inc_inj eq

def Parallel (f : Frame T R) (t : Finset V) : Prop :=
  (∀ x ∈ t, f.k x = 2) ∧ (∀ x ∈ t, f.p x ∉ t) ∧ t.image f.p ∈ T

def Special (f : Frame T R) (B : Finset (Finset V)) (x : V) : Prop :=
  ∃ t ∈ B, Parallel f t ∧ x ∈ t.image f.p

noncomputable def ac (f : Frame T R) (B : Finset (Finset V)) (a : V → Fin 3)
    (x : V) : Fin 5 := by
  classical
  exact if Special f B x then patch (a x) else inc (a x)

theorem ac_normal (a : V → Fin 3) (out : ¬ Special f B x) :
    ac f B a x = inc (a x) := by
  classical
  simp [ac, out]

theorem ac_patch (a : V → Fin 3) (sp : Special f B x) :
    ac f B a x = patch (a x) := by
  classical
  simp [ac, sp]

theorem ac_ne_three (f : Frame T R) (B : Finset (Finset V)) (a : V → Fin 3) (x : V) :
    ac f B a x ≠ 3 := by
  classical
  have bound := inc_lt (a x)
  unfold ac patch
  split
  · split <;> omega
  · omega

theorem Special.location (sp : Special f B x) : f.k x = 2 ∧ Full B (f.p x) := by
  obtain ⟨t, ht, par, xp⟩ := sp
  obtain ⟨y, yt, rfl⟩ := mem_image.mp xp
  have ky := par.1 y yt
  obtain ⟨eq, k⟩ := f.flip (x := y) (by omega)
  exact ⟨k.trans ky, t, ht, eq.symm ▸ yt⟩

theorem Special.spread (sp : Special f B x) (ht : t ∈ T) (xt : x ∈ t) (yt : y ∈ t) :
    Special f B y := by
  obtain ⟨u, hu, par, xu⟩ := sp
  have eq := Ports.same_block f.td ht par.2.2 xt xu
  exact ⟨u, hu, par, eq ▸ yt⟩

theorem Chosen.mate_special (b : Chosen f B) (ht : t ∈ B) (xt : x ∈ t) :
    Special f B (f.p x) ↔ Parallel f t := by
  refine ⟨?_, fun par => ⟨t, ht, par, mem_image_of_mem _ xt⟩⟩
  rintro ⟨u, hu, par, xu⟩
  obtain ⟨y, yu, eq⟩ := mem_image.mp xu
  have yx := (f.flip (f.deep_pos (b.deep _ hu _ yu))).1.symm.trans
    ((congrArg f.p eq).trans (f.flip (f.deep_pos (b.deep _ ht _ xt))).1)
  subst y
  exact Ports.same_block f.td (b.sub hu) (b.sub ht) yu xt ▸ par

theorem Initial.ac_inj (base : Initial f B a) (ht : t ∈ T) : Set.InjOn (ac f B a) ↑t := by
  intro x xt y yt eq
  apply base.proper _ ht xt yt
  by_cases sp : Special f B x
  · rw [ac_patch a sp, ac_patch a (sp.spread ht xt yt)] at eq
    exact patch_inj eq
  · have out : ¬ Special f B y := fun sy => sp (sy.spread ht yt xt)
    rw [ac_normal a sp, ac_normal a out] at eq
    exact inc_inj eq

end Packing.Hubs
