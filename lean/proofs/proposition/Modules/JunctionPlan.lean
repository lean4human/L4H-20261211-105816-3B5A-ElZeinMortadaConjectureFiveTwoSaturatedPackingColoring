import JunctionColors

/-! Glue the local choices at all selected triangles to the ordinary
colours and orientations on the other triangles. -/
namespace Packing.Hubs
open Finset

variable {V : Type} {T B : Finset (Finset V)} {R : V → V → ℕ → Prop}
  {f : Frame T R} {t : Finset V} {A c e g r : V → Fin 5} {i : Fin 3}

theorem Paint.congr (p : Paint f A t c e i) (C : Set.EqOn c g ↑t) (E : Set.EqOn e r ↑t) :
    Paint f A t g r i := by
  refine ⟨p.inj.congr C, ?_, ?_, ?_, ?_⟩
  · intro x xt
    rw [← C xt]
    exact p.palette _ xt
  · intro x xt
    rw [← E xt]
    exact p.outside _ xt
  · intro x xt yt
    rw [← E xt, ← E yt, ← C xt, ← C yt]
    exact p.loop _ xt yt
  · intro x xt out
    rw [← E xt, ← C xt]
    exact p.face _ xt out

variable [DecidableEq V] {a : V → Fin 3} {M : Finset V}

structure Built (f : Frame T R) (B : Finset (Finset V)) (a : V → Fin 3)
    (M : Finset V) (c e : V → Fin 5) : Prop where
  b : Chosen f B
  initial : Initial f B a
  heads : Heads f B M
  off : ∀ x, ¬ Full B x → c x = ac f B a x ∧ e x = if x ∈ M then 4 else 3
  onB : ∀ t ∈ B, ∃ i, Paint f (ac f B a) t c e i

theorem build (b : Chosen f B) (initial : Initial f B a) (heads : Heads f B M) :
    ∃ c e, Built f B a M c e := by
  classical
  have colour (t : B) : ∃ c e i, Paint f (ac f B a) t.val c e i :=
    paint initial b t.property
  choose C E I plans using colour
  let owner {x : V} (h : Full B x) : B := ⟨h.choose, h.choose_spec.1⟩
  let glue (P : B → V → Fin 5) (fallback : V → Fin 5) (x : V) :=
    if h : Full B x then P (owner h) x else fallback x
  have agree (P : B → V → Fin 5) (fallback : V → Fin 5) (t : B) :
      Set.EqOn (P t) (glue P fallback) (↑t.val : Set V) := by
    intro x xt
    have h : Full B x := ⟨_, t.property, xt⟩
    have eq : owner h = t := Subtype.ext
      (Ports.same_block f.td (b.sub h.choose_spec.1) (b.sub t.property) h.choose_spec.2 xt)
    simp [glue, h, eq]
  refine ⟨glue C (ac f B a), glue E (fun x => if x ∈ M then 4 else 3),
    b, initial, heads, ?_, ?_⟩
  · intro x out
    simp [glue, out]
  · intro t ht
    exact ⟨I ⟨t, ht⟩, (plans ⟨t, ht⟩).congr (agree _ _ _) (agree _ _ _)⟩

variable {x y : V} {n : ℕ}

theorem Built.marked (h : Built f B a M c e) (ex : e x = 4) : x ∈ M := by
  by_cases xb : Full B x
  · obtain ⟨t, ht, xt⟩ := xb
    obtain ⟨_, p⟩ := h.onB _ ht
    exact (p.no_four xt ex).elim
  · by_contra xm
    rw [(h.off _ xb).2, ite_eq_right xm] at ex
    contradiction

theorem Built.defaultAt (h : Built f B a M c e) (xb : ¬ Full B x)
    (inactive : ¬ f.internal B x) : e x = 3 := by
  rw [(h.off _ xb).2, ite_eq_right (mt (h.heads.domain _) inactive)]

theorem Built.ordinary (h : Built f B a M c e) (xb : ¬ Full B x)
    (plain : ¬ Special f B x) : Ordinary T c x := by
  intro t ht xt z zt
  have zb : ¬ Full B z := fun hz => xb ⟨_, h.b.mem ht zt hz, xt⟩
  have regular : ¬ Special f B z := fun sz => plain (sz.spread ht zt xt)
  rw [(h.off _ zb).1, ac_normal a regular]
  exact inc_ne_four _

theorem Built.not_deep (h : Built f B a M c e) (shallow : ¬ f.deep x) :
    Ordinary T c x ∧ c x = inc (a x) ∧ e x = 3 := by
  have xb := mt h.b.deep_at shallow
  have plain : ¬ Special f B x := fun sp => shallow (.inl sp.location.1)
  exact ⟨h.ordinary xb plain, (h.off _ xb).1.trans (ac_normal _ plain),
    h.defaultAt xb (fun ax => shallow ax.1)⟩

theorem Built.opposite (h : Built f B a M c e) (edge : R x y n) (ex : e x = 4) :
    Ordinary T c y := by
  have ax := h.heads.domain x (h.marked ex)
  have yb : ¬ Full B y := (f.lookup _ _ _ edge).1 ▸ ax.2.2
  apply h.ordinary yb
  intro sp
  exact ax.2.1 ((f.back edge).1 ▸ sp.location.2)

end Packing.Hubs

/-! A simultaneous plan for the colours on all junctions and their
immediate external neighbours. -/
namespace Packing.Hubs
open Finset
variable {V : Type} [DecidableEq V] {T B : Finset (Finset V)} {R : V → V → ℕ → Prop}
  {f : Frame T R} {a : V → Fin 3} {M : Finset V} {c e : V → Fin 5} {x y : V} {n : ℕ}

theorem Built.internal (h : Built f B a M c e) (ax : f.internal B x) :
    Compatible (f.k x) (c x) (c (f.p x)) (e x) (e (f.p x)) := by
  have ay := Frame.other_internal ax
  have normal (z : V) (az : f.internal B z) : c z ≠ 3 ∧ c z ≠ 4 := by
    rw [(h.off _ az.2.1).1, ac_normal _ (fun sp => az.2.2 sp.location.2)]
    exact ⟨inc_ne_three _, inc_ne_four _⟩
  obtain ⟨x3, x4⟩ := normal x ax
  obtain ⟨y3, y4⟩ := normal _ ay
  rw [(h.off _ ax.2.1).2, (h.off _ ay.2.1).2]
  by_cases xm : x ∈ M
  · rw [ite_eq_left xm, ite_eq_right ((h.heads.exact_one _ ax).mp xm)]
    exact both_normal x3 x4 y4
  · have ym : f.p x ∈ M := by
      by_contra out
      exact xm ((h.heads.exact_one _ ax).mpr out)
    rw [ite_eq_right xm, ite_eq_left ym]
    exact (both_normal y3 y4 x4).swap

theorem Built.selected (h : Built f B a M c e) (xb : Full B x) :
    Compatible (f.k x) (c x) (c (f.p x)) (e x) (e (f.p x)) := by
  obtain ⟨t, ht, xt⟩ := xb
  obtain ⟨_, p⟩ := h.onB _ ht
  have pos := f.deep_pos (h.b.deep _ ht _ xt)
  by_cases yt : f.p x ∈ t
  · exact p.returning xt yt (f.not_self pos)
  · have yb := h.b.out ht xt yt
    have ey := h.defaultAt yb (fun active =>
      active.2.2 ((f.flip pos).1.symm ▸ (show Full B x from ⟨_, ht, xt⟩)))
    obtain ⟨ex, fit⟩ := p.face x xt yt
    rw [ey, ex, (h.off _ yb).1]
    exact fit.compatible

theorem Built.compatible (h : Built f B a M c e) (edge : R x y n)
    (long : n = 2 ∨ n = 3) : Compatible n (c x) (c y) (e x) (e y) := by
  obtain ⟨px, kx⟩ := f.lookup _ _ _ edge
  obtain ⟨py, ky⟩ := f.back edge
  by_cases xb : Full B x
  · simpa only [px, kx] using h.selected xb
  by_cases yb : Full B y
  · simpa only [py, ky] using (h.selected yb).swap
  have ax : f.internal B x := ⟨by rw [Frame.deep, kx]; exact long, xb, px.symm ▸ yb⟩
  simpa only [px, kx] using h.internal ax

theorem Built.plan (h : Built f B a M c e) : Plan T R c e := by
  constructor
  · intro t ht
    by_cases tb : t ∈ B
    · obtain ⟨_, p⟩ := h.onB _ tb
      exact p.inj
    · apply (h.initial.ac_inj ht).congr
      intro x xt
      exact (h.off _ (fun xb => tb (h.b.mem ht xt xb))).1.symm
  · intro t ht x xt y yt
    by_cases tb : t ∈ B
    · obtain ⟨_, p⟩ := h.onB _ tb
      exact p.avoid xt yt
    · have xb : ¬ Full B x := fun hx => tb (h.b.mem ht xt hx)
      have yb : ¬ Full B y := fun hy => tb (h.b.mem ht yt hy)
      by_cases xm : x ∈ M
      · have ax := h.heads.domain _ xm
        have reg := h.ordinary xb (fun sp => ax.2.2 sp.location.2)
        rw [(h.off _ xb).2, ite_eq_left xm]
        exact (reg _ ht xt _ yt).symm
      · rw [(h.off _ xb).2, ite_eq_right xm, (h.off _ yb).1]
        exact (ac_ne_three _ _ _ _).symm
  · intro t ht x xt y yt ex ey
    exact h.heads.atMost t ht x xt y yt (h.marked ex) (h.marked ey)
  · intro x _ loose
    have shallow : ¬ f.deep x := fun d => loose _ _ (f.edge _ (f.deep_pos d))
    exact ⟨(h.not_deep shallow).1, (h.not_deep shallow).2.2⟩
  · intro x y edge
    obtain ⟨px, kx⟩ := f.lookup _ _ _ edge
    have ky := (f.back edge).2
    obtain ⟨ord, cx, ex⟩ := h.not_deep (x := x) (by simp [Frame.deep, kx])
    obtain ⟨_, cy, ey⟩ := h.not_deep (x := y) (by simp [Frame.deep, ky])
    rw [cx, cy, ex, ey]
    exact ⟨ord, by decide, rfl, inc_ne (px ▸ h.initial.one x kx)⟩
  · intro x y edge
    have ok := h.compatible edge (.inl rfl)
    exact ⟨ok.diff, (ok.two rfl).1, h.opposite edge, (ok.two rfl).2.2⟩
  · intro x y edge
    have ok := h.compatible edge (.inr rfl)
    exact ⟨ok.diff, h.opposite edge, ok.three rfl⟩

end Packing.Hubs

namespace Packing
open Hubs

theorem hubs {V : Type} [Fintype V] [DecidableEq V] {T : Finset (Finset V)}
    {R : V → V → ℕ → Prop} (td : (↑T : Set (Finset V)).PairwiseDisjoint id)
    (ts : ∀ t ∈ T, t.card = 3) (h : Short T R) : ∃ c e, Plan T R c e := by
  obtain ⟨f⟩ := frames td ts h
  obtain ⟨B, b⟩ := chooseB f
  obtain ⟨a, base⟩ := initial b
  obtain ⟨M, heads⟩ := orient b
  obtain ⟨c, e, all⟩ := build b base heads
  exact ⟨c, e, all.plan⟩

end Packing
