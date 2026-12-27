import Strings
import Transitions

/-! A closed strip has no external colouring constraints. -/
namespace Packing
variable {V : Type} {G : SimpleGraph V} {T : Finset (Finset V)} {P : Finset (Strip V)}
  {out : V → V} {cs es : V → Color} {s : Strip V}

theorem cycle_coloring (hs : s.closed) (ha : Along G s.l s.cells s.r) (nd : s.nodes.Nodup) :
    ∃ g : V → Color, Sparse s.nodes g ∧
      ∀ f : V → Color, (∀ x ∈ s.nodes, f x = g x) → ∀ x ∈ s.nodes, SquareAt G f x := by
  by_cases hl : 2 ≤ s.cells.length
  · obtain ⟨a,b,n,hn,h⟩ := circular hs.2.2 hl
    obtain ⟨g,sp,_,first,last,paint⟩ := h.realize hn nd (by rintro e; simp [e] at hl)
    refine ⟨g,sp,fun f he => paint G _ _ ha f he ?_ ?_⟩
    · intro x hx
      have e := hs.1.symm.trans hx
      exact (he _ ((right_mem_of_end e).resolve_right (by simp))).trans (last x e)
    · intro x hx
      have e := hs.2.1.symm.trans hx
      exact (he _ ((left_mem_of_end e).resolve_right (by simp))).trans (first x e)
  rcases s with ⟨cells,l,r⟩
  simp only [Strip.closed,Strip.nodes] at hs ha nd hl ⊢
  obtain ⟨rfl,rfl,len⟩ := hs
  match cells with
  | [] => simp at len
  | [.one _] => simp [Cell.nodes] at len
  | [.tri x y z] =>
    have ni : [x,y,z].Nodup := nd
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at ni
    have cycle : Along G (some z) [.one x,.one y,.one z] (some x) := by
      have h : Local G (some z) (.tri x y z) (some x) := ha.1
      clear ha nd len hl
      simp [Along, Local, Cell.left, Cell.right, Cell.nodes, leftEnd] at h ⊢
      obtain ⟨a,b,c,_⟩ := ni
      obtain ⟨u,v,w⟩ := h
      refine ⟨?_,?_,?_⟩
      · intro t
        rw [u]
        grind only
      · intro t
        rw [v]
        grind only
      · intro t
        rw [w]
        grind only
    have ni : [x,y,z].Nodup := nd
    obtain ⟨a,b,n,hn,h⟩ := plain_cycle [x,y,z] (by simp)
    obtain ⟨g,sp,_,first,last,paint⟩ := h.realize hn ni (by simp)
    refine ⟨g,sp,fun f he => paint G _ _ cycle f he ?_ ?_⟩
    · intro v hv
      obtain rfl := Option.some.inj hv
      exact (he _ (show z ∈ [x,y,z] by simp)).trans (last _ rfl)
    · intro v hv
      obtain rfl := Option.some.inj hv
      exact (he _ (show x ∈ [x,y,z] by simp)).trans (first _ rfl)
  | _ :: _ :: _ => simp at hl

theorem Schema.closed_patch (d : Schema G T P out) (hs : s ∈ P) (hc : s.closed) :
    ∃ g, Patch G T out cs es s g := by
  obtain ⟨g,sp,k⟩ := cycle_coloring hc (d.along s hs) (d.nodup s hs)
  have h (x) (hx : Full T x) (ht : Touch s x) : False :=
    d.disj s hs x (by
      rcases ht with l | r
      · exact (right_mem_of_end (hc.1.symm.trans l)).resolve_right (by simp)
      · exact (left_mem_of_end (hc.2.1.symm.trans r)).resolve_right (by simp)) hx
  exact ⟨g,fun f he _ => k f he,sp,fun x hx ht => (h x hx ht).elim,
    fun x hx ht => (h x hx ht).elim,fun x _ hx _ j => (h x hx j.left).elim,
    fun x _ hx _ j => (h x hx j.left).elim⟩

end Packing

/-! Conditions for joining an open strip to the chosen junction colours. -/
namespace Packing
variable {V : Type} {G : SimpleGraph V} {T : Finset (Finset V)} {P : Finset (Strip V)}
  {out : V → V} {c e : V → Color} {s : Strip V} {x y : V}

theorem Ordinary.self (h : Ordinary T c x) (hx : Full T x) : c x ≠ 4 := by
  obtain ⟨t, ht, hm⟩ := hx
  exact h t ht hm x hm

theorem Plan.clear {R : V → V → ℕ → Prop} (p : Plan T R c e) (hx : Full T x) :
    e x ≠ c x := by
  obtain ⟨t, ht, hm⟩ := hx
  exact p.avoid t ht x hm x hm

theorem Plan.special {R : V → V → ℕ → Prop} (p : Plan T R c e) (h : e x = 4) :
    Ordinary T c x := fun t ht hm z hz h' => p.avoid t ht x hm z hz (h.trans h'.symm)

namespace Schema
variable (D : Schema G T P out) (hs : s ∈ P) (o : s.openEnds T)
include D hs o

theorem from_flow {a b u v : Color} {n : ℕ} (f : Flow s.cells a b u v n)
    (hn : n ≤ 1)
    (hl : ∀ x, s.l = some x → a = c x ∧ b = e x)
    (hr : ∀ y, s.r = some y → v = c y ∧ u = e y)
    (safe : 0 < n → ∀ x, Touch s x → Ordinary T c x)
    (same : ∀ x y, Joins s x y → e x = e y → Ordinary T c x)
    (far : ∀ x y, s.l = some x → s.r = some y → c x = 4 → c y = 4 →
      ¬ G.Adj (out x) (out y)) :
    ∃ g, Patch G T out c e s g := by
  obtain ⟨g,sp,pos,first,last,paint⟩ := f.realize hn (D.nodup s hs) (D.nonempty s hs)
  have ends (x) (hx : Full T x) (ht : Touch s x) : g (out x) = e x := by
    rcases ht with h|h
    · exact (first _ (D.left_out hs hx h)).trans (hl x h).2
    · exact (last _ (D.right_out hs hx h)).trans (hr x h).2
  refine ⟨g,?_,sp,ends,fun x _ ht z hz eq => safe (pos _ hz eq) x ht,?_,?_⟩
  · intro F h co
    exact paint G _ _ (D.along s hs) F h
      (fun x hx => (co _ (o.1 _ hx)).trans (hl _ hx).1.symm)
      (fun x hx => (co _ (o.2.1 _ hx)).trans (hr _ hx).1.symm)
  · intro x y hx hy j eq
    apply same x y j
    rw [← ends x hx j.left, ← ends y hy j.symm.left, eq]
  · intro x y _ _ j cx cy edge
    rcases j with ⟨l,r⟩|⟨l,r⟩
    · exact far x y l r cx cy edge
    · exact far y x l r cy cx edge.symm

theorem regular_patch (p : Plan T (Links T P) c e)
    (len : s.l = none ∨ s.r = none ∨ 3 < s.nodes.length) :
    ∃ g, Patch G T out c e s g := by
  have normal (x) (ht : Touch s x) : Ordinary T c x ∧ e x = 3 ∧ c x < 3 := by
    have hx := o.full ht
    obtain ⟨h,k⟩ := p.loose x hx (D.no_link hs hx ht len)
    have h₁ := h.self hx
    have h₂ := p.clear hx
    refine ⟨h,k,?_⟩
    simp only [Color] at h₁ h₂ k ⊢
    omega
  have useFlow {a b u v : Color} {n : ℕ} (f : Flow s.cells a b u v n) (hn : n ≤ 1)
      (hl : ∀ x, s.l = some x → a = c x ∧ b = e x)
      (hr : ∀ y, s.r = some y → v = c y ∧ u = e y) :=
    D.from_flow hs o f hn hl hr (fun _ x ht => (normal x ht).1)
      (fun x _ j _ => (normal x j.left).1)
      (fun x _ h _ eq => ((normal x (.inl h)).1.self (o.1 x h) eq).elim)
  cases l : s.l with
  | none =>
    cases r : s.r with
    | none =>
      obtain ⟨u,v,_,_,_,f⟩ := Chains.advance s.cells (a := 0) (b := 1)
        (by decide) (by decide) (by decide)
      exact useFlow f (by decide) (by simp [l]) (by simp [r])
    | some y =>
      obtain ⟨_,ey,cy⟩ := normal y (.inr r)
      obtain ⟨u,v,_,_,_,f⟩ := Chains.advance (revCells s.cells)
        ((normal y (.inr r)).1.self (o.2.1 y r)) (b := 3) (by decide) cy.ne
      have h := f.rev
      rw [revCells_revCells] at h
      exact useFlow h (by decide) (by simp [l]) (by simp [r,ey])
  | some x =>
    obtain ⟨_,ex,cx⟩ := normal x (.inl l)
    cases r : s.r with
    | none =>
      obtain ⟨u,v,_,_,_,f⟩ := Chains.advance s.cells
        ((normal x (.inl l)).1.self (o.1 x l)) (b := 3) (by decide) cx.ne
      exact useFlow f (by decide) (by simp [l,ex]) (by simp [r])
    | some y =>
      obtain ⟨_,ey,cy⟩ := normal y (.inr r)
      have sz : 3 < s.nodes.length := by simpa [l,r] using len
      obtain ⟨n,hn,f⟩ := linear (o.2.2.2.1 (by simp [l])) (o.2.2.2.2 (by simp [r])) sz cx cy
      exact useFlow f hn (by simp [l,ex]) (by simp [r,ey])

end Schema
end Packing

/-! The remaining cases are strips with one, two or three internal vertices. -/
namespace Packing
variable {V : Type} {G : SimpleGraph V} {T : Finset (Finset V)} {P : Finset (Strip V)}
  {out : V → V} {c e : V → Color} {s : Strip V} {x y : V}

private theorem shapes (o : s.openEnds T) (l : s.l = some x) (len : s.nodes.length ≤ 3) :
    (∃ a, s.cells = [.one a]) ∨ (∃ a b, s.cells = [.one a,.one b]) ∨
    (∃ a b m, s.cells = [.one a,.one b,.one m]) := by
  obtain ⟨a,t,h⟩ := o.2.2.2.1 (by simp [l])
  unfold Strip.nodes at len
  rcases Chains.classify a t with ⟨u,e⟩ | ⟨A,B,u,v,w,z,e⟩
  · rw [h,e,flat_plain] at len
    have ne : u ≠ [] := by rintro rfl; contradiction
    rw [h,e]
    match u with
    | [] => contradiction
    | [a] => exact .inl ⟨a,rfl⟩
    | [a,b] => exact .inr (.inl ⟨a,b,rfl⟩)
    | [a,b,m] => exact .inr (.inr ⟨a,b,m,rfl⟩)
    | _ :: _ :: _ :: _ :: _ => simp at len; omega
  · rw [h,e] at len
    simp [Cell.nodes] at len
    omega

private theorem endpoint_rule (l : s.l = some x) (r : s.r = some y)
    (h : Ordinary T c x ∧ Ordinary T c y) : ∀ z, Touch s z → Ordinary T c z := by
  intro z hz
  simp only [Touch,l,r,Option.some.injEq] at hz
  rcases hz with rfl|rfl
  · exact h.1
  · exact h.2

private theorem distinct_rule (l : s.l = some x) (r : s.r = some y)
    (ne : e x ≠ e y) : ∀ i j, Joins s i j → e i = e j → Ordinary T c i := by
  intro i j h eq
  simp only [Joins,l,r,Option.some.injEq] at h
  grind

private theorem paid (p : Plan T (Links T P) c e) (l : s.l = some x) (r : s.r = some y)
    (h : e x = 4 → Ordinary T c y) (k : e y = 4 → Ordinary T c x) :
    0 < fee (e x) + fee (e y) → ∀ z, Touch s z → Ordinary T c z := by
  intro pay
  apply endpoint_rule l r
  by_cases u : e x = 4
  · exact ⟨p.special u,h u⟩
  by_cases v : e y = 4
  · exact ⟨k v,p.special v⟩
  simp [fee,u,v] at pay

private theorem budget (ne : e x ≠ e y) : fee (e x) + fee (e y) ≤ 1 := by
  unfold fee
  split_ifs <;> grind

namespace Schema
variable (D : Schema G T P out) (hs : s ∈ P) (o : s.openEnds T)
  (p : Plan T (Links T P) c e) (l : s.l = some x) (r : s.r = some y)
include D hs o p l r

theorem short_one {a : V} (h : s.cells = [.one a]) : ∃ g, Patch G T out c e s g := by
  have j : Links T P x y 1 := ⟨s,hs,o,.inl ⟨l,r⟩,by simp [Strip.nodes,h,Cell.nodes],by decide⟩
  obtain ⟨ox,_,eq,ne⟩ := p.one _ _ j
  have oy := (p.one _ _ (D.short.1 _ _ _ j)).1
  have t : Trip (c x) (e x) (c y) :=
    ⟨(p.clear (o.1 x l)).symm, eq ▸ p.clear (o.2.1 y r), ne⟩
  have f : Flow s.cells (c x) (e x) (e x) (c y) (fee (e x)) := h ▸ Flow.atom a t
  have g := endpoint_rule (c := c) l r ⟨ox,oy⟩
  apply D.from_flow hs o f (by unfold fee; split <;> decide)
    (by simp [l]) (by simp [r,eq]) (fun _ => g) (fun i _ j _ => g i j.left)
  exact fun i _ hi _ eq => ((g _ (.inl hi)).self (o.1 i hi) eq).elim

theorem short_two {a b : V} (h : s.cells = [.one a,.one b]) :
    ∃ g, Patch G T out c e s g := by
  have j : Links T P x y 2 := ⟨s,hs,o,.inl ⟨l,r⟩,by simp [Strip.nodes,h,Cell.nodes],by decide⟩
  obtain ⟨ne,ey,sy,far⟩ := p.two _ _ j
  obtain ⟨_,ex,sx,_⟩ := p.two _ _ (D.short.1 _ _ _ j)
  have t : Trip (c x) (e x) (e y) := ⟨(p.clear (o.1 x l)).symm,ne,ex.symm⟩
  have k : Trip (e x) (e y) (c y) := ⟨ne,p.clear (o.2.1 y r),ey⟩
  have f : Flow s.cells (c x) (e x) (e y) (c y) (fee (e x) + fee (e y)) := by
    rw [h]
    exact .one t (Flow.atom b k)
  apply D.from_flow hs o f (budget ne) (by simp [l]) (by simp [r])
    (paid p l r sy sx) (distinct_rule l r ne)
  intro u v lu rv cu cv
  obtain rfl := Option.some.inj (l.symm.trans lu)
  obtain rfl := Option.some.inj (r.symm.trans rv)
  exact (far cu cv).elim

theorem short_three {a b q : V} (h : s.cells = [.one a,.one b,.one q]) :
    ∃ g, Patch G T out c e s g := by
  have j : Links T P x y 3 := ⟨s,hs,o,.inl ⟨l,r⟩,by simp [Strip.nodes,h,Cell.nodes],by decide⟩
  obtain ⟨ne,sy,m,hm,mx,my,mc,md⟩ := p.three _ _ j
  have sx := (p.three _ _ (D.short.1 _ _ _ j)).2.1
  have t : Trip (c x) (e x) m := ⟨(p.clear (o.1 x l)).symm,mx.symm,mc.symm⟩
  have k : Trip m (e y) (c y) := ⟨my,p.clear (o.2.1 y r),md⟩
  have f : Flow s.cells (c x) (e x) (e y) (c y) (fee (e x) + fee (e y)) := by
    rw [h]
    have mid : Trip (e x) m (e y) := ⟨mx.symm,my,ne⟩
    simpa [fee,hm] using Flow.one (x := a) t (Flow.one (x := b) mid (Flow.atom q k))
  apply D.from_flow hs o f (budget ne) (by simp [l]) (by simp [r])
    (paid p l r sy sx) (distinct_rule l r ne)
  intro u v lu rv _ _
  have xu := o.1 _ lu
  have yv := o.2.1 _ rv
  have ax := D.left_out hs xu lu
  have qy := D.right_out hs yv rv
  have a₁ := D.along _ hs
  have nd := D.nodup _ hs
  rw [h] at ax qy a₁
  have oa : a = out u := Option.some.inj ax
  have oq : q = out v := Option.some.inj qy
  rw [← oa, ← oq]
  intro ad
  have step := (a₁.1 a (by simp [Cell.nodes]) q).mp ad
  have qn := D.disj _ hs q (by simp [Strip.nodes,h,Cell.nodes])
  simp [Strip.nodes,h,Cell.nodes] at nd
  simp [Cell.nodes,Cell.left,Cell.right,leftEnd,lu] at step
  grind only

theorem short_patch (len : s.nodes.length ≤ 3) : ∃ g, Patch G T out c e s g := by
  rcases shapes o l len with ⟨_,f⟩ | ⟨_,_,f⟩ | ⟨_,_,_,f⟩
  · exact D.short_one hs o p l r f
  · exact D.short_two hs o p l r f
  · exact D.short_three hs o p l r f

end Schema
end Packing
