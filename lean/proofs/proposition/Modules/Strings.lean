import Transitions

/-! Extending the colouring through strings that contain small triangles. -/
namespace Packing
namespace Chains
variable {V : Type} {a b c d : Color} {L : List (Cell V)}

theorem fresh (a b c : Color) : ∃ u : Color, u ≠ 4 ∧ u ≠ a ∧ u ≠ b ∧ u ≠ c := by
  have hc : ({a,b,c,(4 : Color)} : Finset Color).card < (Finset.univ : Finset Color).card := by
    have h := Finset.card_insert_le a {b,c,(4 : Color)}
    have i := Finset.card_insert_le b {c,(4 : Color)}
    have j := Finset.card_insert_le c {(4 : Color)}
    rw [Finset.card_singleton] at j
    rw [Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨u, _, m⟩ := Finset.exists_mem_notMem_of_card_lt_card hc
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at m
  exact ⟨u,m.2.2.2,m.1,m.2.1,m.2.2.1⟩

/-- With one side fixed, keep all colours ordinary up to the next cut. -/
theorem advance (L : List (Cell V)) (ha : a ≠ 4) (hb : b ≠ 4) (ne : a ≠ b) :
    ∃ p q, p ≠ 4 ∧ q ≠ 4 ∧ p ≠ q ∧ Flow L a b p q 0 := by
  induction L generalizing a b with
  | nil => exact ⟨a,b,ha,hb,ne,.nil ..⟩
  | cons v t ih =>
    obtain ⟨w,hw,wa,wb,_⟩ := fresh a b b
    cases v with
    | one x =>
      obtain ⟨p,q,hp,hq,h,f⟩ := ih hb hw wb.symm
      refine ⟨p,q,hp,hq,h,?_⟩
      simpa [fee,hb] using Flow.one (x := x) (a := a) ⟨ne,wb.symm,wa.symm⟩ f
    | tri x y z =>
      obtain ⟨u,hu,ua,ub,uw⟩ := fresh a b w
      obtain ⟨p,q,hp,hq,h,f⟩ := ih hu ha ua
      have k : Quad a b w u := ⟨⟨wb.symm,uw.symm,ub.symm⟩,ne,wa.symm,ua.symm⟩
      refine ⟨p,q,hp,hq,h,?_⟩
      simpa [fee,hb,hw,hu] using Flow.tri (x := x) (y := y) (z := z) k k f

/-- At the end of a nonempty ordinary string we can attach a special port. -/
theorem finish (hn : L ≠ []) (ha : a ≠ 4) (hb : b ≠ 4) (ne : a ≠ b) :
    ∃ p, p ≠ 4 ∧ Flow L a b p 4 0 := by
  obtain ⟨t,w,rfl⟩ : ∃ (t : List (Cell V)), ∃ w, L = t ++ [w] :=
    ⟨_,_,(List.dropLast_append_getLast hn).symm⟩
  obtain ⟨p,q,hp,hq,pq,h⟩ := advance t ha hb ne
  cases w with
  | one x =>
    refine ⟨q,hq,?_⟩
    simpa [fee,hq] using h.join (Flow.atom x (c := 4) ⟨pq,hq,hp⟩)
  | tri x y z =>
    obtain ⟨u,hu,up,uq,_⟩ := fresh p q p
    obtain ⟨v,hv,vp,vq,vu⟩ := fresh p q u
    have j : Trip q u v := ⟨uq.symm,vu.symm,vq.symm⟩
    have t₁ : Quad p q u v := ⟨j,pq,up.symm,vp.symm⟩
    have t₂ : Quad 4 q u v := ⟨j,hq.symm,hu.symm,hv.symm⟩
    refine ⟨v,hv,?_⟩
    simpa [fee,hq,hu,hv] using h.join (Flow.triangle x y z t₁ t₂)

/-- One singleton and one triangle absorb arbitrary ordinary end colours. -/
theorem bridge (x y z w : V) (hb : b ≠ 4) (hd : d ≠ 4)
    (ne : a ≠ b) : Flow [.one x,.tri y z w] a b 4 d 1 := by
  obtain ⟨u,hu,ua,ub,ud⟩ := fresh a b d
  obtain ⟨v,hv,vu,vb,vd⟩ := fresh u b d
  have j : Trip u v 4 := ⟨vu.symm,hv,hu⟩
  have l : Quad b u v 4 := ⟨j,ub.symm,vb.symm,hb⟩
  have r : Quad d u v 4 := ⟨j,ud.symm,vd.symm,hd⟩
  simpa [fee,hb,hu,hv] using Flow.one (x := x) (a := a) ⟨ne,ub.symm,ua.symm⟩
    (Flow.triangle y z w l r)

theorem start (L : List (Cell V)) : ∃ p q, q ≠ 4 ∧ p ≠ q ∧ Flow L 4 0 p q 0 := by
  cases L with
  | nil => exact ⟨4,0,by decide,by decide,.nil ..⟩
  | cons u t =>
    cases u with
    | one x =>
      obtain ⟨p,q,_,hq,pq,h⟩ := advance (a := 0) (b := 1) t (by decide) (by decide) (by decide)
      exact ⟨p,q,hq,pq,Flow.one (a := 4) (by unfold Trip; decide) h⟩
    | tri x y z =>
      obtain ⟨p,q,_,hq,pq,h⟩ := advance (a := 2) (b := 3) t (by decide) (by decide) (by decide)
      exact ⟨p,q,hq,pq,Flow.tri (a := 4) (c := 1)
        (by unfold Quad Trip; decide) (by unfold Quad Trip; decide) h⟩

theorem tri_run (h : ∀ x, Cell.one x ∉ L) (ne : L ≠ []) :
    ∃ p q, p ≠ 4 ∧ q ≠ 4 ∧ p ≠ q ∧ p ≠ 0 ∧ q ≠ 0 ∧ Flow L 4 0 p q 0 := by
  induction L using List.reverseRecOn with
  | nil => contradiction
  | append_singleton t w ih =>
    cases w with
    | one x => exact (h x (by simp)).elim
    | tri x y z =>
      by_cases ht : t = []
      · subst t
        refine ⟨2,3,by decide,by decide,by decide,by decide,by decide,?_⟩
        exact Flow.triangle x y z (c := 1) (by unfold Quad Trip; decide)
          (by unfold Quad Trip; decide)
      obtain ⟨p,q,hp,hq,pq,p0,q0,f⟩ := ih (fun u m => h u (List.mem_append_left _ m)) ht
      obtain ⟨v,hv,vp,vq,v0⟩ := fresh p q 0
      have j : Quad p q 0 v := ⟨⟨q0,v0.symm,vq.symm⟩,pq,p0,vp.symm⟩
      refine ⟨v,p,hv,hp,vp,v0,p0,?_⟩
      simpa [fee,hq,hv] using f.join (Flow.triangle x y z j j)

theorem tri_circle (h : ∀ x, Cell.one x ∉ L) (len : 2 ≤ L.length) :
    ∃ p q, Flow L p q p q 1 := by
  obtain ⟨t,w,rfl⟩ : ∃ (t : List (Cell V)), ∃ w, L = t ++ [w] :=
    ⟨_,_,(List.dropLast_append_getLast (by rintro rfl; simp at len)).symm⟩
  cases w with
  | one x => exact (h x (by simp)).elim
  | tri x y z =>
    obtain ⟨p,q,hp,hq,pq,_,q0,f⟩ :=
      tri_run (fun u m => h u (List.mem_append_left _ m)) (by rintro rfl; simp at len)
    obtain ⟨v,hv,vp,vq,v0⟩ := fresh p q 0
    have k : Trip q v 4 := ⟨vq.symm,hv,hq⟩
    have l : Quad p q v 4 := ⟨k,pq,vp.symm,hp⟩
    have r : Quad 0 q v 4 := ⟨k,q0.symm,v0.symm,by decide⟩
    refine ⟨4,0,?_⟩
    simpa [fee,hq,hv] using f.join (Flow.triangle x y z l r)

theorem classify (x : V) (t : List (Cell V)) :
    (∃ l : List V, Cell.one x :: t = l.map Cell.one) ∨
    ∃ A B u v w z, Cell.one x :: t = A ++ [.one u,.tri v w z] ++ B := by
  induction t generalizing x with
  | nil => exact .inl ⟨[x],rfl⟩
  | cons a t ih =>
    cases a with
    | tri y z w => exact .inr ⟨[],t,x,y,z,w,rfl⟩
    | one y =>
      rcases ih y with ⟨l,h⟩ | ⟨A,B,u,v,w,z,h⟩
      · exact .inl ⟨x::l,congrArg (List.cons _) h⟩
      · exact .inr ⟨.one x::A,B,u,v,w,z,congrArg (List.cons _) h⟩

end Chains
end Packing

/-! Chains and cycles consisting solely of single vertices. The short
patterns extend by three vertices without any additional use of colour four. -/
namespace Packing

variable {V : Type}

private theorem spare_color (a b : Color) : ∃ u : Color, u < 3 ∧ u ≠ a ∧ u ≠ b := by
  revert a b
  decide

private theorem prepend {x : V} {l : List (Cell V)} {a b c d e : Color} {n : ℕ}
    (low : b < 4) (step : Trip a b c) (tail : Flow l b c d e n) :
    Flow (Cell.one x :: l) a b d e n := by
  simpa [fee, low.ne] using Flow.one (x := x) step tail

private theorem plain_four (x y z w : V) (a b : Color) (ha : a < 3) (hb : b < 3) :
    Flow ([x, y, z, w].map Cell.one) a 3 3 b 0 := by
  obtain ⟨u, hu, ua, _⟩ := spare_color a a
  obtain ⟨v, hv, vu, vb⟩ := spare_color u b
  exact prepend (by decide) ⟨ha.ne, hu.ne.symm, ua.symm⟩
    (prepend (hu.trans (by decide)) ⟨hu.ne.symm, vu.symm, hv.ne.symm⟩
    (prepend (hv.trans (by decide)) ⟨vu.symm, hv.ne, hu.ne⟩
    (prepend (by decide) ⟨hv.ne, hb.ne.symm, vb⟩ (.nil ..))))

private theorem plain_five (x y z w q : V) (a b : Color) (ha : a < 3) (hb : b < 3) :
    Flow ([x, y, z, w, q].map Cell.one) a 3 3 b 0 := by
  obtain ⟨u, hu, ua, _⟩ := spare_color a a
  obtain ⟨r, hr, ru, rb⟩ := spare_color u b
  obtain ⟨v, hv, vu, vr⟩ := spare_color u r
  exact prepend (by decide) ⟨ha.ne, hu.ne.symm, ua.symm⟩
    (prepend (hu.trans (by decide)) ⟨hu.ne.symm, vu.symm, hv.ne.symm⟩
    (prepend (hv.trans (by decide)) ⟨vu.symm, vr, ru.symm⟩
    (prepend (hr.trans (by decide)) ⟨vr, hr.ne, hv.ne⟩
    (prepend (by decide) ⟨hr.ne, hb.ne.symm, rb⟩ (.nil ..)))))

private theorem plain_six (x y z w q r : V) (a b : Color) (ha : a < 3) (hb : b < 3) :
    Flow ([x, y, z, w, q, r].map Cell.one) a 3 3 b 0 := by
  obtain ⟨u, hu, ua, ub⟩ := spare_color a b
  obtain ⟨v, hv, vu, _⟩ := spare_color u u
  obtain ⟨s, hs, su, sv⟩ := spare_color u v
  exact prepend (by decide) ⟨ha.ne, hu.ne.symm, ua.symm⟩
    (prepend (hu.trans (by decide)) ⟨hu.ne.symm, vu.symm, hv.ne.symm⟩
    (prepend (hv.trans (by decide)) ⟨vu.symm, sv.symm, su.symm⟩
    (prepend (hs.trans (by decide)) ⟨sv.symm, su, vu⟩
    (prepend (hu.trans (by decide)) ⟨su, hu.ne, hs.ne⟩
    (prepend (by decide) ⟨hu.ne, hb.ne.symm, ub⟩ (.nil ..))))))

private theorem before_three {l : List (Cell V)} (x y z : V) {a b : Color}
    (ha : a < 3) (f : Flow l a 3 3 b 0) :
    Flow (.one x :: .one y :: .one z :: l) a 3 3 b 0 := by
  obtain ⟨u, hu, ua, _⟩ := spare_color a a
  exact prepend (by decide) ⟨ha.ne, hu.ne.symm, ua.symm⟩
    (prepend (hu.trans (by decide)) ⟨hu.ne.symm, ua, ha.ne.symm⟩
    (prepend (ha.trans (by decide)) ⟨ua, ha.ne, hu.ne⟩ f))

/-- Use the same outer colour three at the two ends of a long path. -/
theorem plain_path (l : List V) (hl : 4 ≤ l.length) (a b : Color) (ha : a < 3) (hb : b < 3) :
    Flow (l.map Cell.one) a 3 3 b 0 := by
  match l with
  | [] | [_] | [_, _] | [_, _, _] => simp at hl
  | [x, y, z, w] => exact plain_four x y z w a b ha hb
  | [x, y, z, w, q] => exact plain_five x y z w q a b ha hb
  | [x, y, z, w, q, r] => exact plain_six x y z w q r a b ha hb
  | x :: y :: z :: w :: q :: r :: s :: tail =>
    exact before_three x y z ha (plain_path (w :: q :: r :: s :: tail) (by simp) a b ha hb)
termination_by l.length
decreasing_by simp

private theorem cycle_fixed (l : List V) (hl : 3 ≤ l.length) :
    ∃ n, n ≤ 1 ∧ Flow (l.map Cell.one) 0 1 0 1 n := by
  match l with
  | [] | [_] | [_, _] => simp at hl
  | [_, _, _] =>
    exact ⟨0, by decide, .one (c := 2) (by unfold Trip; decide)
      (.one (c := 0) (by unfold Trip; decide)
      (.one (c := 1) (by unfold Trip; decide) (.nil ..)))⟩
  | [_, _, _, _] =>
    exact ⟨0, by decide, .one (c := 2) (by unfold Trip; decide)
      (.one (c := 3) (by unfold Trip; decide)
      (.one (c := 0) (by unfold Trip; decide)
      (.one (c := 1) (by unfold Trip; decide) (.nil ..))))⟩
  | [_, _, _, _, _] =>
    exact ⟨1, by decide, .one (c := 2) (by unfold Trip; decide)
      (.one (c := 3) (by unfold Trip; decide)
      (.one (c := 4) (by unfold Trip; decide)
      (.one (c := 0) (by unfold Trip; decide)
      (.one (c := 1) (by unfold Trip; decide) (.nil ..)))))⟩
  | _ :: _ :: _ :: x :: y :: z :: tail =>
    obtain ⟨n, hn, h⟩ := cycle_fixed (x :: y :: z :: tail) (by simp)
    exact ⟨n, hn, prepend (c := 2) (by decide) (by unfold Trip; decide)
      (prepend (c := 0) (by decide) (by unfold Trip; decide)
      (prepend (c := 1) (by decide) (by unfold Trip; decide) h))⟩
termination_by l.length
decreasing_by simp

/-- An ordinary cycle needs colour four at most once. -/
theorem plain_cycle (l : List V) (hl : 3 ≤ l.length) :
    ∃ a b n, n ≤ 1 ∧ Flow (l.map Cell.one) a b a b n :=
  ⟨0, 1, cycle_fixed l hl⟩

end Packing

/-! Linear and circular strings, with or without triangles. -/
namespace Packing
open Chains
variable {V : Type} {L : List (Cell V)} {a b : Color}

theorem flat_plain (l : List V) : (l.map Cell.one).flatMap Cell.nodes = l := by
  induction l with
  | nil => rfl
  | cons x t ih => simp [Cell.nodes, ih]

private theorem mixed_circle {x : V} {t : List (Cell V)}
    (len : 3 ≤ ((Cell.one x :: t).flatMap Cell.nodes).length) :
    ∃ a b n, n ≤ 1 ∧ Flow (Cell.one x :: t) a b a b n := by
  rcases classify x t with ⟨l,h⟩ | ⟨A,B,u,v,w,z,h⟩
  · rw [h, flat_plain] at len
    rw [h]
    exact plain_cycle l len
  rw [h]
  obtain ⟨p,q,hq,pq,f⟩ := start (B ++ A)
  have g := f.join (bridge u v w z hq (d := 0) (by decide) pq)
  rw [List.append_assoc] at g
  obtain ⟨c,d,k⟩ := g.rotate
  exact ⟨c,d,_,by decide,k⟩

theorem circular (len : 3 ≤ (L.flatMap Cell.nodes).length) (hl : 2 ≤ L.length) :
    ∃ a b n, n ≤ 1 ∧ Flow L a b a b n := by
  by_cases h : ∃ x, Cell.one x ∈ L
  · obtain ⟨x,hx⟩ := h
    obtain ⟨A,B,rfl⟩ := List.append_of_mem hx
    have m : 3 ≤ (((Cell.one x :: B) ++ A).flatMap Cell.nodes).length := by
      simp only [List.flatMap_append, List.length_append] at len ⊢
      omega
    obtain ⟨u,v,n,h,k⟩ := mixed_circle (x := x) (t := B ++ A)
      (by simpa only [List.cons_append] using m)
    rw [← List.cons_append] at k
    obtain ⟨c,d,f⟩ := k.rotate
    exact ⟨c,d,n,h,f⟩
  obtain ⟨u,v,k⟩ := tri_circle (fun x hx => h ⟨x,hx⟩) hl
  exact ⟨u,v,1,le_rfl,k⟩

/-- Both ends lead to ordinary junctions. The first and last exterior
vertices take colour 3. If there is a triangle, reserve its exit for 4. -/
theorem linear (hl : ∃ x t, L = .one x :: t) (hr : ∃ y t, L = t ++ [.one y])
    (len : 4 ≤ (L.flatMap Cell.nodes).length) (ha : a < 3) (hb : b < 3) :
    ∃ n, n ≤ 1 ∧ Flow L a 3 3 b n := by
  obtain ⟨x,t,rfl⟩ := hl
  rcases classify x t with ⟨l,h⟩ | ⟨A,B,u,v,w,z,h⟩
  · rw [h,flat_plain] at len
    rw [h]
    exact ⟨0,by decide,plain_path l len a b ha hb⟩
  rw [h] at hr ⊢
  obtain ⟨y,t',he⟩ := hr
  have ne : revCells B ≠ [] := by
    intro e
    have : B = [] := by simpa using congrArg revCells e
    subst B
    have := congrArg List.reverse he
    simp at this
  simp only [Color] at ha hb
  obtain ⟨p,q,_,hq,pq,f⟩ := advance (a := a) (b := 3) A (by simp only [Color]; omega) (by decide) (by simp only [Color]; omega)
  obtain ⟨d,hd,g⟩ := finish (a := b) (b := 3) ne (by simp only [Color]; omega) (by decide) (by simp only [Color]; omega)
  have k := g.rev
  rw [revCells_revCells] at k
  exact ⟨1,le_rfl,(f.join (bridge u v w z hq hd pq)).join k⟩

end Packing
