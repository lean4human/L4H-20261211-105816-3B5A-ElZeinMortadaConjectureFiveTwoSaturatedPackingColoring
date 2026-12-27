import Skeleton
import Triangles

namespace Packing.Decomp
variable {V : Type}
structure Valid (G : SimpleGraph V) (T : Finset (Finset V)) (s : Strip V) : Prop where
  disj : ∀ x ∈ s.nodes, ¬ Full T x
  nonempty : s.cells ≠ []
  nodup : s.nodes.Nodup
  along : Along G s.l s.cells s.r
  ends : s.openEnds T ∨ s.closed
end Packing.Decomp

/-! Maximal simple sequences of blocks are paths or cycles.
An endpoint meeting the sequence itself can only meet its far end. -/
namespace Packing.Decomp
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {F T : Finset (Finset V)}
  {out : V → V} {x y z : V} {l r : Option V} {b c : Cell V} {L A B : List (Cell V)}

def Across (G : SimpleGraph V) (F T : Finset (Finset V)) (l : Option V)
    (L : List (Cell V)) (r : Option V) : Prop :=
  match L with
  | [] => True
  | b :: t => Tile G F T l b (leftEnd t r) ∧ Across G F T (some b.right) t r

theorem across_append : Across G F T l (A ++ B) r ↔
    Across G F T l A (leftEnd B r) ∧ Across G F T (rightEnd A l) B r := by
  induction A generalizing l with
  | nil => simp [Across, rightEnd]
  | cons b t ih => simp only [List.cons_append, Across, leftEnd_append, ih, rightEnd, and_assoc]

lemma Across.rev (h : Across G F T l L r) : Across G F T r (revCells L) l := by
  induction L generalizing l with
  | nil => trivial
  | cons b t ih =>
    rw [Across] at h
    rw [revCells_cons, across_append, rightEnd_revCells]
    simpa only [Across, leftEnd, Cell.rev_left, and_true] using And.intro (ih h.2) h.1.rev

lemma Across.along (h : Across G F T l L r) : Along G l L r := by
  induction L generalizing l with
  | nil => trivial
  | cons b t ih =>
    rw [Across] at h
    exact ⟨h.1.spec, ih h.2⟩

lemma Across.tile (h : Across G F T l L r) (hb : b ∈ L) : ∃ l' r', Tile G F T l' b r' := by
  induction L generalizing l with
  | nil => contradiction
  | cons a t ih =>
    rw [Across] at h
    rcases List.mem_cons.mp hb with rfl | ht
    · exact ⟨_,_,h.1⟩
    · exact ih h.2 ht

lemma Across.nf (h : Across G F T l L r) (hx : x ∈ L.flatMap Cell.nodes) : ¬Full T x := by
  obtain ⟨a,ha,xa⟩ := List.mem_flatMap.mp hx
  obtain ⟨_,_,a'⟩ := h.tile ha
  exact a'.nf _ xa

lemma Across.away (h : Across G F T l L r)
    (H : Hubs G F T out) (p : Part F b)
    (hx : x ∈ b.nodes) (nx : x ∉ L.flatMap Cell.nodes) :
    ∀ y ∈ b.nodes, y ∉ L.flatMap Cell.nodes := by
  intro y yb yl
  obtain ⟨c,hc,yc⟩ := List.mem_flatMap.mp yl
  obtain ⟨_,_,c'⟩ := h.tile hc
  have eq := Part.same H p c'.part yb yc
  exact nx (List.mem_flatMap.mpr ⟨c,hc,List.mem_toFinset.mp (eq ▸ List.mem_toFinset.mpr hx)⟩)

omit [DecidableEq V] in
lemma right_fixed (ne : L ≠ []) (l r : Option V) : rightEnd L l = rightEnd L r := by
  cases L <;> first | rfl | contradiction

omit [DecidableEq V] in
lemma right_in (e : rightEnd L none = some x) : x ∈ L.flatMap Cell.nodes := by
  rw [← leftEnd_revCells] at e
  suffices x ∈ (revCells L).flatMap Cell.nodes by simpa using this
  generalize revCells L = M at e ⊢
  cases M with
  | nil => contradiction
  | cons a t => exact List.mem_append_left _ ((Option.some.inj e) ▸ left_mem a)

omit [DecidableEq V] in
lemma escape (h : Along G l L r) (hx : x ∈ L.flatMap Cell.nodes)
    (ny : y ∉ L.flatMap Cell.nodes) (xy : G.Adj x y) :
    (leftEnd L none = some x ∧ l = some y) ∨
      (rightEnd L none = some x ∧ r = some y) := by
  induction L generalizing l with
  | nil => contradiction
  | cons a t ih =>
    rw [Along] at h
    rw [List.flatMap_cons,List.mem_append] at hx ny
    rcases hx with xa | xt
    · rcases (h.1 _ xa y).mp xy with p | p | p
      · exact (ny (Or.inl p.2)).elim
      · exact Or.inl ⟨congrArg some p.1.symm,p.2⟩
      · cases t with
        | nil => exact Or.inr ⟨congrArg some p.1.symm,p.2⟩
        | cons b s =>
          have eq : b.left = y := Option.some.inj p.2
          exact (ny (.inr (List.mem_append_left _ (eq ▸ left_mem b)))).elim
    · rcases ih h.2 xt (fun yt => ny (Or.inr yt)) with p | p
      · exact (ny (.inl ((Option.some.inj p.2) ▸ right_mem a))).elim
      · have ne : t ≠ [] := by rintro rfl; contradiction
        exact Or.inr ⟨(right_fixed ne _ _).trans p.1,p.2⟩

lemma Across.loop (h : Across G F T l L r) (nd : (L.flatMap Cell.nodes).Nodup)
    (lx : l = some x) (hx : x ∈ L.flatMap Cell.nodes) :
    l = rightEnd L none ∧ r = leftEnd L none ∧ 3 ≤ (L.flatMap Cell.nodes).length := by
  cases L with
  | nil => contradiction
  | cons b t =>
    rw [Across] at h
    rw [List.flatMap_cons] at nd hx ⊢
    have xt := (List.mem_append.mp hx).resolve_left (h.1.nl _ lx)
    have nt : t ≠ [] := by rintro rfl; contradiction
    have xy := ((h.1.spec _ (left_mem b) x).mpr (.inr (.inl ⟨rfl,lx⟩))).symm
    have no : b.left ∉ t.flatMap Cell.nodes := fun m =>
      (List.nodup_append.mp nd).2.2 _ (left_mem b) _ m rfl
    have back (eq : b.left = b.right) : leftEnd t none ≠ some x := by
      intro e
      apply h.1.diff eq x lx
      cases t <;> first | contradiction | exact e
    have ends := (escape h.2.along xt no xy).resolve_left
      (fun p => back (Option.some.inj p.2).symm p.1)
    refine ⟨lx.trans ((right_fixed nt (some b.right) none).trans ends.1).symm,ends.2,?_⟩
    rw [List.length_append]
    cases b with
    | tri a m c => simp [Cell.nodes]
    | one a =>
      have ne := back rfl
      cases t with
      | nil => contradiction
      | cons c s =>
        rw [List.flatMap_cons] at xt ⊢
        rw [List.length_append]
        cases c with
        | tri d m e => simp [Cell.nodes]; omega
        | one d =>
          have xne : x ≠ d := fun h => ne (congrArg some h.symm)
          have xs := (List.mem_append.mp xt).resolve_left (by simp [Cell.nodes,xne])
          have hs := List.length_pos_of_mem xs
          simp only [Cell.nodes,List.length_cons,List.length_nil]
          omega

lemma Across.start (h : Across G F T l L r) (H : Hubs G F T out)
    (ne : L ≠ []) (lx : l = some x) (fx : Full T x) :
    ∃ t, L = Cell.one (out x) :: t := by
  cases L with
  | nil => contradiction
  | cons a t =>
    rw [Across] at h
    obtain ⟨v,rfl⟩ := h.1.start H lx fx
    have xy := ((h.1.spec _ (left_mem _) x).mpr (.inr (.inl ⟨rfl,lx⟩))).symm
    have eq : v = out x := (H.unique fx (h.1.nf _ (left_mem _)) xy).1
    exact ⟨t,by rw [eq]⟩

lemma Across.finish (h : Across G F T l L r) (H : Hubs G F T out)
    (ne : L ≠ []) (rx : r = some x) (fx : Full T x) :
    ∃ t, L = t ++ [Cell.one (out x)] := by
  have ne' : revCells L ≠ [] := fun e => ne (by simpa using congrArg revCells e)
  obtain ⟨t,eq⟩ := h.rev.start H ne' rx fx
  exact ⟨revCells t,by simpa [Cell.rev] using congrArg revCells eq⟩

lemma Across.different (h : Across G F T l L r) (H : Hubs G F T out)
    (ne : L ≠ []) (nd : (L.flatMap Cell.nodes).Nodup)
    (lx : l = some x) (fx : Full T x) : r ≠ some x := by
  intro rx
  obtain ⟨t,rfl⟩ := h.start H ne lx fx
  obtain ⟨s,eq⟩ := h.finish H ne rx fx
  rw [Across] at h
  cases s with
  | nil =>
    have et : t = [] := (List.cons.inj eq).2
    subst t
    exact h.1.diff rfl x lx rx
  | cons a u =>
    rw [List.cons_append] at eq
    rw [(List.cons.inj eq).2] at nd
    simp [Cell.nodes] at nd

def Tiling (G : SimpleGraph V) (F T : Finset (Finset V)) : Prop :=
  ∀ x, ¬Full T x → ∃ l b r, Tile G F T l b r ∧ x ∈ b.nodes

/-- A longest simple sequence of blocks through the prescribed vertex. -/
structure Longest (G : SimpleGraph V) (F T : Finset (Finset V)) (x : V) (l : Option V)
    (L : List (Cell V)) (r : Option V) : Prop where
  chain : Across G F T l L r
  nd : (L.flatMap Cell.nodes).Nodup
  hit : x ∈ L.flatMap Cell.nodes
  max : ∀ l' L' r', Across G F T l' L' r' → (L'.flatMap Cell.nodes).Nodup →
    x ∈ L'.flatMap Cell.nodes → (L'.flatMap Cell.nodes).length ≤ (L.flatMap Cell.nodes).length

lemma Longest.rev (h : Longest G F T x l L r) : Longest G F T x r (revCells L) l :=
  ⟨h.chain.rev, by simpa using h.nd, by simpa using h.hit, by simpa using h.max⟩

lemma Longest.ne (h : Longest G F T x l L r) : L ≠ [] := by
  rintro rfl
  exact List.not_mem_nil h.hit

lemma longest [Fintype V] (til : Tiling G F T) (hx : ¬Full T x) :
    ∃ l L r, Longest G F T x l L r := by
  classical
  obtain ⟨l,b,r,tile,xb⟩ := til x hx
  let p := fun n => ∃ l L r, Across G F T l L r ∧ (L.flatMap Cell.nodes).Nodup ∧
    x ∈ L.flatMap Cell.nodes ∧ (L.flatMap Cell.nodes).length = n
  have ok : p b.nodes.length := ⟨l,[b],r,⟨tile,trivial⟩,
    by simpa using tile.nd,by simpa using xb,by simp⟩
  obtain ⟨i,hi,mi⟩ := (Finset.range (Fintype.card V + 1) |>.filter p).exists_max_image id
    ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le tile.nd.length_le_card), ok⟩⟩
  obtain ⟨a,t,c,ac,nd,xt,eq⟩ := (Finset.mem_filter.mp hi).2
  refine ⟨a,t,c,ac,nd,xt,fun u s v as' ns xs => ?_⟩
  rw [eq]
  exact mi _ (Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le ns.length_le_card),u,s,v,as',ns,xs,rfl⟩)

lemma Longest.front (h : Longest G F T x l L r) (H : Hubs G F T out)
    (til : Tiling G F T) (ly : l = some y) :
    Full T y ∨ y ∈ L.flatMap Cell.nodes := by
  by_cases fy : Full T y
  · exact Or.inl fy
  right
  by_contra ny
  obtain ⟨p,b,q,hb,yb⟩ := til y fy
  cases L with
  | nil => exact h.ne rfl
  | cons a t =>
    have left : a.left ∈ (a :: t).flatMap Cell.nodes := List.mem_append_left _ (left_mem a)
    have no := h.chain.away H hb.part yb ny
    have head := h.chain
    rw [Across] at head
    have ya := ((head.1.spec _ (left_mem a) y).mpr (.inr (.inl ⟨rfl,ly⟩))).symm
    have longer (u : Option V) (c : Cell V) (hc : Tile G F T u c (some a.left))
        (eq : y = c.right) : False := by
      have seq : Across G F T u (c :: a :: t) r :=
        ⟨hc, by rw [← eq, ← ly]; exact h.chain⟩
      have away := h.chain.away H hc.part (show y ∈ c.nodes by rw [eq]; exact right_mem c) ny
      have nd : ((c :: a :: t).flatMap Cell.nodes).Nodup := by
        rw [List.flatMap_cons, List.nodup_append]
        exact ⟨hc.nd,h.nd,fun z zc w wm zw => away z zc (zw.symm ▸ wm)⟩
      have le := h.max u _ r seq nd (List.mem_append_right _ h.hit)
      rw [List.flatMap_cons, List.length_append] at le
      have pos := List.length_pos_of_mem (left_mem c)
      omega
    rcases (hb.spec y yb a.left).mp ya with w | ⟨e,pe⟩ | ⟨e,qe⟩
    · exact no _ w.2 left
    · subst p
      exact longer q _ hb.rev (by simpa using e)
    · subst q
      exact longer p _ hb e

lemma Longest.valid (h : Longest G F T x l L r) (H : Hubs G F T out)
    (til : Tiling G F T) : Valid G T ⟨L,l,r⟩ := by
  refine ⟨fun _ m => h.chain.nf m,h.ne,h.nd,h.chain.along,?_⟩
  by_cases hl : ∀ y, l = some y → Full T y
  · by_cases hr : ∀ y, r = some y → Full T y
    · left
      refine ⟨hl,hr,fun y ly => h.chain.different H h.ne h.nd ly (hl y ly),?_,?_⟩
      · intro nl
        obtain ⟨a,la⟩ := Option.ne_none_iff_exists'.mp nl
        exact ⟨out a,h.chain.start H h.ne la (hl a la)⟩
      · intro nr
        obtain ⟨a,ra⟩ := Option.ne_none_iff_exists'.mp nr
        exact ⟨out a,h.chain.finish H h.ne ra (hr a ra)⟩
    · right
      push Not at hr
      obtain ⟨y,ry,ny⟩ := hr
      have yl := (h.rev.front H til ry).resolve_left ny
      obtain ⟨one,two,sz⟩ := h.rev.chain.loop h.rev.nd ry yl
      simp only [leftEnd_revCells, rightEnd_revCells, flat_revCells,List.length_reverse] at one two sz
      exact ⟨two,one,sz⟩
  · right
    push Not at hl
    obtain ⟨y,ly,ny⟩ := hl
    exact h.chain.loop h.nd ly ((h.front H til ly).resolve_left ny)

end Packing.Decomp

/-! Intersecting strips away from the full triangles have the same vertices. -/
namespace Packing.Decomp
variable {V : Type} {G : SimpleGraph V} {T : Finset (Finset V)}
  {L : List (Cell V)} {l r : Option V} {s t : Strip V}

private theorem uniform {p : V → Prop} (ha : Along G l L r)
    (he : ∀ x ∈ L.flatMap Cell.nodes, ∀ y ∈ L.flatMap Cell.nodes,
      G.Adj x y → (p x ↔ p y)) :
    ∀ x ∈ L.flatMap Cell.nodes, ∀ y ∈ L.flatMap Cell.nodes, p x ↔ p y := by
  induction L generalizing l with
  | nil => simp
  | cons a b ih =>
    rw [Along] at ha
    simp only [List.flatMap_cons, List.mem_append] at he ⊢
    have h₁ : ∀ z ∈ a.nodes, p a.right ↔ p z := by
      intro z hz
      by_cases ez : a.right = z
      · rw [ez]
      exact he _ (.inl a.right_mem) _ (.inl hz)
        ((ha.1 _ a.right_mem z).mpr (.inl ⟨ez, hz⟩))
    have h₂ : ∀ z ∈ b.flatMap Cell.nodes, p a.right ↔ p z := by
      intro z hz
      have hi := ih ha.2 (fun x hx y hy => he _ (.inr hx) _ (.inr hy))
      cases b with
      | nil => simp at hz
      | cons u v =>
        have hm : u.left ∈ (u :: v).flatMap Cell.nodes :=
          List.mem_append_left _ u.left_mem
        have ad := (ha.1 _ a.right_mem u.left).mpr (.inr (.inr ⟨rfl, rfl⟩))
        exact (he _ (.inl a.right_mem) _ (.inr hm) ad).trans (hi _ hm _ hz)
    intro x hx y hy
    exact (hx.elim (h₁ x) (h₂ x)).symm.trans (hy.elim (h₁ y) (h₂ y))

private theorem coincidence (hs : Valid G T s) (ht : Valid G T t)
    {x : V} (hx : x ∈ s.nodes) (hy : x ∈ t.nodes) : ∀ y ∈ s.nodes, y ∈ t.nodes := by
  apply fun y h => (uniform (p := fun u => u ∈ t.nodes) hs.along ?_ _ hx _ h).mp hy
  intro u hu v hv e
  exact ⟨fun h => within_strip ht.along ht.ends h (hs.disj v hv) e,
    fun h => within_strip ht.along ht.ends h (hs.disj u hu) e.symm⟩

theorem cover [Fintype V] (h : ∀ x, ¬ Full T x → ∃ s : Strip V, x ∈ s.nodes ∧ Valid G T s) :
    ∃ P : Finset (Strip V), (∀ s ∈ P, Valid G T s) ∧
      (∀ x, ¬ Full T x → ∃ s ∈ P, x ∈ s.nodes) ∧
      (∀ s ∈ P, ∀ t ∈ P, ∀ x ∈ s.nodes, x ∈ t.nodes → s = t) := by
  classical
  let R (U : Set V) (s : Strip V) := Valid G T s ∧ ∀ x, x ∈ s.nodes ↔ x ∈ U
  let D := {U : Set V // ∃ s, R U s}
  let pick (U : D) := U.property.choose
  have chosen (U : D) : R U.val (pick U) := U.property.choose_spec
  refine ⟨Finset.univ.image pick, ?_, ?_, ?_⟩
  · intro s hs
    obtain ⟨U, _, rfl⟩ := Finset.mem_image.mp hs
    exact (chosen U).1
  · intro x hx
    obtain ⟨s, hxs, hs⟩ := h x hx
    let U : D := ⟨{v | v ∈ s.nodes}, s, hs, fun _ => Iff.rfl⟩
    exact ⟨pick U, Finset.mem_image_of_mem _ (Finset.mem_univ U), ((chosen U).2 x).mpr hxs⟩
  · intro s hs t ht x hx hy
    obtain ⟨U, _, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨W, _, rfl⟩ := Finset.mem_image.mp ht
    apply congrArg pick
    apply Subtype.ext
    ext y
    rw [← (chosen U).2, ← (chosen W).2]
    exact ⟨coincidence (chosen U).1 (chosen W).1 hx hy y,
      coincidence (chosen W).1 (chosen U).1 hy hx y⟩

end Packing.Decomp

/-!
Disjoint triangles cover all the cubic vertices. The triangles with
three cubic vertices have one external neighbour at each corner.
Every other selected triangle has at most two external edges, so these
triangles and the uncovered vertices form paths and cycles of blocks.
-/
namespace Packing
open Decomp

theorem decompose {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (sub : ∀ v : V, G.degree v ≤ 3)
    (sat : ∀ v : V, G.degree v = 3 →
      ((G.neighborFinset v).filter (fun u => G.degree u = 3)).card ≤ 2)
    (tri : ∀ v : V, G.degree v = 3 → ∃ x y : V, G.Adj v x ∧ G.Adj x y ∧ G.Adj y v) :
    ∃ T P out, Schema G T P out := by
  have B : Bound G := ⟨sub,sat,tri⟩
  obtain ⟨F,f⟩ := family B
  obtain ⟨T,out,H,cond⟩ := f.hubs B
  have tiles : Tiling G F T := fun _ hx => f.tiles B cond hx
  have through : ∀ x, ¬Full T x → ∃ s : Strip V, x ∈ s.nodes ∧ Valid G T s := by
    intro x hx
    obtain ⟨l,L,r,h⟩ := longest tiles hx
    exact ⟨⟨L,l,r⟩,h.hit,h.valid H tiles⟩
  obtain ⟨P,v,all,uniq⟩ := cover through
  refine ⟨T,P,out,⟨?_,H.size,?_,H.adj,all,fun s hs => (v s hs).disj,
    uniq,fun s hs => (v s hs).nonempty,fun s hs => (v s hs).nodup,
    fun s hs => (v s hs).along,fun s hs => (v s hs).ends⟩⟩
  · exact fun _ ht _ hu => H.sep (H.sub ht) (H.sub hu)
  · rintro t ht x xt ⟨u,hu,xu⟩
    exact H.extn t ht x xt ⟨u,H.sub hu,xu⟩

end Packing
