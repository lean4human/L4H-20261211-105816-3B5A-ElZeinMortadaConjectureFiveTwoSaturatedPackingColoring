import Skeleton
import Mathlib.Data.Finset.Max

/-!
Select pairwise disjoint triangles covering all cubic vertices.
When two triangles share an edge, priority goes to the one with
three cubic vertices, if such a triangle exists.
-/
namespace Packing.Decomp
open Finset
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {t u : Finset V} {x y : V}

structure Bound (G : SimpleGraph V) [DecidableRel G.Adj] : Prop where
  sub : ∀ v, G.degree v ≤ 3
  sat : ∀ v, G.degree v = 3 →
    ((G.neighborFinset v).filter (fun u => G.degree u = 3)).card ≤ 2
  tri : ∀ v, G.degree v = 3 → ∃ a b, G.Adj v a ∧ G.Adj a b ∧ G.Adj b v

structure Triangle (G : SimpleGraph V) (t : Finset V) : Prop where
  size : t.card = 3
  adj : ∀ x ∈ t, ∀ y ∈ t, x ≠ y → G.Adj x y

def Cubic (G : SimpleGraph V) [DecidableRel G.Adj] (t : Finset V) : Prop :=
  ∀ x ∈ t, G.degree x = 3

lemma Triangle.inside (h : Triangle G t) (hx : x ∈ t) :
    (G.neighborFinset x ∩ t).card = 2 := by
  have eq : G.neighborFinset x ∩ t = t.erase x := by
    ext y
    simp only [mem_inter, SimpleGraph.mem_neighborFinset, mem_erase]
    exact ⟨fun p => ⟨p.1.ne.symm,p.2⟩, fun p => ⟨h.adj x hx y p.2 p.1.symm,p.2⟩⟩
  rw [eq, card_erase_of_mem hx, h.size]

lemma Triangle.outside (h : Triangle G t) (B : Bound G) (hx : x ∈ t)
    (xy : G.Adj x y) (hy : y ∉ t) :
    G.degree x = 3 ∧ ∀ z, G.Adj x z ↔ (x ≠ z ∧ z ∈ t) ∨ z = y := by
  have sub : insert y (G.neighborFinset x ∩ t) ⊆ G.neighborFinset x :=
    insert_subset ((G.mem_neighborFinset _ _).mpr xy) inter_subset_left
  have card : (insert y (G.neighborFinset x ∩ t)).card = 3 := by
    rw [card_insert_of_notMem (by simp [hy]), h.inside hx]
  have eq := eq_of_subset_of_card_le sub
    (by rw [card, G.card_neighborFinset_eq_degree]; exact B.sub _)
  refine ⟨by rw [← G.card_neighborFinset_eq_degree, ← eq, card], fun z => ?_⟩
  constructor
  · intro xz
    have hz := (G.mem_neighborFinset _ _).mpr xz
    rw [← eq, mem_insert, mem_inter] at hz
    exact hz.elim Or.inr (fun p => Or.inl ⟨xz.ne, p.2⟩)
  · rintro (⟨ne,mem⟩ | rfl)
    · exact h.adj _ hx _ mem ne
    · exact xy

lemma Triangle.port (h : Triangle G t) (hx : x ∈ t) (d : G.degree x = 3) :
    ∃ y, G.Adj x y ∧ y ∉ t := by
  obtain ⟨y, hy, ny⟩ := exists_mem_notMem_of_card_lt_card
    (show (G.neighborFinset x ∩ t).card < (G.neighborFinset x).card by
      rw [h.inside hx, G.card_neighborFinset_eq_degree, d]; decide)
  exact ⟨y, (G.mem_neighborFinset _ _).mp hy, fun m => ny (mem_inter.mpr ⟨hy,m⟩)⟩

lemma Triangle.low (h : Triangle G t) (B : Bound G) (C : Cubic G t)
    (hx : x ∈ t) (xy : G.Adj x y) (hy : y ∉ t) : G.degree y ≠ 3 := by
  intro dy
  have d := C _ hx
  have all := (filter_eq_self (s := G.neighborFinset x) (p := fun u => G.degree u = 3)).mpr
    (by
      intro z hz
      rcases ((h.outside B hx xy hy).2 z).mp ((G.mem_neighborFinset _ _).mp hz) with hz | rfl
      · exact C _ hz.2
      · exact dy)
  have le := B.sat x d
  rw [all, G.card_neighborFinset_eq_degree, d] at le
  omega

/-- A cubic corner missing from a touching triangle forces both other
corners to be in that triangle, with an external neighbour. -/
lemma Triangle.touch (h : Triangle G t) (B : Bound G) (k : Triangle G u)
    (meet : ¬Disjoint t u) (hx : x ∈ t) (dx : G.degree x = 3) (nx : x ∉ u) :
    Cubic G t ∧ ¬Cubic G u := by
  obtain ⟨v, vt, vu⟩ := not_disjoint_iff.mp meet
  have vx := h.adj _ vt _ hx (ne_of_mem_of_not_mem vu nx)
  refine ⟨?_,fun c => k.low B c vu vx nx dx⟩
  intro w wt
  by_cases wx : w = x
  · exact wx.symm ▸ dx
  have wu : w ∈ u := by
    by_cases vw : v = w
    · exact vw ▸ vu
    · exact (((k.outside B vu vx nx).2 w).mp (h.adj _ vt _ wt vw) |>.resolve_right wx).2
  exact (k.outside B wu (h.adj _ wt _ hx wx) nx).1

lemma Bound.triangle (B : Bound G) (dx : G.degree x = 3) : ∃ t, Triangle G t ∧ x ∈ t := by
  obtain ⟨a,b,xa,ab,bx⟩ := B.tri x dx
  refine ⟨{x,a,b}, ⟨card_eq_three.mpr ⟨x,a,b,xa.ne,bx.ne.symm,ab.ne,rfl⟩, ?_⟩, by simp⟩
  simp only [mem_insert, mem_singleton]
  rintro _ (rfl|rfl|rfl) _ (rfl|rfl|rfl) ne
  all_goals first | exact (ne rfl).elim | exact xa | exact xa.symm | exact ab |
    exact ab.symm | exact bx | exact bx.symm

def Candidate (G : SimpleGraph V) [DecidableRel G.Adj] (t : Finset V) : Prop :=
  Triangle G t ∧ ∀ u, Triangle G u → Cubic G u → ¬Disjoint t u → Cubic G t

structure Family (G : SimpleGraph V) [DecidableRel G.Adj] (F : Finset (Finset V)) : Prop where
  tri : ∀ t ∈ F, Triangle G t
  sep : (↑F : Set (Finset V)).PairwiseDisjoint id
  hit : ∀ x, G.degree x = 3 → Full F x

theorem family (B : Bound G) : ∃ F, Family G F := by
  classical
  let ok (F : Finset (Finset V)) := (∀ t ∈ F, Candidate G t) ∧
    (↑F : Set (Finset V)).PairwiseDisjoint id
  obtain ⟨F,hF,maxF⟩ := (univ.filter ok).exists_max_image card
    ⟨∅, mem_filter.mpr ⟨mem_univ _, by simp [ok]⟩⟩
  obtain ⟨cand,sep⟩ := (mem_filter.mp hF).2
  have meet (t) (ht : Candidate G t) : ∃ u ∈ F, ¬Disjoint t u := by
    by_contra! disj
    have nt : t ∉ F := by
      intro tf
      obtain ⟨v,hv⟩ := card_pos.mp (show 0 < t.card by rw [ht.1.size]; decide)
      exact disjoint_left.mp (disj _ tf) hv hv
    have bigger : ok (insert t F) := by
      constructor
      · intro a ha
        rcases mem_insert.mp ha with rfl | ha1
        · exact ht
        · exact cand _ ha1
      · intro a ha b hb ne
        rcases mem_insert.mp ha with rfl | ha1
        · rcases mem_insert.mp hb with rfl | hb
          · exact (ne rfl).elim
          · exact disj _ hb
        · rcases mem_insert.mp hb with rfl | hb
          · exact (disj _ ha1).symm
          · exact sep ha1 hb ne
    have bad := maxF _ (mem_filter.mpr ⟨mem_univ _, bigger⟩)
    rw [card_insert_of_notMem nt] at bad
    exact Nat.not_succ_le_self _ bad
  refine ⟨F, fun t ht => (cand t ht).1, sep, ?_⟩
  intro x dx
  have cubic_hit (t) (h : Triangle G t) (hx : x ∈ t) (c : Cubic G t) : Full F x := by
    obtain ⟨u,uf,tu⟩ := meet t ⟨h,fun _ _ _ _ => c⟩
    refine ⟨u,uf,?_⟩
    by_contra nx
    exact (h.touch B (cand u uf).1 tu hx dx nx).2
      ((cand u uf).2 t h c (fun d => tu d.symm))
  obtain ⟨t,h,hx⟩ := B.triangle dx
  by_contra missing
  have ct : Candidate G t := by
    refine ⟨h,fun u k c tu => ?_⟩
    by_cases xu : x ∈ u
    · exact (missing (cubic_hit u k xu c)).elim
    · exact (h.touch B k tu hx dx xu).1
  obtain ⟨u,uf,tu⟩ := meet t ct
  exact missing (cubic_hit t h hx
    (h.touch B (cand u uf).1 tu hx dx (fun xu => missing ⟨u,uf,xu⟩)).1)

end Packing.Decomp

/-! Every vertex away from the full triangles is part of a single
block. Its two ends record all its neighbours outside the block. -/
namespace Packing.Decomp
open Finset
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {F T : Finset (Finset V)}
  {out : V → V} {t u : Finset V} {x y : V} {l r : Option V} {b c : Cell V}

structure Hubs (G : SimpleGraph V) (F T : Finset (Finset V)) (out : V → V) : Prop where
  sep : (↑F : Set (Finset V)).PairwiseDisjoint id
  sub : T ⊆ F
  size : ∀ t ∈ T, t.card = 3
  extn : ∀ t ∈ T, ∀ x ∈ t, ¬Full F (out x)
  adj : ∀ t ∈ T, ∀ x ∈ t, ∀ y, G.Adj x y ↔ (x ≠ y ∧ y ∈ t) ∨ y = out x

omit [DecidableEq V] in
lemma same (h : (↑F : Set (Finset V)).PairwiseDisjoint id)
    (ht : t ∈ F) (hu : u ∈ F) (xt : x ∈ t) (xu : x ∈ u) : t = u := by
  by_contra ne
  exact disjoint_left.mp (show Disjoint t u from h ht hu ne) xt xu

section
variable [Fintype V] [DecidableRel G.Adj]

lemma Family.hubs (h : Family G F) (B : Bound G) :
    ∃ T out, Hubs G F T out ∧ ∀ t, t ∈ T ↔ t ∈ F ∧ Cubic G t := by
  classical
  let T := F.filter (Cubic G)
  have cond (t) : t ∈ T ↔ t ∈ F ∧ Cubic G t := mem_filter
  have get (x : V) :
      ∃ y, ∀ t ∈ T, x ∈ t → G.Adj x y ∧ y ∉ t := by
    by_cases hx : Full T x
    · obtain ⟨t,ht,xt⟩ := hx
      obtain ⟨tf,c⟩ := (cond t).mp ht
      obtain ⟨y,xy,nt⟩ := (h.tri _ tf).port xt (c _ xt)
      exact ⟨y,fun u hu xu => ⟨xy,(same h.sep tf ((cond u).mp hu).1 xt xu) ▸ nt⟩⟩
    · exact ⟨x,fun t ht xt => (hx ⟨t,ht,xt⟩).elim⟩
  choose out ho using get
  refine ⟨T,out,⟨h.sep, fun t ht => ((cond t).mp ht).1,
    fun t ht => (h.tri _ ((cond t).mp ht).1).size, ?_, ?_⟩,cond⟩
  · intro t ht x xt yf
    obtain ⟨tf,c⟩ := (cond t).mp ht
    obtain ⟨xy,nt⟩ := ho x t ht xt
    obtain ⟨u,uf,yu⟩ := yf
    have nx : x ∉ u := fun xu => nt ((same h.sep uf tf xu xt) ▸ yu)
    exact (h.tri _ tf).low B c xt xy nt ((h.tri _ uf).outside B yu xy.symm nx).1
  · intro t ht x xt
    obtain ⟨xy,nt⟩ := ho x t ht xt
    exact ((h.tri _ ((cond t).mp ht).1).outside B xt xy nt).2

end

def Part (F : Finset (Finset V)) (b : Cell V) : Prop :=
  b.nodes.toFinset ∈ F ∨ ∃ a, b = .one a ∧ ¬Full F a

structure Tile (G : SimpleGraph V) (F T : Finset (Finset V)) (l : Option V)
    (b : Cell V) (r : Option V) : Prop where
  part : Part F b
  nd : b.nodes.Nodup
  nf : ∀ x ∈ b.nodes, ¬Full T x
  spec : Local G l b r
  nl : ∀ x, l = some x → x ∉ b.nodes
  nr : ∀ x, r = some x → x ∉ b.nodes
  diff : b.left = b.right → ∀ x, l = some x → r ≠ some x

omit [DecidableEq V] in
lemma left_mem (b : Cell V) : b.left ∈ b.nodes := by cases b <;> simp [Cell.left, Cell.nodes]

omit [DecidableEq V] in
lemma right_mem (b : Cell V) : b.right ∈ b.nodes := by cases b <;> simp [Cell.right, Cell.nodes]

lemma Tile.rev (h : Tile G F T l b r) : Tile G F T r b.rev l := by
  refine ⟨?_, by simpa using h.nd, by simpa using h.nf, h.spec.rev,
    by simpa using h.nr, by simpa using h.nl, ?_⟩
  · rcases h.part with hb | ⟨a,rfl,na⟩
    · exact Or.inl (by simpa using hb)
    · exact Or.inr ⟨a,rfl,na⟩
  · simp only [Cell.rev_left, Cell.rev_right]
    exact fun eq x hr hl => h.diff eq.symm x hl hr

lemma Part.same (h : Hubs G F T out) (hb : Part F b) (hc : Part F c)
    (xb : x ∈ b.nodes) (xc : x ∈ c.nodes) : b.nodes.toFinset = c.nodes.toFinset := by
  rcases hb with ub | ⟨a,rfl,na⟩ <;> rcases hc with uc | ⟨d,rfl,nd⟩
  · exact Decomp.same h.sep ub uc (List.mem_toFinset.mpr xb) (List.mem_toFinset.mpr xc)
  · simp [Cell.nodes] at xc
    exact (nd ⟨_,ub,List.mem_toFinset.mpr (xc ▸ xb)⟩).elim
  · simp [Cell.nodes] at xb
    exact (na ⟨_,uc,List.mem_toFinset.mpr (xb ▸ xc)⟩).elim
  · simp [Cell.nodes] at xb xc
    rw [← xb, ← xc]

omit [DecidableEq V] in
lemma Hubs.unique (h : Hubs G F T out) (hx : Full T x) (hy : ¬Full T y)
    (xy : G.Adj x y) : y = out x ∧ ¬Full F y := by
  obtain ⟨t,ht,xt⟩ := hx
  have eq := ((h.adj t ht x xt y).mp xy).resolve_left fun p => hy ⟨t,ht,p.2⟩
  exact ⟨eq,eq.symm ▸ h.extn _ ht _ xt⟩

lemma Tile.start (h : Tile G F T l b r) (H : Hubs G F T out) (hl : l = some x)
    (fx : Full T x) : ∃ a, b = .one a := by
  have xy := ((h.spec _ (left_mem b) x).mpr (Or.inr (Or.inl ⟨rfl,hl⟩))).symm
  have nf := (H.unique fx (h.nf _ (left_mem b)) xy).2
  rcases h.part with hb | ⟨a,eq,_⟩
  · exact (nf ⟨_,hb,List.mem_toFinset.mpr (left_mem b)⟩).elim
  · exact ⟨a,eq⟩

private lemma pair (s : Finset V) (hs : s.card ≤ 2) :
    ∃ l r : Option V, (∀ y, y ∈ s ↔ l = some y ∨ r = some y) ∧
      (∀ y, l = some y → r ≠ some y) := by
  have split : s.card = 0 ∨ s.card = 1 ∨ s.card = 2 := by omega
  rcases split with h | h | h
  · exact ⟨none,none,by simp [card_eq_zero.mp h]⟩
  · obtain ⟨a,rfl⟩ := card_eq_one.mp h
    exact ⟨some a,none,by simp [eq_comm]⟩
  · obtain ⟨a,c,ne,rfl⟩ := card_eq_two.mp h
    exact ⟨some a,some c,by simp [eq_comm,ne]⟩

variable [Fintype V] [DecidableRel G.Adj]

lemma Family.single (h : Family G F) (B : Bound G) (hx : ¬Full F x) (nx : ¬Full T x) :
    ∃ l r, Tile G F T l (.one x) r := by
  have d := B.sub x
  have nd : G.degree x ≠ 3 := fun e => hx (h.hit x e)
  obtain ⟨l,r,adj,diff⟩ := pair (G.neighborFinset x)
    (by rw [G.card_neighborFinset_eq_degree]; omega)
  simp only [SimpleGraph.mem_neighborFinset] at adj
  refine ⟨l,r,Or.inr ⟨x,rfl,hx⟩, by simp [Cell.nodes], by simpa [Cell.nodes] using nx, ?_,
    ?_, ?_,fun _ => diff⟩
  · simpa [Local, Cell.nodes, Cell.left, Cell.right, eq_comm] using adj
  · intro y ly
    have ne := ((adj y).mpr (Or.inl ly)).ne
    simpa [Cell.nodes] using ne.symm
  · intro y ry
    have ne := ((adj y).mpr (Or.inr ry)).ne
    simpa [Cell.nodes] using ne.symm

lemma Triangle.endLabel (h : Triangle G t) (B : Bound G) (xt : x ∈ t) :
    ∃ l : Option V, (∀ y, G.Adj x y ↔ (x ≠ y ∧ y ∈ t) ∨ l = some y) ∧
      (∀ y, l = some y → y ∉ t) := by
  by_cases dx : G.degree x = 3
  · obtain ⟨y,xy,ny⟩ := h.port xt dx
    refine ⟨some y,fun z => ?_,by simpa using ny⟩
    rw [(h.outside B xt xy ny).2 z, Option.some.injEq, eq_comm (a := y)]
  · refine ⟨none, ?_,by simp⟩
    intro y
    simp only [reduceCtorEq, or_false]
    exact ⟨fun xy => ⟨xy.ne, by
      by_contra ny
      exact dx (h.outside B xt xy ny).1⟩, fun p => h.adj _ xt _ p.2 p.1⟩

lemma Family.small (h : Family G F) (B : Bound G)
    (cond : ∀ t, t ∈ T ↔ t ∈ F ∧ Cubic G t)
    (tf : t ∈ F) (nt : t ∉ T) : ∃ l b r, Tile G F T l b r ∧ b.nodes.toFinset = t := by
  have w := h.tri _ tf
  have low : ¬Cubic G t := fun c => nt ((cond t).mpr ⟨tf,c⟩)
  unfold Cubic at low
  push Not at low
  obtain ⟨m,mt,dm⟩ := low
  obtain ⟨a,c,ac,er⟩ := card_eq_two.mp
    (show (t.erase m).card = 2 by rw [card_erase_of_mem mt,w.size])
  have am := mem_erase.mp (show a ∈ t.erase m by simp [er])
  have cm := mem_erase.mp (show c ∈ t.erase m by simp [er])
  let b := Cell.tri a m c
  have eq : b.nodes.toFinset = t := by
    calc
      _ = insert m (t.erase m) := by simp [b,Cell.nodes,er,insert_comm]
      _ = t := insert_erase mt
  have mem (x : V) : x ∈ b.nodes ↔ x ∈ t := by rw [← eq,List.mem_toFinset]
  obtain ⟨l,la,nl⟩ := w.endLabel B am.2
  obtain ⟨r,rc,nr⟩ := w.endLabel B cm.2
  refine ⟨l,b,r,⟨Or.inl (eq ▸ tf), by simp [b,Cell.nodes,am.1,ac,cm.1.symm],
    ?_, ?_, fun y ly hy => nl _ ly ((mem y).mp hy),
    fun y ry hy => nr _ ry ((mem y).mp hy),fun e => (ac e).elim⟩,eq⟩
  · intro x xb f
    obtain ⟨u,ut,xu⟩ := f
    exact nt ((same h.sep ((cond u).mp ut).1 tf xu ((mem x).mp xb)) ▸ ut)
  · intro x xb y
    rw [mem y]
    have left : b.left = a := rfl
    have right : b.right = c := rfl
    rw [left,right]
    simp only [b,Cell.nodes,List.mem_cons,List.not_mem_nil,or_false] at xb
    rcases xb with rfl | rfl | rfl
    · simpa [ac] using la y
    · simp only [am.1.symm, cm.1.symm, false_and, or_self, or_false]
      exact ⟨fun my => ⟨my.ne,by
        by_contra ny
        exact dm (w.outside B mt my ny).1⟩,fun p => w.adj _ mt _ p.2 p.1⟩
    · simpa [ac.symm] using rc y

theorem Family.tiles (h : Family G F) (B : Bound G)
    (cond : ∀ t, t ∈ T ↔ t ∈ F ∧ Cubic G t) (nx : ¬Full T x) :
    ∃ l b r, Tile G F T l b r ∧ x ∈ b.nodes := by
  by_cases fx : Full F x
  · obtain ⟨t,tf,xt⟩ := fx
    obtain ⟨l,b,r,tile,eq⟩ := h.small B cond tf (fun tt => nx ⟨t,tt,xt⟩)
    exact ⟨l,b,r,tile,List.mem_toFinset.mp (by rw [eq]; exact xt)⟩
  · obtain ⟨l,r,tile⟩ := h.single B fx nx
    exact ⟨l,_,r,tile,by simp [Cell.nodes]⟩

end Packing.Decomp
