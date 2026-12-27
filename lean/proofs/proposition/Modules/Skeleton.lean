import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Tactic.ByContra

/-! The blocks between triangles with three external edges. -/
namespace Packing

inductive Cell (V : Type) where
  | one (v : V)
  | tri (a b c : V)
  deriving DecidableEq

variable {V : Type}

def Cell.left : Cell V → V
  | .one a | .tri a _ _ => a

def Cell.right : Cell V → V
  | .one a | .tri _ _ a => a

def Cell.nodes : Cell V → List V
  | .one a => [a]
  | .tri a b c => [a,b,c]

def leftEnd (L : List (Cell V)) (r : Option V) : Option V :=
  match L with
  | [] => r
  | b :: _ => some b.left

def rightEnd (L : List (Cell V)) (l : Option V) : Option V :=
  match L with
  | [] => l
  | b :: t => rightEnd t (some b.right)

def Local (G : SimpleGraph V) (l : Option V) (b : Cell V) (r : Option V) : Prop :=
  ∀ x ∈ b.nodes, ∀ y, G.Adj x y ↔
    (x ≠ y ∧ y ∈ b.nodes) ∨ (x = b.left ∧ l = some y) ∨ (x = b.right ∧ r = some y)

def Along (G : SimpleGraph V) (l : Option V) (L : List (Cell V)) (r : Option V) : Prop :=
  match L with
  | [] => True
  | b :: t => Local G l b (leftEnd t r) ∧ Along G (some b.right) t r

structure Strip (V : Type) where
  cells : List (Cell V)
  l : Option V
  r : Option V
  deriving DecidableEq

def Strip.nodes (s : Strip V) := s.cells.flatMap Cell.nodes

def Full (T : Finset (Finset V)) (x : V) : Prop := ∃ t ∈ T, x ∈ t

def Strip.openEnds (T : Finset (Finset V)) (s : Strip V) : Prop :=
  (∀ x, s.l = some x → Full T x) ∧ (∀ x, s.r = some x → Full T x) ∧
  (∀ x, s.l = some x → s.r ≠ some x) ∧
  (s.l ≠ none → ∃ a t, s.cells = Cell.one a :: t) ∧
  (s.r ≠ none → ∃ a t, s.cells = t ++ [Cell.one a])

def Strip.closed (s : Strip V) : Prop :=
  s.l = rightEnd s.cells none ∧ s.r = leftEnd s.cells none ∧
  3 ≤ s.nodes.length

structure Schema (G : SimpleGraph V) (T : Finset (Finset V)) (P : Finset (Strip V))
    (out : V → V) : Prop where
  td : (↑T : Set (Finset V)).PairwiseDisjoint id
  ts : ∀ t ∈ T, t.card = 3
  extn : ∀ t ∈ T, ∀ x ∈ t, ¬ Full T (out x)
  adj : ∀ t ∈ T, ∀ x ∈ t, ∀ y, G.Adj x y ↔ (x ≠ y ∧ y ∈ t) ∨ y = out x
  cover : ∀ x, ¬ Full T x → ∃ s ∈ P, x ∈ s.nodes
  disj : ∀ s ∈ P, ∀ x ∈ s.nodes, ¬ Full T x
  uniq : ∀ s ∈ P, ∀ t ∈ P, ∀ x ∈ s.nodes, x ∈ t.nodes → s = t
  nonempty : ∀ s ∈ P, s.cells ≠ []
  nodup : ∀ s ∈ P, s.nodes.Nodup
  along : ∀ s ∈ P, Along G s.l s.cells s.r
  ends : ∀ s ∈ P, s.openEnds T ∨ s.closed

end Packing

/-! Concatenation and reversal of block sequences. -/
namespace Packing

variable {V : Type} {G : SimpleGraph V} {l r : Option V} {L A B : List (Cell V)}

def Cell.rev : Cell V → Cell V
  | .one v => .one v
  | .tri a b c => .tri c b a

def revCells (L : List (Cell V)) := L.reverse.map Cell.rev

@[simp] theorem Cell.rev_left (b : Cell V) : b.rev.left = b.right := by cases b <;> rfl
@[simp] theorem Cell.rev_right (b : Cell V) : b.rev.right = b.left := by cases b <;> rfl
@[simp] theorem Cell.rev_nodes (b : Cell V) : b.rev.nodes = b.nodes.reverse := by cases b <;> rfl
@[simp] theorem Cell.rev_rev (b : Cell V) : b.rev.rev = b := by cases b <;> rfl

@[simp] theorem revCells_nil : revCells ([] : List (Cell V)) = [] := rfl

@[simp] theorem revCells_cons (b : Cell V) (L : List (Cell V)) :
    revCells (b :: L) = revCells L ++ [b.rev] := by simp [revCells]

@[simp] theorem revCells_append (A B : List (Cell V)) :
    revCells (A ++ B) = revCells B ++ revCells A := by simp [revCells]

@[simp] theorem revCells_revCells (L : List (Cell V)) : revCells (revCells L) = L := by
  induction L with
  | nil => rfl
  | cons b t ih => simp [ih]

@[simp] theorem flat_revCells (L : List (Cell V)) :
    (revCells L).flatMap Cell.nodes = (L.flatMap Cell.nodes).reverse := by
  induction L with
  | nil => rfl
  | cons b t ih => simp [ih]

@[simp] theorem leftEnd_append (A B : List (Cell V)) (r : Option V) :
    leftEnd (A ++ B) r = leftEnd A (leftEnd B r) := by cases A <;> rfl

@[simp] theorem rightEnd_append (A B : List (Cell V)) (l : Option V) :
    rightEnd (A ++ B) l = rightEnd B (rightEnd A l) := by
  induction A generalizing l with
  | nil => rfl
  | cons b t ih => exact ih _

@[simp] theorem leftEnd_revCells (L : List (Cell V)) (l : Option V) :
    leftEnd (revCells L) l = rightEnd L l := by
  induction L generalizing l with
  | nil => rfl
  | cons b t ih => rw [revCells_cons, leftEnd_append, ih]; simp [rightEnd, leftEnd]

@[simp] theorem rightEnd_revCells (L : List (Cell V)) (r : Option V) :
    rightEnd (revCells L) r = leftEnd L r := by
  cases L <;> simp [leftEnd, rightEnd]

theorem along_append : Along G l (A ++ B) r ↔
    Along G l A (leftEnd B r) ∧ Along G (rightEnd A l) B r := by
  induction A generalizing l with
  | nil => simp [Along, rightEnd]
  | cons b t ih => simp only [List.cons_append, Along, leftEnd_append, ih, rightEnd, and_assoc]

theorem Local.rev {b : Cell V} (h : Local G l b r) : Local G r b.rev l := by
  intro x hx y
  simp only [Cell.rev_nodes, List.mem_reverse] at hx
  rw [h x hx y, Cell.rev_nodes, List.mem_reverse, Cell.rev_left, Cell.rev_right]
  exact or_congr_right or_comm

theorem Along.rev (h : Along G l L r) : Along G r (revCells L) l := by
  induction L generalizing l with
  | nil => trivial
  | cons b t ih =>
    rw [Along] at h
    rw [revCells_cons, along_append, rightEnd_revCells]
    simpa only [Along, leftEnd, Cell.rev_left, and_true] using And.intro (ih h.2) h.1.rev

end Packing

/-! Short chains are a partial matching on the external ports. -/
namespace Packing

variable {V : Type}
def Short (T : Finset (Finset V)) (R : V → V → ℕ → Prop) : Prop :=
  (∀ x y k, R x y k → R y x k) ∧
  (∀ x y k, R x y k → Full T x ∧ x ≠ y ∧ 1 ≤ k ∧ k ≤ 3) ∧
  (∀ x y k z j, R x y k → R x z j → y = z ∧ k = j)

def Ordinary (T : Finset (Finset V)) (c : V → Fin 5) (x : V) : Prop :=
  ∀ t ∈ T, x ∈ t → ∀ z ∈ t, c z ≠ 4

structure Plan (T : Finset (Finset V)) (R : V → V → ℕ → Prop)
    (c e : V → Fin 5) : Prop where
  inj : ∀ t ∈ T, Set.InjOn c ↑t
  avoid : ∀ t ∈ T, ∀ x ∈ t, ∀ y ∈ t, e x ≠ c y
  single : ∀ t ∈ T, ∀ x ∈ t, ∀ y ∈ t, e x = 4 → e y = 4 → x = y
  loose : ∀ x, Full T x → (∀ y k, ¬ R x y k) → Ordinary T c x ∧ e x = 3
  one : ∀ x y, R x y 1 → Ordinary T c x ∧ e x ≠ 4 ∧ e x = e y ∧ c x ≠ c y
  two : ∀ x y, R x y 2 → e x ≠ e y ∧ e x ≠ c y ∧
    (e x = 4 → Ordinary T c y) ∧ (c x = 4 → c y ≠ 4)
  three : ∀ x y, R x y 3 → e x ≠ e y ∧ (e x = 4 → Ordinary T c y) ∧
    ∃ m : Fin 5, m ≠ 4 ∧ m ≠ e x ∧ m ≠ e y ∧ m ≠ c x ∧ m ≠ c y

end Packing

/-! Boundaries of strips and the induced matching of short strips. -/
namespace Packing
variable {V : Type} {G : SimpleGraph V} {L : List (Cell V)} {l r : Option V}
  {T : Finset (Finset V)} {P : Finset (Strip V)} {out : V → V}
  {s : Strip V} {x y z : V}

theorem Cell.left_mem (a : Cell V) : a.left ∈ a.nodes := by
  cases a <;> simp [Cell.left, Cell.nodes]

theorem Cell.right_mem (a : Cell V) : a.right ∈ a.nodes := by
  cases a <;> simp [Cell.right, Cell.nodes]

theorem left_mem_of_end (h : leftEnd L r = some y) : y ∈ L.flatMap Cell.nodes ∨ r = some y := by
  cases L with
  | nil => exact .inr h
  | cons a t =>
    have : a.left = y := Option.some.inj h
    subst y
    exact .inl (List.mem_append_left _ a.left_mem)

theorem right_mem_of_end (h : rightEnd L l = some y) : y ∈ L.flatMap Cell.nodes ∨ l = some y := by
  rw [← leftEnd_revCells] at h
  simpa using left_mem_of_end h

theorem Along.adj_cases (ha : Along G l L r) (hx : x ∈ L.flatMap Cell.nodes) (h : G.Adj x y) :
    y ∈ L.flatMap Cell.nodes ∨ l = some y ∨ r = some y := by
  induction L generalizing l with
  | nil => simp at hx
  | cons a t ih =>
    rw [List.flatMap_cons, List.mem_append] at hx ⊢
    rw [Along] at ha
    rcases hx with hx | hx
    · rcases (ha.1 x hx y).mp h with h' | h' | h'
      · exact .inl (.inl h'.2)
      · exact .inr (.inl h'.2)
      · exact (left_mem_of_end h'.2).elim (fun h => .inl (.inr h)) (fun h => .inr (.inr h))
    · rcases ih ha.2 hx with h' | h' | h'
      · exact .inl (.inr h')
      · exact .inl (.inl (Option.some.inj h' ▸ a.right_mem))
      · exact .inr (.inr h')

def Touch (s : Strip V) (x : V) := s.l = some x ∨ s.r = some x

def Joins (s : Strip V) (x y : V) :=
  (s.l = some x ∧ s.r = some y) ∨ (s.l = some y ∧ s.r = some x)

def Links (T : Finset (Finset V)) (P : Finset (Strip V)) (x y : V) (k : ℕ) : Prop :=
  ∃ s ∈ P, s.openEnds T ∧ Joins s x y ∧ s.nodes.length = k ∧ k ≤ 3

theorem within_strip (ha : Along G s.l s.cells s.r)
    (he : s.openEnds T ∨ s.closed) (hx : x ∈ s.nodes) (hy : ¬ Full T y) (ha' : G.Adj x y) :
    y ∈ s.nodes := by
  rcases ha.adj_cases hx ha' with h | h | h
  · exact h
  · rcases he with ho | hc
    · exact (hy (ho.1 y h)).elim
    · exact (right_mem_of_end (hc.1.symm.trans h)).resolve_right (by simp)
  · rcases he with ho | hc
    · exact (hy (ho.2.1 y h)).elim
    · exact (left_mem_of_end (hc.2.1.symm.trans h)).resolve_right (by simp)

namespace Schema
variable (d : Schema G T P out)
include d

theorem outside (hx : Full T x) : ¬ Full T (out x) := by
  obtain ⟨t, ht, hx⟩ := hx
  exact d.extn t ht x hx

theorem edge (hx : Full T x) : G.Adj x (out x) := by
  obtain ⟨t, ht, hx⟩ := hx
  exact (d.adj t ht x hx _).mpr (.inr rfl)

theorem external (hx : Full T x) (hy : ¬ Full T y) (ha : G.Adj x y) : y = out x := by
  obtain ⟨t, ht, hx⟩ := hx
  exact ((d.adj t ht x hx y).mp ha).resolve_left (fun h => hy ⟨t, ht, h.2⟩)

theorem within (hs : s ∈ P) (hx : x ∈ s.nodes) (hy : ¬ Full T y) (ha : G.Adj x y) :
    y ∈ s.nodes := within_strip (d.along s hs) (d.ends s hs) hx hy ha

theorem isOpen (hs : s ∈ P) (hx : Full T x) (h : Touch s x) : s.openEnds T := by
  refine (d.ends s hs).resolve_right fun hc => d.disj s hs x ?_ hx
  rcases h with h | h
  · exact (right_mem_of_end (hc.1.symm.trans h)).resolve_right (by simp)
  · exact (left_mem_of_end (hc.2.1.symm.trans h)).resolve_right (by simp)

theorem left_out (hs : s ∈ P) (hx : Full T x) (h : s.l = some x) :
    leftEnd s.cells none = some (out x) := by
  have ha := d.along s hs
  have hne := d.nonempty s hs
  have hdis := d.disj s hs
  unfold Strip.nodes at hdis
  cases e : s.cells with
  | nil => contradiction
  | cons b t =>
    rw [e, Along] at ha
    rw [e] at hdis
    exact congrArg some (d.external hx (hdis b.left (List.mem_append_left _ b.left_mem))
      (((ha.1 b.left b.left_mem x).mpr (.inr (.inl ⟨rfl, h⟩))).symm))

theorem right_out (hs : s ∈ P) (hx : Full T x) (h : s.r = some x) :
    rightEnd s.cells none = some (out x) := by
  rw [← leftEnd_revCells]
  have ha := (d.along s hs).rev
  have hn : revCells s.cells ≠ [] := fun e => d.nonempty s hs (by
    simpa using congrArg revCells e)
  have hdis : ∀ z ∈ (revCells s.cells).flatMap Cell.nodes, ¬ Full T z := by
    simpa [Strip.nodes] using d.disj s hs
  cases e : revCells s.cells with
  | nil => contradiction
  | cons b t =>
    rw [e, Along] at ha
    rw [e] at hdis
    exact congrArg some (d.external hx (hdis b.left (List.mem_append_left _ b.left_mem))
      (((ha.1 b.left b.left_mem x).mpr (.inr (.inl ⟨rfl, h⟩))).symm))

theorem touch (hs : s ∈ P) (hx : Full T x) : Touch s x ↔ out x ∈ s.nodes := by
  constructor
  · rintro (h | h)
    · exact (left_mem_of_end (d.left_out hs hx h)).resolve_right (by simp)
    · exact (right_mem_of_end (d.right_out hs hx h)).resolve_right (by simp)
  · intro h
    exact ((d.along s hs).adj_cases h (d.edge hx).symm).resolve_left
      (fun p => d.disj s hs x p hx)

end Schema
end Packing

/-! Each full port is incident to just one strip. -/
namespace Packing
variable {V : Type} {G : SimpleGraph V} {T : Finset (Finset V)}
  {P : Finset (Strip V)} {out : V → V} {s : Strip V} {x y z : V}

theorem Joins.left (j : Joins s x y) : Touch s x :=
  j.elim (fun h => .inl h.1) (fun h => .inr h.2)

theorem Joins.symm (j : Joins s x y) : Joins s y x := Or.symm j

theorem Strip.openEnds.full (h : s.openEnds T) (hx : Touch s x) : Full T x :=
  hx.elim (h.1 _) (h.2.1 _)

theorem Strip.openEnds.different (h : s.openEnds T) (j : Joins s x y) : x ≠ y := by
  rintro rfl
  obtain ⟨a,b⟩ := j.elim id id
  exact h.2.2.1 x a b

theorem Touch.joins (hx : Touch s x) (hy : Touch s y) (ne : x ≠ y) : Joins s x y := by
  rcases hx with e|e <;> rcases hy with f|f
  · exact (ne (Option.some.inj (e.symm.trans f))).elim
  · exact .inl ⟨e,f⟩
  · exact .inr ⟨f,e⟩
  · exact (ne (Option.some.inj (e.symm.trans f))).elim

namespace Schema
variable (d : Schema G T P out)
include d

theorem short : Short T (Links T P) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro x y k ⟨s,hs,o,j,e,b⟩
    exact ⟨s,hs,o,j.symm,e,b⟩
  · rintro x y k ⟨s,hs,o,j,rfl,b⟩
    have h := o.full j.left
    refine ⟨h,o.different j,?_,b⟩
    exact List.length_pos_of_mem ((d.touch hs h).mp j.left)
  · rintro x y k z i ⟨s,hs,o,j,rfl,_⟩ ⟨t,ht,u,f,rfl,_⟩
    have h := o.full j.left
    obtain rfl := d.uniq _ hs _ ht _ ((d.touch hs h).mp j.left) ((d.touch ht h).mp f.left)
    have := o.different j
    refine ⟨?_,rfl⟩
    unfold Joins at j f
    grind

theorem no_link (hs : s ∈ P) (hx : Full T x) (ht : Touch s x)
    (hn : s.l = none ∨ s.r = none ∨ 3 < s.nodes.length) :
    ∀ y k, ¬ Links T P x y k := by
  rintro y k ⟨t, h, _, j, rfl, b⟩
  obtain rfl := d.uniq _ hs _ h _ ((d.touch hs hx).mp ht) ((d.touch h hx).mp j.left)
  unfold Joins at j
  grind

end Schema
end Packing
