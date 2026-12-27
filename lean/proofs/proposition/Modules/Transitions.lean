import Assembly

/-! A boundary state records the ordered colours on the edge crossing a cut.
A transition writes one block. The extra index counts uses of colour 4. -/
namespace Packing
abbrev Color := Fin 5

def Trip (a b c : Color) : Prop := a ≠ b ∧ b ≠ c ∧ a ≠ c

def Quad (a b c d : Color) : Prop :=
  Trip b c d ∧ a ≠ b ∧ a ≠ c ∧ a ≠ d

def fee (a : Color) : ℕ := if a = 4 then 1 else 0

variable {V : Type}
inductive Flow : List (Cell V) → Color → Color → Color → Color → ℕ → Prop
  | nil (a b : Color) : Flow [] a b a b 0
  | one {x : V} {L : List (Cell V)} {a b c d e : Color} {n : ℕ}
      (h : Trip a b c) (t : Flow L b c d e n) :
      Flow (.one x :: L) a b d e (fee b + n)
  | tri {x y z : V} {L : List (Cell V)} {a b c d e u v : Color} {n : ℕ}
      (h : Quad a b c d) (k : Quad e b c d) (t : Flow L d e u v n) :
      Flow (.tri x y z :: L) a b u v (fee b + fee c + fee d + n)

variable {A B L : List (Cell V)} {a b c d e u v : Color} {n m : ℕ}

theorem Trip.rev (t : Trip a b c) : Trip c b a :=
  ⟨t.2.1.symm, t.1.symm, t.2.2.symm⟩

theorem Quad.rev (q : Quad a b c d) : Quad a d c b :=
  ⟨q.1.rev, q.2.2.2, q.2.2.1, q.2.1⟩

namespace Flow

theorem join (f : Flow A a b c d n) (g : Flow B c d u v m) :
    Flow (A ++ B) a b u v (n+m) := by
  induction f with
  | nil => simpa using g
  | one h _ ih => rw [List.cons_append, Nat.add_assoc]; exact .one h (ih g)
  | tri h k _ ih => rw [List.cons_append, Nat.add_assoc]; exact .tri h k (ih g)

theorem atom (x : V) (t : Trip a b c) :
    Flow [.one x] a b b c (fee b) := .one t (.nil ..)

theorem triangle (x y z : V) (h : Quad a b c d) (k : Quad e b c d) :
    Flow [.tri x y z] a b d e (fee b + fee c + fee d) := .tri h k (.nil ..)

theorem rev (f : Flow L a b c d n) : Flow (revCells L) d c b a n := by
  induction f with
  | nil => exact .nil ..
  | one h _ ih =>
    rw [revCells_cons, Nat.add_comm]
    exact ih.join (atom _ h.rev)
  | @tri x y z _ _ b c d _ _ _ n h k _ ih =>
    rw [revCells_cons, show fee b + fee c + fee d + n = n + (fee d + fee c + fee b) by omega]
    exact ih.join (triangle z y x k.rev h.rev)

theorem split (f : Flow (A ++ B) a b c d n) :
    ∃ u v i j, Flow A a b u v i ∧ Flow B u v c d j ∧ n = i+j := by
  induction A generalizing a b n with
  | nil => exact ⟨a,b,0,n,.nil ..,f,by omega⟩
  | cons t A ih =>
    rw [List.cons_append] at f
    cases f with
    | one h g =>
      obtain ⟨u,v,i,j,g',r,rfl⟩ := ih g
      exact ⟨u,v,_,j,.one h g',r,by omega⟩
    | tri h k g =>
      obtain ⟨u,v,i,j,g',r,rfl⟩ := ih g
      exact ⟨u,v,_,j,.tri h k g',r,by omega⟩

theorem rotate (f : Flow (A ++ B) a b a b n) :
    ∃ u v, Flow (B ++ A) u v u v n := by
  obtain ⟨u,v,i,j,p,q,rfl⟩ := f.split
  exact ⟨u,v,by rw [Nat.add_comm]; exact q.join p⟩

end Flow
end Packing

/-!
Realize a sequence of transitions on a strip. A transition chooses
colours on a block and certifies injectivity on every closed
neighbourhood centred there. The fee is additive across cuts.
-/
namespace Packing
namespace Flow
variable {V : Type} {L : List (Cell V)} {A : Cell V}
  {a b c d e u v : Color} {n m : ℕ} {g f : V → Color} {x y z : V}

private def Reads (f : V → Color) (l : Option V) (a : Color) : Prop :=
  ∀ x, l = some x → f x = a

private def Agrees (S : List V) (f g : V → Color) : Prop := ∀ x ∈ S, f x = g x

private def bill (S : List V) (g : V → Color) : ℕ := (S.map fun x => fee (g x)).sum

private lemma positive {S : List V} (hx : x ∈ S) (eq : g x = 4) : 0 < bill S g := by
  induction S with
  | nil => contradiction
  | cons y ys ih =>
    simp only [bill, List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hx with rfl | hy
    · simp [fee,eq]
    · have pos := ih hy
      unfold bill at pos
      omega

private lemma sparse {S : List V} (le : bill S g ≤ 1) : Sparse S g := by
  induction S with
  | nil => simp [Sparse]
  | cons z zs ih =>
    have cost : bill (z :: zs) g = fee (g z) + bill zs g := by simp [bill]
    rw [cost] at le
    have no (w) (hw : w ∈ zs) (hz : g z = 4) (h : g w = 4) : False := by
      have pos := positive hw h
      rw [show fee (g z) = 1 by simp [fee,hz]] at le
      omega
    intro x hx y hy gx gy
    rcases List.mem_cons.mp hx with rfl | mx <;> rcases List.mem_cons.mp hy with rfl | my
    · rfl
    · exact (no y my gx gy).elim
    · exact (no x mx gy gx).elim
    · exact ih (by omega) x mx y my gx gy

private structure Step (A : Cell V) (a b c d : Color) (n : ℕ) (g : V → Color) : Prop where
  cost : bill A.nodes g = n
  first : g A.left = b
  last : g A.right = c
  square : ∀ (G : SimpleGraph V) (l r : Option V), Local G l A r →
    ∀ f : V → Color, Agrees A.nodes f g → Reads f l a → Reads f r d →
    ∀ x ∈ A.nodes, SquareAt G f x

private structure Record (L : List (Cell V)) (a b c d : Color) (n : ℕ) (g : V → Color) : Prop where
  cost : bill (L.flatMap Cell.nodes) g = n
  first : ∀ f : V → Color, Agrees (L.flatMap Cell.nodes) f g →
    ∀ r, Reads f r d → Reads f (leftEnd L r) b
  last : ∀ f : V → Color, Agrees (L.flatMap Cell.nodes) f g →
    ∀ l, Reads f l a → Reads f (rightEnd L l) c
  square : ∀ (G : SimpleGraph V) (l r : Option V), Along G l L r →
    ∀ f : V → Color, Agrees (L.flatMap Cell.nodes) f g → Reads f l a → Reads f r d →
    ∀ x ∈ L.flatMap Cell.nodes, SquareAt G f x

private lemma bill_eq {S : List V} (h : Agrees S f g) : bill S f = bill S g := by
  unfold bill
  exact congrArg List.sum (List.map_congr_left (fun x hx => congrArg fee (h x hx)))

private theorem combine {j : V → Color} (p : Step A a b c d n g)
    (q : Record L c d u v m j) (nd : ((A :: L).flatMap Cell.nodes).Nodup) :
    ∃ k : V → Color, Record (A :: L) a b u v (n + m) k := by
  classical
  rw [List.flatMap_cons, List.nodup_append] at nd
  let k := fun x => if x ∈ A.nodes then g x else j x
  have kg : Agrees A.nodes k g := fun x hx => ite_eq_left hx
  have kj : Agrees (L.flatMap Cell.nodes) k j :=
    fun x hx => ite_eq_right (fun ha => nd.2.2 x ha x hx rfl)
  have head (f) (h : Agrees ((A :: L).flatMap Cell.nodes) f k) : Agrees A.nodes f g :=
    fun x hx => (h x (List.mem_append_left _ hx)).trans (kg x hx)
  have tail (f) (h : Agrees ((A :: L).flatMap Cell.nodes) f k) :
      Agrees (L.flatMap Cell.nodes) f j :=
    fun x hx => (h x (List.mem_append_right _ hx)).trans (kj x hx)
  have right (f) (h : Agrees ((A :: L).flatMap Cell.nodes) f k) : Reads f (some A.right) c := by
    intro x hx
    rw [← Option.some.inj hx]
    exact (head f h _ A.right_mem).trans p.last
  refine ⟨k,?_,?_,?_,?_⟩
  · rw [List.flatMap_cons,
      show ∀ S U, bill (S ++ U) k = bill S k + bill U k by intros; simp [bill],
      bill_eq kg, bill_eq kj, p.cost, q.cost]
  · intro f h r hr x hx
    rw [leftEnd] at hx
    rw [← Option.some.inj hx]
    exact (head f h _ A.left_mem).trans p.first
  · intro f h l hl
    exact q.last f (tail f h) _ (right f h)
  · intro G l r al f h hl hr x hx
    rw [Along] at al
    rcases List.mem_append.mp hx with ha | ht
    · exact p.square _ _ _ al.1 f (head f h) hl (q.first f (tail f h) _ hr) x ha
    · exact q.square _ _ _ al.2 f (tail f h) (right f h) hr x ht

private lemma single (x : V) (h : Trip a b c) :
    Step (.one x) a b b c (fee b) (fun _ => b) := by
  refine ⟨by simp [Cell.nodes,bill],rfl,rfl,?_⟩
  intro G l r loc f same hl hr i hi
  have fx : f x = b := same x (by simp [Cell.nodes])
  simp [Cell.nodes] at hi
  subst i
  have cases' (w) (hw : w = x ∨ G.Adj x w) : w = x ∨ l = some w ∨ r = some w := by
    rcases hw with h' | h'
    · exact .inl h'
    · rcases (loc x (by simp [Cell.nodes]) w).mp h' with k | k | k
      · exact .inl (by simpa [Cell.nodes] using k.2)
      · exact .inr (.inl k.2)
      · exact .inr (.inr k.2)
  intro i j hi hj eq
  rcases cases' i hi with fi | fi | fi <;> rcases cases' j hj with fj | fj | fj
  · exact fi.trans fj.symm
  · rw [fi,fx,hl _ fj] at eq
    exact (h.1 eq.symm).elim
  · rw [fi,fx,hr _ fj] at eq
    exact (h.2.1 eq).elim
  · rw [hl _ fi,fj,fx] at eq
    exact (h.1 eq).elim
  · exact Option.some.inj (fi.symm.trans fj)
  · rw [hl _ fi,hr _ fj] at eq
    exact (h.2.2 eq).elim
  · rw [hr _ fi,fj,fx] at eq
    exact (h.2.1 eq.symm).elim
  · rw [hr _ fi,hl _ fj] at eq
    exact (h.2.2 eq.symm).elim
  · exact Option.some.inj (fi.symm.trans fj)

private lemma quad_safe {G : SimpleGraph V} {l : Option V} {w : V}
    (fx : f x = b) (fy : f y = c) (fz : f z = d)
    (h : Quad a b c d) (hl : Reads f l a)
    (near : ∀ i, w = i ∨ G.Adj w i → i ∈ [x,y,z] ∨ l = some i) : SquareAt G f w := by
  have diff (i) (hi : i ∈ [x,y,z]) : a ≠ f i := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with hi | hi | hi <;> subst i
    · rw [fx]; exact h.2.1
    · rw [fy]; exact h.2.2.1
    · rw [fz]; exact h.2.2.2
  intro i j hi hj eq
  rcases near i (hi.imp Eq.symm id) with mi | li <;>
    rcases near j (hj.imp Eq.symm id) with mj | lj
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at mi mj
    rcases mi with mi | mi | mi <;> rcases mj with mj | mj | mj <;> subst i <;> subst j
    · rfl
    · rw [fx,fy] at eq; exact (h.1.1 eq).elim
    · rw [fx,fz] at eq; exact (h.1.2.2 eq).elim
    · rw [fy,fx] at eq; exact (h.1.1 eq.symm).elim
    · rfl
    · rw [fy,fz] at eq; exact (h.1.2.1 eq).elim
    · rw [fz,fx] at eq; exact (h.1.2.2 eq.symm).elim
    · rw [fz,fy] at eq; exact (h.1.2.1 eq.symm).elim
    · rfl
  · rw [hl j lj] at eq
    exact (diff i mi eq.symm).elim
  · rw [hl i li] at eq
    exact (diff j mj eq).elim
  · exact Option.some.inj (li.symm.trans lj)

private lemma triple (h : Quad a b c d) (k : Quad e b c d) (nd : [x,y,z].Nodup) :
    ∃ g : V → Color, Step (.tri x y z) a b d e (fee b + fee c + fee d) g := by
  classical
  simp at nd
  let g := fun i => if i = x then b else if i = y then c else d
  have gx : g x = b := by simp [g]
  have gy : g y = c := by simp [g,Ne.symm nd.1.1]
  have gz : g z = d := by simp [g,Ne.symm nd.1.2,Ne.symm nd.2]
  refine ⟨g,by simp [bill, Cell.nodes, gx, gy, gz, Nat.add_assoc], gx, gz, ?_⟩
  intro G l r loc f same hl hr w hw
  have fx := (same x (by simp [Cell.nodes])).trans gx
  have fy := (same y (by simp [Cell.nodes])).trans gy
  have fz := (same z (by simp [Cell.nodes])).trans gz
  have cases' (i) (hi : w = i ∨ G.Adj w i) :
      i ∈ [x,y,z] ∨ (w = x ∧ l = some i) ∨ (w = z ∧ r = some i) := by
    rcases hi with eq | adj
    · exact .inl (eq ▸ hw)
    · exact ((loc w hw i).mp adj).imp And.right id
  by_cases wz : w = z
  · apply quad_safe fx fy fz k hr
    intro i hi
    rcases cases' i hi with m | p | p
    · exact .inl m
    · exact (nd.1.2 (p.1.symm.trans wz)).elim
    · exact .inr p.2
  · apply quad_safe fx fy fz h hl
    intro i hi
    rcases cases' i hi with m | p | p
    · exact .inl m
    · exact .inr p.2
    · exact (wz p.1).elim

private theorem write (h : Flow L a b c d n) (nd : (L.flatMap Cell.nodes).Nodup) :
    ∃ g, Record L a b c d n g := by
  induction h with
  | nil =>
    exact ⟨fun _ => 0,by simp [bill],fun _ _ _ t => t,fun _ _ _ t => t,
      fun _ _ _ _ _ _ _ _ _ x => (List.not_mem_nil x).elim⟩
  | one h _ ih =>
    obtain ⟨g,rec'⟩ := ih (List.nodup_append.mp nd).2.1
    exact combine (single _ h) rec' nd
  | tri h k _ ih =>
    obtain ⟨g,rec'⟩ := ih (List.nodup_append.mp nd).2.1
    obtain ⟨j,p⟩ := triple h k (List.nodup_append.mp nd).1
    exact combine p rec' nd

theorem realize (h : Flow L a b c d n) (hn : n ≤ 1) (nd : (L.flatMap Cell.nodes).Nodup)
    (ne : L ≠ []) :
    ∃ g : V → Color, Sparse (L.flatMap Cell.nodes) g ∧
      (∀ x ∈ L.flatMap Cell.nodes, g x = 4 → 0 < n) ∧
      (∀ x, leftEnd L none = some x → g x = b) ∧
      (∀ y, rightEnd L none = some y → g y = c) ∧
      (∀ (G : SimpleGraph V) (l r : Option V), Along G l L r → ∀ f : V → Color,
        (∀ x ∈ L.flatMap Cell.nodes, f x = g x) →
        (∀ x, l = some x → f x = a) → (∀ x, r = some x → f x = d) →
        ∀ x ∈ L.flatMap Cell.nodes, SquareAt G f x) := by
  obtain ⟨_,_,rfl⟩ := List.exists_cons_of_ne_nil ne
  obtain ⟨g,p⟩ := write h nd
  exact ⟨g,sparse (p.cost.le.trans hn),fun _ hx he => p.cost ▸ positive hx he,
    p.first g (fun _ _ => rfl) none (by simp [Reads]),
    p.last g (fun _ _ => rfl) none (by simp [Reads]),p.square⟩

end Flow
end Packing
