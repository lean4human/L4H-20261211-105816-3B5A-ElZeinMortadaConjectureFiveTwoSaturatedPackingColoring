import Junctions

/-! Local colour choices at a selected triangle. Outside it, the first
vertex has the omitted colour i. On the other side, that role is taken
by colour three. -/

namespace Packing.Hubs

structure Fit (k : ℕ) (a : Fin 5) (i : Fin 3) (c : Fin 5) : Prop where
  three : c ≠ 3
  missing : c ≠ inc i
  two : k = 2 → inc i ≠ a ∧ (c = 4 → a ≠ 4)
  matchAt : k = 3 → c = 4 ∨ a = inc i ∨ c = a

def Trio (k : ℕ) (x : Fin 5) (l : ℕ) (y : Fin 5) (n : ℕ) (z : Fin 5) : Prop :=
  ∃ i : Fin 3, ∃ a b c : Fin 5,
    a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ Fit k x i a ∧ Fit l y i b ∧ Fit n z i c

variable {k l n : ℕ} {x y z : Fin 5} {i a b c : Fin 3}

theorem Trio.turn (ok : Trio k x l y n z) : Trio l y n z k x := by
  obtain ⟨i, r, s, t, rs, rt, st, hr, hs, ht⟩ := ok
  exact ⟨i, s, t, r, st, rs.symm, rt.symm, hs, ht, hr⟩

theorem inc_ne (ab : a ≠ b) : inc a ≠ inc b := fun eq => ab (inc_inj eq)

theorem inc_ne_three (i : Fin 3) : inc i ≠ 3 := ne_of_lt (inc_lt i)

theorem inc_ne_four (i : Fin 3) : inc i ≠ 4 :=
  ne_of_lt ((inc_lt i).trans (by decide))

theorem fit_two (ia : i ≠ a) (bi : b ≠ i) : Fit 2 (inc a) i (inc b) :=
  ⟨inc_ne_three _, inc_ne bi, fun _ => ⟨inc_ne ia, fun _ => inc_ne_four a⟩,
    fun h => by omega⟩

theorem fit_four (a i : Fin 3) : Fit 3 (inc a) i 4 :=
  ⟨by decide, (inc_ne_four _).symm, fun h => by omega, fun _ => .inl rfl⟩

theorem fit_three (bi : b ≠ i) (ok : a = i ∨ b = a) : Fit 3 (inc a) i (inc b) := by
  refine ⟨inc_ne_three _, inc_ne bi, fun h => by omega, fun _ => .inr ?_⟩
  exact ok.imp (congrArg inc) (congrArg inc)

theorem other_two (i : Fin 3) : ∃ a b : Fin 3, a ≠ i ∧ b ≠ i ∧ a ≠ b := by
  revert i
  decide

theorem outside (a b : Fin 3) : ∃ i : Fin 3, i ≠ a ∧ i ≠ b := by
  revert a b
  decide

private theorem ddd (bad : ¬(a ≠ b ∧ a ≠ c ∧ b ≠ c)) :
    Trio 2 (inc a) 2 (inc b) 2 (inc c) := by
  have spare : ∃ i : Fin 3, i ≠ a ∧ i ≠ b ∧ i ≠ c := by
    revert a b c
    decide
  obtain ⟨i, ia, ib, ic⟩ := spare
  obtain ⟨u, v, ui, vi, uv⟩ := other_two i
  refine ⟨i, inc u, inc v, 4, inc_ne uv, inc_ne_four _, inc_ne_four _,
    fit_two ia ui, fit_two ib vi, ?_⟩
  exact ⟨by decide, (inc_ne_four i).symm, fun _ => ⟨inc_ne ic, fun _ => inc_ne_four _⟩,
    fun h => by omega⟩

private theorem ddt (a b c : Fin 3) : Trio 2 (inc a) 2 (inc b) 3 (inc c) := by
  obtain ⟨i, ia, ib⟩ := outside a b
  obtain ⟨u, v, ui, vi, uv⟩ := other_two i
  exact ⟨i, inc u, inc v, 4, inc_ne uv, inc_ne_four _, inc_ne_four _,
    fit_two ia ui, fit_two ib vi, fit_four _ _⟩

private theorem dtt (a b c : Fin 3) : Trio 2 (inc a) 3 (inc b) 3 (inc c) := by
  obtain ⟨i, ia, ib⟩ := outside a b
  obtain ⟨u, ui, ub⟩ := outside i b
  exact ⟨i, inc u, inc b, 4, inc_ne ub, inc_ne_four _, inc_ne_four _,
    fit_two ia ui, fit_three ib.symm (.inr rfl), fit_four _ _⟩

private theorem same_three (a c : Fin 3) : Trio 3 (inc a) 3 (inc a) 3 (inc c) := by
  obtain ⟨u, v, ua, va, uv⟩ := other_two a
  exact ⟨a, inc u, inc v, 4, inc_ne uv, inc_ne_four _, inc_ne_four _,
    fit_three ua (.inl rfl), fit_three va (.inl rfl), fit_four _ _⟩

private theorem ttt (a b c : Fin 3) : Trio 3 (inc a) 3 (inc b) 3 (inc c) := by
  by_cases ab : a = b
  · subst b
    exact same_three _ _
  by_cases ac : a = c
  · subst c
    exact (same_three _ _).turn
  by_cases bc : b = c
  · subst c
    exact (same_three _ _).turn.turn
  exact ⟨c, inc a, inc b, 4, inc_ne ab, inc_ne_four _, inc_ne_four _,
    fit_three ac (.inr rfl), fit_three bc (.inr rfl), fit_four _ _⟩

theorem choose_trio (hk : k = 2 ∨ k = 3) (hl : l = 2 ∨ l = 3) (hn : n = 2 ∨ n = 3)
    (bad : k = 2 → l = 2 → n = 2 → ¬(a ≠ b ∧ a ≠ c ∧ b ≠ c)) :
    Trio k (inc a) l (inc b) n (inc c) := by
  rcases hk with rfl | rfl
  · rcases hl with rfl | rfl
    · rcases hn with rfl | rfl
      · exact ddd (bad rfl rfl rfl)
      · exact ddt _ _ _
    · rcases hn with rfl | rfl
      · exact (ddt _ _ _).turn
      · exact dtt _ _ _
  · rcases hl with rfl | rfl
    · rcases hn with rfl | rfl
      · exact (ddt _ _ _).turn.turn
      · exact (dtt _ _ _).turn.turn
    · rcases hn with rfl | rfl
      · exact (dtt _ _ _).turn
      · exact ttt _ _ _

end Packing.Hubs

/-! Determine three compatible colours on a selected triangle with no
chain returning to the same triangle. -/
namespace Packing.Hubs
open Finset

private def shift (a : Fin 3) : Fin 5 := if a = 0 then 4 else if a = 1 then 1 else 0

private theorem shift_ne {a b : Fin 3} (ne : a ≠ b) : shift a ≠ shift b := by
  revert a b
  decide

private theorem shift_fit (a : Fin 3) : Fit 2 (patch a) 2 (shift a) := by
  constructor
  · revert a
    decide
  · revert a
    decide
  · revert a
    decide
  · intro eq
    omega

variable {V : Type} [DecidableEq V] {T B : Finset (Finset V)} {R : V → V → ℕ → Prop}
  {f : Frame T R} {t : Finset V} {x y z : V} {a : V → Fin 3}

theorem inj_triple {W : Type} [DecidableEq W] {c : V → W}
    (eq : t = {x, y, z}) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (ab : c x ≠ c y) (ac' : c x ≠ c z) (bc : c y ≠ c z) : Set.InjOn c ↑t := by
  apply card_image_iff.mp
  simp [eq, xy, xz, yz, ab, ac', bc]

theorem Initial.trio (base : Initial f B a) (b : Chosen f B) (ht : t ∈ B)
    (no : ∀ w ∈ t, f.p w ∉ t) (eq : t = {x, y, z}) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) :
    Trio (f.k x) (ac f B a (f.p x)) (f.k y) (ac f B a (f.p y))
      (f.k z) (ac f B a (f.p z)) := by
  have xt : x ∈ t := by simp [eq]
  have yt : y ∈ t := by simp [eq]
  have zt : z ∈ t := by simp [eq]
  have inj := f.inj (b.deep _ ht)
  have uv : f.p x ≠ f.p y := fun e => xy (inj xt yt e)
  have uw : f.p x ≠ f.p z := fun e => xz (inj xt zt e)
  have vw : f.p y ≠ f.p z := fun e => yz (inj yt zt e)
  by_cases par : Parallel f t
  · have replace (w : V) (wt : w ∈ t) :
        ac f B a (f.p w) = patch (a (f.p w)) :=
      ac_patch _ ((b.mate_special ht wt).mpr par)
    rw [replace _ xt, replace _ yt, replace _ zt, par.1 _ xt, par.1 _ yt, par.1 _ zt]
    have good := base.proper _ par.2.2
    have all (w : V) (wt : w ∈ t) : f.p w ∈ t.image f.p := mem_image_of_mem _ wt
    exact ⟨2, shift (a (f.p x)), shift (a (f.p y)), shift (a (f.p z)),
      shift_ne (fun e => uv (good (all _ xt) (all _ yt) e)),
      shift_ne (fun e => uw (good (all _ xt) (all _ zt) e)),
      shift_ne (fun e => vw (good (all _ yt) (all _ zt) e)),
      shift_fit _, shift_fit _, shift_fit _⟩
  · have normal (w : V) (wt : w ∈ t) : ac f B a (f.p w) = inc (a (f.p w)) :=
      ac_normal _ (mt (b.mate_special ht wt).mp par)
    rw [normal _ xt, normal _ yt, normal _ zt]
    apply choose_trio (b.deep _ ht _ xt) (b.deep _ ht _ yt) (b.deep _ ht _ zt)
    intro kx ky kz same
    have all (w : V) (wt : w ∈ t) : f.k w = 2 := by
      rw [eq, mem_insert, mem_insert, mem_singleton] at wt
      rcases wt with rfl | rfl | rfl <;> assumption
    apply base.nonrainbow t ht all (fun tn => par ⟨all, no, tn⟩)
    exact inj_triple (by simp [eq]) uv uw vw same.1 same.2.1 same.2.2

end Packing.Hubs

/-! Handle selected triangles, including chains with both endpoints in
a single triangle. -/
namespace Packing.Hubs
open Finset
variable {V : Type} {T B : Finset (Finset V)} {R : V → V → ℕ → Prop}
  {f : Frame T R} {t : Finset V} {x y z : V} {a : V → Fin 3}

/-- On a returning chain, one endpoint gets colour four. On every
other chain, the two sides are coordinated by the omitted colour. -/
structure Paint (f : Frame T R) (A : V → Fin 5) (t : Finset V)
    (c e : V → Fin 5) (i : Fin 3) : Prop where
  inj : Set.InjOn c ↑t
  palette : ∀ x ∈ t, c x ≠ 3 ∧ c x ≠ inc i
  outside : ∀ x ∈ t, e x = 3 ∨ e x = inc i
  loop : ∀ x ∈ t, f.p x ∈ t → e x ≠ e (f.p x) ∧ (c x = 4 ∨ c (f.p x) = 4)
  face : ∀ x ∈ t, f.p x ∉ t → e x = inc i ∧ Fit (f.k x) (A (f.p x)) i (c x)

variable [DecidableEq V]

private theorem no_return (base : Initial f B a) (b : Chosen f B)
    (ht : t ∈ B) (no : ∀ w ∈ t, f.p w ∉ t) :
    ∃ c e i, Paint f (ac f B a) t c e i := by
  obtain ⟨x, y, z, xy, xz, yz, eq⟩ := card_eq_three.mp (f.ts _ (b.sub ht))
  obtain ⟨i, u, v, w, uv, uw, vw, hu, hv, hw⟩ := base.trio b ht no eq xy xz yz
  let c (l : V) := if l = x then u else if l = y then v else w
  have cx : c x = u := by simp [c]
  have cy : c y = v := by simp [c, xy.symm]
  have cz : c z = w := by simp [c, xz.symm, yz.symm]
  have all (l : V) (lt : l ∈ t) : Fit (f.k l) (ac f B a (f.p l)) i (c l) := by
    rw [eq, mem_insert, mem_insert, mem_singleton] at lt
    rcases lt with ex | ey | ez
    · rwa [ex, cx]
    · rwa [ey, cy]
    · rwa [ez, cz]
  refine ⟨c, fun _ => inc i, i, ?_, fun l hl => ⟨(all l hl).three, (all l hl).missing⟩,
    fun _ _ => .inr rfl, fun l hl bad => (no l hl bad).elim, fun l hl _ => ⟨rfl, all l hl⟩⟩
  exact inj_triple eq xy xz yz (by rwa [cx, cy]) (by rwa [cx, cz]) (by rwa [cy, cz])

/-- One slot remains after the returning chain has used two. If that
slot connects to a chain of length three, omit the opposite colour.
If it connects to one of length two, omit any different colour. -/
private theorem loop_slot {k : ℕ} (deep : k = 2 ∨ k = 3) (j : Fin 3) :
    ∃ i u v : Fin 3, u ≠ i ∧ v ≠ i ∧ u ≠ v ∧ Fit k (inc j) i (inc v) := by
  rcases deep with rfl | rfl
  · obtain ⟨i, ij, _⟩ := outside j j
    obtain ⟨u, v, ui, vi, uv⟩ := other_two i
    exact ⟨i, u, v, ui, vi, uv, fit_two ij vi⟩
  · obtain ⟨u, v, uj, vj, uv⟩ := other_two j
    exact ⟨j, u, v, uj, vj, uv, fit_three vj (.inl rfl)⟩

private theorem returning (a : V → Fin 3) (b : Chosen f B)
    (ht : t ∈ B) (xt : x ∈ t) (yt : y ∈ t) (px : f.p x = y) :
    ∃ c e i, Paint f (ac f B a) t c e i := by
  have pos := f.deep_pos (b.deep _ ht _ xt)
  have py : f.p y = x := by rw [← px, (f.flip pos).1]
  have xy : x ≠ y := px ▸ f.not_self pos
  obtain ⟨z, zx, zy, eq⟩ := Ports.third (f.ts _ (b.sub ht)) xt yt xy
  have zt : z ∈ t := by simp [eq]
  have pz : f.p z ∉ t := by
    have inj := f.inj (b.deep _ ht)
    rw [eq, mem_insert, mem_insert, mem_singleton]
    rintro (ex | ey | ez)
    · exact zy (inj zt yt (ex.trans py.symm))
    · exact zx (inj zt xt (ey.trans px.symm))
    · exact f.not_self (f.deep_pos (b.deep _ ht _ zt)) ez.symm
  have normal : ¬ Special f B (f.p z) := by
    intro sp
    exact ((b.mate_special ht zt).mp sp).2.1 _ xt (px.symm ▸ yt)
  obtain ⟨i, u, v, ui, vi, uv, fits⟩ := loop_slot (b.deep _ ht _ zt) (a (f.p z))
  let c (l : V) := if l = x then (4 : Fin 5) else if l = y then inc u else inc v
  let e (l : V) := if l = x then (3 : Fin 5) else inc i
  have cx : c x = 4 := by simp [c]
  have cy : c y = inc u := by simp [c, xy.symm]
  have cz : c z = inc v := by simp [c, zx, zy]
  have ex : e x = 3 := by simp [e]
  have ey : e y = inc i := by simp [e, xy.symm]
  have ez : e z = inc i := by simp [e, zx]
  have cases (l : V) (lt : l ∈ t) : l = x ∨ l = y ∨ l = z := by
    simpa only [eq, mem_insert, mem_singleton] using lt
  refine ⟨c, e, i, ?_, ?_, ?_, ?_, ?_⟩
  · apply inj_triple eq xy zx.symm zy.symm
    · rw [cx, cy]
      exact (inc_ne_four u).symm
    · rw [cx, cz]
      exact (inc_ne_four v).symm
    · rw [cy, cz]
      exact inc_ne uv
  · intro l lt
    rcases cases l lt with lx | ly | lz
    · rw [lx, cx]
      exact ⟨by decide, (inc_ne_four i).symm⟩
    · rw [ly, cy]
      exact ⟨inc_ne_three u, inc_ne ui⟩
    · rw [lz, cz]
      exact ⟨inc_ne_three v, inc_ne vi⟩
  · intro l _
    unfold e
    split
    · exact .inl rfl
    · exact .inr rfl
  · intro l lt pl
    rcases cases l lt with lx | ly | lz
    · rw [lx, px, ex, ey, cx]
      exact ⟨(inc_ne_three i).symm, .inl rfl⟩
    · rw [ly, py, ey, ex, cx]
      exact ⟨inc_ne_three i, .inr rfl⟩
    · exact (pz (lz ▸ pl)).elim
  · intro l lt pl
    rcases cases l lt with lx | ly | lz
    · exact (pl (by rw [lx, px]; exact yt)).elim
    · exact (pl (by rw [ly, py]; exact xt)).elim
    · rw [lz, ez, cz, ac_normal _ normal]
      exact ⟨rfl, fits⟩

theorem paint (base : Initial f B a) (b : Chosen f B) (ht : t ∈ B) :
    ∃ c e i, Paint f (ac f B a) t c e i := by
  by_cases ret : ∃ x ∈ t, f.p x ∈ t
  · obtain ⟨x, xt, yt⟩ := ret
    exact returning a b ht xt yt rfl
  · exact no_return base b ht (fun x xt yt => ret ⟨x, xt, yt⟩)

end Packing.Hubs

/-! Convert the local rules into symmetric compatibility conditions for
the two ends of each chain. -/
namespace Packing.Hubs
open Finset

/-- Colours u and v occur at the ports, r and s at the two outer
vertices of the chain. -/
structure Compatible (k : ℕ) (u v r s : Fin 5) : Prop where
  diff : r ≠ s
  two : k = 2 → r ≠ v ∧ s ≠ u ∧ (u = 4 → v ≠ 4)
  three : k = 3 → ∃ m : Fin 5, m ≠ 4 ∧ m ≠ r ∧ m ≠ s ∧ m ≠ u ∧ m ≠ v

variable {k : ℕ} {u v r s : Fin 5} {i : Fin 3}

theorem Compatible.swap (ok : Compatible k u v r s) : Compatible k v u s r := by
  refine ⟨ok.diff.symm, ?_, ?_⟩
  · intro hk
    obtain ⟨rv, su, uv⟩ := ok.two hk
    exact ⟨su, rv, fun ev eu => uv eu ev⟩
  · intro hk
    obtain ⟨m, m4, mr, ms, mu, mv⟩ := ok.three hk
    exact ⟨m, m4, ms, mr, mv, mu⟩

private theorem middle (u v : Fin 5) :
    ∃ m : Fin 5, m ≠ 4 ∧ m ≠ 3 ∧ m ≠ u ∧ m ≠ v := by
  have lt : ({4, 3, u, v} : Finset (Fin 5)).card < (univ : Finset (Fin 5)).card := by
    have h1 := card_insert_le (4 : Fin 5) {3, u, v}
    have h2 := card_insert_le (3 : Fin 5) {u, v}
    have h3 := card_le_two (a := u) (b := v)
    rw [card_univ, Fintype.card_fin]
    omega
  obtain ⟨m, _, hm⟩ := exists_mem_notMem_of_card_lt_card lt
  exact ⟨m, by simpa only [mem_insert, mem_singleton, not_or] using hm⟩

theorem both_normal (u3 : u ≠ 3) (u4 : u ≠ 4) (v4 : v ≠ 4) :
    Compatible k u v 4 3 := by
  refine ⟨by decide, fun _ => ⟨v4.symm, u3.symm, fun eq => (u4 eq).elim⟩, ?_⟩
  intro _
  obtain ⟨m, m4, m3, mu, mv⟩ := middle u v
  exact ⟨m, m4, m4, m3, mu, mv⟩

theorem Fit.compatible (h : Fit k v i u) : Compatible k u v (inc i) 3 := by
  refine ⟨inc_ne_three i, fun hk => ⟨(h.two hk).1, h.three.symm, (h.two hk).2⟩, ?_⟩
  intro hk
  rcases h.matchAt hk with hu | hv | eq
  · obtain ⟨m, m4, m3, mi, mv⟩ := middle (inc i) v
    exact ⟨m, m4, mi, m3, hu.symm ▸ m4, mv⟩
  · obtain ⟨m, m4, m3, mi, mu⟩ := middle (inc i) u
    exact ⟨m, m4, mi, m3, mu, hv.symm ▸ mi⟩
  · obtain ⟨m, m4, m3, mi, mv⟩ := middle (inc i) v
    exact ⟨m, m4, mi, m3, eq.symm ▸ mv, mv⟩

variable {V : Type} {T : Finset (Finset V)} {R : V → V → ℕ → Prop}
  {f : Frame T R} {t : Finset V} {x : V} {A c e : V → Fin 5}

theorem Paint.avoid (p : Paint f A t c e i) {x y : V} (xt : x ∈ t) (yt : y ∈ t) :
    e x ≠ c y := by
  rcases p.outside _ xt with ex | ex
  · rw [ex]
    exact (p.palette _ yt).1.symm
  · rw [ex]
    exact (p.palette _ yt).2.symm

theorem Paint.no_four (p : Paint f A t c e i) (xt : x ∈ t) : e x ≠ 4 := by
  rcases p.outside _ xt with ex | ex
  · rw [ex]
    decide
  · rw [ex]
    exact inc_ne_four _

theorem Paint.returning (p : Paint f A t c e i) (xt : x ∈ t) (yt : f.p x ∈ t)
    (ne : x ≠ f.p x) : Compatible (f.k x) (c x) (c (f.p x)) (e x) (e (f.p x)) := by
  obtain ⟨diff, one⟩ := p.loop _ xt yt
  refine ⟨diff, fun _ => ⟨p.avoid xt yt, p.avoid yt xt,
    fun hx hy => ne (p.inj xt yt (hx.trans hy.symm))⟩, ?_⟩
  intro _
  have avoid {m : Fin 5} (m3 : m ≠ 3) (mi : m ≠ inc i) (z : V) (zt : z ∈ t) : m ≠ e z := by
    rcases p.outside _ zt with eq | eq
    · rw [eq]
      exact m3
    · rw [eq]
      exact mi
  rcases one with hx | hy
  · obtain ⟨m, m4, m3, mi, mv⟩ := middle (inc i) (c (f.p x))
    exact ⟨m, m4, avoid m3 mi _ xt, avoid m3 mi _ yt, hx.symm ▸ m4, mv⟩
  · obtain ⟨m, m4, m3, mi, mu⟩ := middle (inc i) (c x)
    exact ⟨m, m4, avoid m3 mi _ xt, avoid m3 mi _ yt, mu, hy.symm ▸ m4⟩

end Packing.Hubs
