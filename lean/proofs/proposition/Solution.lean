import Target
import Decomposition
import JunctionPlan
import Strips
import Assembly

/-!
El Zein and Mortada, Conjecture 5 (arXiv:2603.25113v1, p. 27).

The full triangles are the junctions. The other vertices form linear or
circular strings of singleton and triangle blocks. Plan the colours at
the junctions, taking account of short strings, then extend through
each string independently. The local certificates on the strings and
the junctions rule out every conflict at distance two or three.
-/

open Packing

theorem wishpool_solution : wishpool_target_prop := by
  intro V _ _ G _ sub sat _ tri
  obtain ⟨T,P,out,D⟩ := decompose G sub sat tri
  obtain ⟨c,e,p⟩ := hubs D.td D.ts D.short
  have pieces (s : Strip V) (hs : s ∈ P) : ∃ g, Patch G T out c e s g := by
    rcases D.ends s hs with o | closed
    · by_cases h : s.l = none ∨ s.r = none ∨ 3 < s.nodes.length
      · exact D.regular_patch hs o p h
      obtain ⟨l,r,k⟩ := not_or.mp h |>.imp_right not_or.mp
      obtain ⟨x,l⟩ := Option.ne_none_iff_exists'.mp l
      obtain ⟨y,r⟩ := Option.ne_none_iff_exists'.mp r
      exact D.short_patch hs o p l r (le_of_not_gt k)
    · exact D.closed_patch hs closed
  obtain ⟨f,u⟩ := D.assemble pieces
  exact ⟨f,fun _ _ => separated (u.square D p) (u.triple D p)⟩
