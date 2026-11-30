module

public import Cgt.Sum.Rules

@[expose] public section

/-!
# Dead pieces at the ends of the board

Toads at the right end of the board can never move and never block a move, so
`p ++ Tᵏ` has exactly the moves of `p` (each followed by `Tᵏ`) and the same value. By mirror
symmetry, frogs at the left end can be removed as well. The planner `tools/sum/tplan3.py` uses this
as the rule STRIP.
-/

namespace Cgt
open Cell TF Game

local notation "rep" => List.replicate

theorem leftMoves_rep_T (k : Nat) : leftMoves (rep k T) = [] := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ]
    cases k with
    | zero => rfl
    | succ k => simp [leftMoves, List.replicate_succ] at ih ⊢; exact ih

theorem rightMoves_rep_T (k : Nat) : rightMoves (rep k T) = [] := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ]
    cases k with
    | zero => rfl
    | succ k => simp [rightMoves, List.replicate_succ] at ih ⊢; exact ih

theorem leftMoves_append_T (p : List Cell) (k : Nat) :
    leftMoves (p ++ rep k T) = (leftMoves p).map (· ++ rep k T) := by
  induction p with
  | nil => simp [leftMoves_rep_T]
  | cons c rest ih =>
    simp only [List.cons_append, leftMoves, ih, List.map_append, List.map_map]
    congr 1
    rcases rest with _ | ⟨d, _ | ⟨e, r⟩⟩ <;> cases c <;> (try cases d) <;> (try cases e) <;>
      rcases k with _ | _ | k <;> simp [List.replicate_succ]

theorem rightMoves_append_T (p : List Cell) (k : Nat) :
    rightMoves (p ++ rep k T) = (rightMoves p).map (· ++ rep k T) := by
  induction p with
  | nil => simp [rightMoves_rep_T]
  | cons c rest ih =>
    simp only [List.cons_append, rightMoves, ih, List.map_append, List.map_map]
    congr 1
    rcases rest with _ | ⟨d, _ | ⟨e, r⟩⟩ <;> cases c <;> (try cases d) <;> (try cases e) <;>
      rcases k with _ | _ | k <;> simp [List.replicate_succ]

/-- Toads at the right end do not change the value. -/
theorem tf_append_T (p : List Cell) (k : Nat) : Equiv (tf (p ++ rep k T)) (tf p) := by
  induction hn : pot p using Nat.strongRecOn generalizing p with
  | _ n ih =>
  have h1 : tf (p ++ rep k T) = Game.mk (tf (p ++ rep k T)).left (tf (p ++ rep k T)).right := by
    cases h : tf (p ++ rep k T); rfl
  have h2 : tf p = Game.mk (tf p).left (tf p).right := by cases h : tf p; rfl
  rw [h1, h2]
  apply Game.equiv_of_options
  · intro x hx
    obtain ⟨q, hq, rfl⟩ := mem_left_tf.1 hx
    rw [leftMoves_append_T, List.mem_map] at hq
    obtain ⟨q', hq', rfl⟩ := hq
    exact ⟨tf q', mem_left_tf.2 ⟨q', hq', rfl⟩, ih _ (by have := pot_lt_of_mem_leftMoves hq'; omega) q' rfl⟩
  · intro x hx
    obtain ⟨q, hq, rfl⟩ := mem_left_tf.1 hx
    refine ⟨tf (q ++ rep k T), mem_left_tf.2 ⟨_, ?_, rfl⟩,
      (ih _ (by have := pot_lt_of_mem_leftMoves hq; omega) q rfl).symm⟩
    rw [leftMoves_append_T]; exact List.mem_map.2 ⟨q, hq, rfl⟩
  · intro x hx
    obtain ⟨q, hq, rfl⟩ := mem_right_tf.1 hx
    rw [rightMoves_append_T, List.mem_map] at hq
    obtain ⟨q', hq', rfl⟩ := hq
    exact ⟨tf q', mem_right_tf.2 ⟨q', hq', rfl⟩, ih _ (by have := pot_lt_of_mem_rightMoves hq'; omega) q' rfl⟩
  · intro x hx
    obtain ⟨q, hq, rfl⟩ := mem_right_tf.1 hx
    refine ⟨tf (q ++ rep k T), mem_right_tf.2 ⟨_, ?_, rfl⟩,
      (ih _ (by have := pot_lt_of_mem_rightMoves hq; omega) q rfl).symm⟩
    rw [rightMoves_append_T]; exact List.mem_map.2 ⟨q, hq, rfl⟩

/-- Frogs at the left end do not change the value. -/
theorem tf_F_append (p : List Cell) (k : Nat) : Equiv (tf (rep k F ++ p)) (tf p) := by
  have e : rep k F ++ p = mirror (mirror p ++ rep k T) := by
    rw [mirror_append, mirror_mirror, Col.mirror_replicate]; rfl
  rw [e]
  have h1 := tf_mirror (mirror p ++ rep k T)
  have h2 := tf_append_T (mirror p) k
  have h3 := tf_mirror (mirror p)
  rw [mirror_mirror] at h3
  have h4 : Equiv (neg (tf (mirror p ++ rep k T))) (neg (tf (mirror p))) :=
    ⟨(neg_le_neg_iff _ _).2 h2.2, (neg_le_neg_iff _ _).2 h2.1⟩
  exact h1.trans (h4.trans h3.symm)

/-! ### Frozen suffixes

A suffix `s` with no empty square that starts with two toads (or is a single run of toads) never
moves, and no move of the rest of the board involves it. -/

/-- `s` can be appended to any position without changing its moves. -/
def Frozen (s : List Cell) : Prop :=
  E ∉ s ∧ (s = [] ∨ s = [T] ∨ ∃ s', s = T :: T :: s')

theorem leftMoves_noE {s : List Cell} (h : E ∉ s) : leftMoves s = [] := by
  apply List.eq_nil_iff_forall_not_mem.2
  intro q hq
  rcases mem_leftMoves.1 hq with ⟨u, r, rfl, -⟩ | ⟨u, r, rfl, -⟩ <;> simp at h

theorem rightMoves_noE {s : List Cell} (h : E ∉ s) : rightMoves s = [] := by
  apply List.eq_nil_iff_forall_not_mem.2
  intro q hq
  rcases mem_rightMoves.1 hq with ⟨u, r, rfl, -⟩ | ⟨u, r, rfl, -⟩ <;> simp at h

theorem leftMoves_append_frozen (p : List Cell) {s : List Cell} (hs : Frozen s) :
    leftMoves (p ++ s) = (leftMoves p).map (· ++ s) := by
  obtain ⟨hE, hh⟩ := hs
  induction p with
  | nil => simp [leftMoves_noE hE]
  | cons c rest ih =>
    simp only [List.cons_append, leftMoves, ih, List.map_append, List.map_map]
    congr 1
    rcases hh with rfl | rfl | ⟨s', rfl⟩ <;>
    rcases rest with _ | ⟨d, _ | ⟨e, r⟩⟩ <;> cases c <;> (try cases d) <;> (try cases e) <;> simp

theorem rightMoves_append_frozen (p : List Cell) {s : List Cell} (hs : Frozen s) :
    rightMoves (p ++ s) = (rightMoves p).map (· ++ s) := by
  obtain ⟨hE, hh⟩ := hs
  induction p with
  | nil => simp [rightMoves_noE hE]
  | cons c rest ih =>
    simp only [List.cons_append, rightMoves, ih, List.map_append, List.map_map]
    congr 1
    rcases hh with rfl | rfl | ⟨s', rfl⟩ <;>
    rcases rest with _ | ⟨d, _ | ⟨e, r⟩⟩ <;> cases c <;> (try cases d) <;> (try cases e) <;> simp

/-- A frozen suffix does not change the value. -/
theorem tf_append_frozen (p : List Cell) {s : List Cell} (hs : Frozen s) :
    Equiv (tf (p ++ s)) (tf p) := by
  induction hn : pot p using Nat.strongRecOn generalizing p with
  | _ n ih =>
  have h1 : tf (p ++ s) = Game.mk (tf (p ++ s)).left (tf (p ++ s)).right := by
    cases h : tf (p ++ s); rfl
  have h2 : tf p = Game.mk (tf p).left (tf p).right := by cases h : tf p; rfl
  rw [h1, h2]
  apply Game.equiv_of_options
  · intro x hx
    obtain ⟨q, hq, rfl⟩ := mem_left_tf.1 hx
    rw [leftMoves_append_frozen _ hs, List.mem_map] at hq
    obtain ⟨q', hq', rfl⟩ := hq
    exact ⟨tf q', mem_left_tf.2 ⟨q', hq', rfl⟩, ih _ (by have := pot_lt_of_mem_leftMoves hq'; omega) q' rfl⟩
  · intro x hx
    obtain ⟨q, hq, rfl⟩ := mem_left_tf.1 hx
    refine ⟨tf (q ++ s), mem_left_tf.2 ⟨_, ?_, rfl⟩,
      (ih _ (by have := pot_lt_of_mem_leftMoves hq; omega) q rfl).symm⟩
    rw [leftMoves_append_frozen _ hs]; exact List.mem_map.2 ⟨q, hq, rfl⟩
  · intro x hx
    obtain ⟨q, hq, rfl⟩ := mem_right_tf.1 hx
    rw [rightMoves_append_frozen _ hs, List.mem_map] at hq
    obtain ⟨q', hq', rfl⟩ := hq
    exact ⟨tf q', mem_right_tf.2 ⟨q', hq', rfl⟩, ih _ (by have := pot_lt_of_mem_rightMoves hq'; omega) q' rfl⟩
  · intro x hx
    obtain ⟨q, hq, rfl⟩ := mem_right_tf.1 hx
    refine ⟨tf (q ++ s), mem_right_tf.2 ⟨_, ?_, rfl⟩,
      (ih _ (by have := pot_lt_of_mem_rightMoves hq; omega) q rfl).symm⟩
    rw [rightMoves_append_frozen _ hs]; exact List.mem_map.2 ⟨q, hq, rfl⟩

/-- A prefix whose mirror image is frozen does not change the value. -/
theorem tf_frozen_append (p : List Cell) {s : List Cell} (hs : Frozen (mirror s)) :
    Equiv (tf (s ++ p)) (tf p) := by
  have e : s ++ p = mirror (mirror p ++ mirror s) := by simp
  rw [e]
  have h1 := tf_mirror (mirror p ++ mirror s)
  have h2 := tf_append_frozen (mirror p) hs
  have h3 := tf_mirror (mirror p)
  rw [mirror_mirror] at h3
  have h4 : Equiv (neg (tf (mirror p ++ mirror s))) (neg (tf (mirror p))) :=
    ⟨(neg_le_neg_iff _ _).2 h2.2, (neg_le_neg_iff _ _).2 h2.1⟩
  exact h1.trans (h4.trans h3.symm)

namespace Col

/-- STRIP at the right end: a trailing toad run can be dropped. -/
theorem VR_le_strip_T {R : RL} {k : Nat} {g : Game} (h : le (VR R) g) :
    le (VR (R ++ [(T, k)])) g := by
  unfold VR at *
  have : expand (R ++ [(T, k)]) = expand R ++ rep k T := by simp [expand_append]
  rw [this]
  exact le_trans _ _ _ (tf_append_T _ k).1 h

/-- STRIP at the left end: a leading frog run can be dropped. -/
theorem VR_le_strip_F {R : RL} {k : Nat} {g : Game} (h : le (VR R) g) :
    le (VR ((F, k) :: R)) g := by
  unfold VR at *
  rw [expand_cons]
  exact le_trans _ _ _ (tf_F_append _ k).1 h

/-- STRIP of a frozen suffix `(T, k) :: S` (`S` without empty squares, and `k ≥ 2` unless `S` is
empty). -/
theorem VR_le_strip_suffix {R S : RL} {k : Nat} {g : Game} (hk : 2 ≤ k ∨ S = [])
    (hS : E ∉ expand S) (h : le (VR R) g) : le (VR (R ++ (T, k) :: S)) g := by
  unfold VR at *
  rw [expand_append, expand_cons]
  refine le_trans _ _ _ (tf_append_frozen _ ?_).1 h
  refine ⟨by simp [List.mem_replicate]; exact hS, ?_⟩
  rcases hk with hk | rfl
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
    exact Or.inr (Or.inr ⟨rep j T ++ expand S, by simp [List.replicate_succ]⟩)
  · rcases k with _ | _ | j
    · exact Or.inl (by simp)
    · exact Or.inr (Or.inl (by simp))
    · exact Or.inr (Or.inr ⟨rep j T, by simp [List.replicate_succ]⟩)

/-- STRIP of a frozen prefix `S ++ [(F, k)]` (the mirror image of a frozen suffix). -/
theorem VR_le_strip_prefix {R S : RL} {k : Nat} {g : Game} (hk : 2 ≤ k ∨ S = [])
    (hS : E ∉ expand S) (h : le (VR R) g) : le (VR (S ++ (F, k) :: R)) g := by
  unfold VR at *
  have e : expand (S ++ (F, k) :: R) = (expand S ++ rep k F) ++ expand R := by
    simp [expand_append, List.append_assoc]
  rw [e]
  refine le_trans _ _ _ (tf_frozen_append _ ?_).1 h
  have hm : mirror (expand S ++ rep k F) = rep k T ++ mirror (expand S) := by
    simp [mirror_replicate, Cell.swap]
  rw [hm]
  have hS' : E ∉ mirror (expand S) := by
    intro hmem; simp [mirror] at hmem
    obtain ⟨c, hc, he⟩ := hmem
    cases c <;> simp [Cell.swap] at he; exact hS hc
  refine ⟨by simp [List.mem_replicate]; exact hS', ?_⟩
  rcases hk with hk | rfl
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
    exact Or.inr (Or.inr ⟨rep j T ++ mirror (expand S), by simp [List.replicate_succ]⟩)
  · rcases k with _ | _ | j
    · exact Or.inl (by simp)
    · exact Or.inr (Or.inl (by simp))
    · exact Or.inr (Or.inr ⟨rep j T, by simp [List.replicate_succ]⟩)

end Col
end Cgt
