import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_128001__k12
open PEqualNP.CircuitLowerBounds
abbrev Sig := BitVec 64
abbrev Row := Fin 64
def zero : Sig := 0
def one : Sig := BitVec.allOnes 64
def neg (a : Sig) : Sig := ~~~a
def bin (d : Nat) (a b : Sig) : Sig :=
  if d = 0 then a &&& b else if d = 1 then a ||| b else if d = 2 then a &&& ~~~b else ~~~a &&& b
def proper (a : Sig) : Prop := a ≠ zero ∧ a ≠ one
def allowed (u : Bool) (d : Nat) : Prop := d < 2 ∨ (u = true ∧ d < 4)
def flipOp (d : Nat) : Nat := if d = 2 then 3 else if d = 3 then 2 else d
theorem allowed_four {u d} (h : allowed u d) : d = 0 ∨ d = 1 ∨ (u = true ∧ d = 2) ∨ (u = true ∧ d = 3) := by
  rcases h with h | ⟨h, j⟩
  · omega
  · have : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
    rcases this with h1 | h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl ⟨h, h1⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h, h1⟩))
theorem bin_flip {u d} (h : allowed u d) (a b : Sig) : bin d a b = bin (flipOp d) b a := by
  rcases allowed_four h with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp only [bin, flipOp, Nat.reduceEqDiff, ite_false, ite_true, BitVec.and_comm, BitVec.or_comm]
theorem flip_flip {u d} (h : allowed u d) : allowed u (flipOp d) ∧ flipOp (flipOp d) = d := by
  rcases allowed_four h with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
  · exact ⟨Or.inl (by decide), rfl⟩
  · exact ⟨Or.inl (by decide), rfl⟩
  · refine ⟨Or.inr ⟨hu, by decide⟩, rfl⟩
  · refine ⟨Or.inr ⟨hu, by decide⟩, rfl⟩
def Live (u : Bool) (target : Sig) : Nat → Finset Sig → Prop
  | 0, S => S = {target} ∧ proper target
  | k + 1, S => ∃ (U : Finset Sig) (a b : Sig) (d : Nat), allowed u d ∧ S = insert a (insert b U) ∧
      proper a ∧ proper b ∧ a ≠ b ∧
      bin d a b ∉ insert a (insert b U) ∧ Live u target k (insert (bin d a b) U)
theorem Live.stop {u} {target : Sig} (hp : proper target) : Live u target 0 {target} := ⟨rfl, hp⟩
theorem Live.binary {u} {target : Sig} {k : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : allowed u d)
    (ha : proper a) (hb : proper b) (hab : a ≠ b)
    (hfresh : bin d a b ∉ insert a (insert b U)) (tail : Live u target k (insert (bin d a b) U)) :
    Live u target (k + 1) (insert a (insert b U)) :=
  ⟨U, a, b, d, hd, rfl, ha, hb, hab, hfresh, tail⟩
theorem Live.ind {u} {target : Sig} {motive : ∀ (k : Nat) (S : Finset Sig), Live u target k S → Prop}
    (stop : ∀ (hp : proper target), motive 0 {target} (Live.stop hp))
    (binary : ∀ {k : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : allowed u d)
      (ha : proper a) (hb : proper b) (hab : a ≠ b)
      (hfresh : bin d a b ∉ insert a (insert b U)) (tail : Live u target k (insert (bin d a b) U)),
      motive k (insert (bin d a b) U) tail →
      motive (k + 1) (insert a (insert b U)) (Live.binary hd ha hb hab hfresh tail))
    {k : Nat} {S : Finset Sig} (h : Live u target k S) : motive k S h := by
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl, hp⟩ := h
    exact stop hp
  | succ k ih =>
    obtain ⟨U, a, b, d, hd, rfl, ha, hb, hab, hf, tail⟩ := h
    exact binary hd ha hb hab hf tail (ih tail)
private lemma live_proper {u target k S} (h : Live u target k S) : ∀ a ∈ S, proper a := by
  induction h using Live.ind with
  | stop hp => exact fun a ha => (Finset.mem_singleton.mp ha).symm ▸ hp
  | binary hd ha hb hab hf _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha, hb, fun a h => ih a (Finset.mem_insert_of_mem h)⟩
private lemma live_size {u target k S} (h : Live u target k S) : S.card ≤ k + 1 := by
  induction h using Live.ind with
  | stop hp => simp only [Finset.card_singleton, Nat.zero_add, Nat.le_refl]
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have hu : bin d a b ∉ U := fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1 := Finset.card_insert_le (a := a) (s := insert b U)
    have h2 := Finset.card_insert_le (a := b) (s := U)
    omega
def bit (i : Row) (a : Sig) : Bool := a.getLsbD i.val
private lemma bit_zero (i) : bit i zero = false := by simp only [bit, zero]; exact Nat.zero_testBit _
private lemma bit_one (i) : bit i one = true := by simp only [bit, one, BitVec.getLsbD_allOnes, i.isLt, decide_true]
private lemma bit_neg (i) (a : Sig) : bit i (neg a) = !(bit i a) := by simp only [bit, neg, BitVec.getLsbD_not, i.isLt, decide_true, Bool.true_and]
private lemma bit_bin (i d) (a b : Sig) : bit i (bin d a b) =
    (if d = 0 then bit i a && bit i b else if d = 1 then bit i a || bit i b else
      if d = 2 then bit i a && !(bit i b) else !(bit i a) && bit i b) := by
  unfold bin
  split_ifs <;> simp only [bit, BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, i.isLt, decide_true, Bool.true_and]
theorem bit_ext {a b : Sig} (h : ∀ i, bit i a = bit i b) : a = b :=
  BitVec.eq_of_getLsbD_eq fun j hj => h ⟨j, hj⟩
def nrm (u : Bool) (a : Sig) : Sig := if u && bit 0 a then neg a else a
theorem nrm_false (a : Sig) : nrm false a = a := rfl
theorem nrm_bit (a : Sig) : bit 0 (nrm true a) = false := by
  cases h : bit 0 a <;> simp only [nrm, h, Bool.and_false, Bool.and_true, Bool.false_eq_true, ite_false, ite_true, bit_neg, Bool.not_true]
theorem nrm_id {u} {a : Sig} (h : bit 0 a = false) : nrm u a = a := by simp only [nrm, h, Bool.and_false, Bool.false_eq_true, ite_false]
theorem neg_neg' (a : Sig) : neg (neg a) = a := by simp only [neg, BitVec.not_not]
theorem nrm_neg (a : Sig) : nrm true (neg a) = nrm true a := by
  cases h : bit 0 a <;> simp only [nrm, bit_neg, h, Bool.not_false, Bool.not_true, Bool.and_true, Bool.and_false, Bool.false_eq_true, ite_true, ite_false, neg_neg']
theorem proper_neg {a : Sig} (h : proper (neg a)) : proper a := by
  refine ⟨?_, ?_⟩
  · rintro rfl; exact h.2 (by decide)
  · rintro rfl; exact h.1 (by decide)
theorem proper_nrm {u} {a : Sig} (h : proper (nrm u a)) : proper a := by
  unfold nrm at h
  split at h
  · exact proper_neg h
  · exact h
def prime (d : Bool) (a b : Sig) := if d then a ||| b else a &&& b
theorem bit_prime (i) (d : Bool) (a b : Sig) : bit i (prime d a b) =
    (if d then bit i a || bit i b else bit i a && bit i b) := by cases d <;> [simp only [prime, bit, Bool.false_eq_true, ite_false, BitVec.getLsbD_and]; simp only [prime, bit, ite_true, BitVec.getLsbD_or]]
theorem nrm_prime (d : Bool) (a b : Sig) :
    ∃ e, e < 4 ∧ nrm true (prime d a b) = bin e (nrm true a) (nrm true b) := by
  refine ⟨if d then (if bit 0 a then (if bit 0 b then 0 else 2) else (if bit 0 b then 3 else 1))
    else (if bit 0 a then (if bit 0 b then 1 else 3) else (if bit 0 b then 2 else 0)), ?_, ?_⟩
  · split_ifs <;> omega
  · apply bit_ext
    intro i
    cases d <;> cases ha : bit 0 a <;> cases hb : bit 0 b <;>
      simp only [nrm, bit_prime, ha, hb, bit_bin, bit_neg, Bool.and_true, Bool.and_false,
        Bool.or_false, Bool.or_true, Bool.false_eq_true, ite_true, ite_false] <;>
      cases bit i a <;> cases bit i b <;> rfl
def gv (w : List Sig) (g : Gate) : Sig :=
  let xs := g.inputs.map (fun i => w.getD i zero)
  match g.op with
  | .and => xs.foldr (prime false) one
  | .or => xs.foldr (prime true) zero
  | .not => neg (xs.headD zero)
  | _ => zero
def execute : List Gate → List Sig → List Sig
  | [], w => w
  | g :: gs, w => execute gs (w ++ [gv w g])
def represented (w : List Sig) (v : Sig) : Prop := v ∈ w ∨ ¬proper v
def Repr (u : Bool) (w : List Sig) (v : Sig) : Prop := represented w (nrm u v)
private lemma bin_laws (a : Sig) :
    bin 0 a one = a ∧ bin 1 a zero = a ∧
    bin 0 a zero = zero ∧ bin 1 a one = one ∧
    bin 0 a a = a ∧ bin 1 a a = a ∧ bin 2 a a = zero ∧ bin 3 a a = zero ∧ bin 2 a zero = a ∧
    bin 3 zero a = a ∧ bin 2 zero a = zero ∧ bin 3 a zero = zero ∧ bin 0 zero a = zero ∧ bin 1 zero a = a ∧
    bin 0 one a = a ∧ bin 1 one a = one := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply bit_ext <;> intro i <;>
    simp only [bit_bin, bit_zero, bit_one, Nat.reduceEqDiff, ite_false, ite_true,
      Bool.and_true, Bool.or_false, Bool.and_false, Bool.or_true, Bool.false_and, Bool.false_or,
      Bool.true_and, Bool.true_or, Bool.and_self, Bool.or_self, Bool.not_true, Bool.not_false, Bool.and_not_self, Bool.not_and_self]
private lemma neg_laws : neg zero = one ∧ neg one = zero := by decide
private lemma operand_cases {w : List Sig} {a : Sig} (h : represented w a) :
    a = zero ∨ a = one ∨ a ∈ w ∧ proper a := by
  by_cases hz : a = zero
  · exact Or.inl hz
  by_cases ho : a = one
  · exact Or.inr (Or.inl ho)
  exact Or.inr (Or.inr ⟨h.resolve_right (fun x => x ⟨hz, ho⟩), hz, ho⟩)
def witness (u : Bool) (w : List Sig) (z : Sig) : Prop :=
  ∃ d a b, allowed u d ∧ a ∈ w ∧ b ∈ w ∧ proper a ∧ proper b ∧ a ≠ b ∧ z = bin d a b
private lemma bin_rep {u w a b} (d : Nat) (hd : allowed u d) (ha : represented w a) (hb : represented w b)
    (no : u = true → a ≠ one ∧ b ≠ one) :
    represented w (bin d a b) ∨ witness u w (bin d a b) := by
  have rz : represented w zero := Or.inr (fun h => h.1 rfl)
  have ro : represented w one := Or.inr (fun h => h.2 rfl)
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16⟩ := bin_laws a
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16⟩ := bin_laws b
  by_cases he : a = b
  · subst b
    left
    rcases allowed_four hd with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact a5.symm ▸ ha
    · exact a6.symm ▸ ha
    · exact a7.symm ▸ rz
    · exact a8.symm ▸ rz
  rcases operand_cases ha with rfl | rfl | ⟨ham, hap⟩
  · left
    rcases allowed_four hd with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact b13.symm ▸ rz
    · exact b14.symm ▸ hb
    · exact b11.symm ▸ rz
    · exact b10.symm ▸ hb
  · left
    rcases allowed_four hd with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
    · exact b15.symm ▸ hb
    · exact b16.symm ▸ ro
    · exact absurd rfl (no hu).1
    · exact absurd rfl (no hu).1
  rcases operand_cases hb with rfl | rfl | ⟨hbm, hbp⟩
  · left
    rcases allowed_four hd with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact a3.symm ▸ rz
    · exact a2.symm ▸ ha
    · exact a9.symm ▸ ha
    · exact a12.symm ▸ rz
  · left
    rcases allowed_four hd with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
    · exact a1.symm ▸ ha
    · exact a4.symm ▸ ro
    · exact absurd rfl (no hu).2
    · exact absurd rfl (no hu).2
  exact Or.inr ⟨d, a, b, hd, ham, hbm, hap, hbp, he, rfl⟩
theorem norm_ne_one (a : Sig) : nrm true a ≠ one := by
  intro h
  have := nrm_bit a
  rw [h, bit_one] at this
  exact Bool.noConfusion this
theorem prime_rep {u w a b} (d : Bool) (ha : Repr u w a) (hb : Repr u w b) :
    Repr u w (prime d a b) ∨ witness u w (nrm u (prime d a b)) := by
  cases u
  · have e : prime d a b = bin (if d then 1 else 0) a b := by cases d <;> rfl
    have h := bin_rep (u := false) (if d then 1 else 0) (Or.inl (by split <;> omega)) ha hb (fun h => Bool.noConfusion h)
    unfold Repr
    simp only [nrm_false] at h ⊢
    rwa [e]
  · obtain ⟨e, he, eq⟩ := nrm_prime d a b
    unfold Repr
    rw [eq]
    exact bin_rep e (Or.inr ⟨rfl, he⟩) ha hb (fun _ => ⟨norm_ne_one a, norm_ne_one b⟩)
theorem repr_const {u w} {v : Sig} (h : v = zero ∨ v = one) : Repr u w v := by
  refine Or.inr fun hp => ?_
  have := proper_nrm hp
  rcases h with rfl | rfl
  · exact this.1 rfl
  · exact this.2 rfl
private lemma get_rep {u} (w : List Sig) (i : Nat) : Repr u (w.map (nrm u)) (w.getD i zero) := by
  simp only [List.getD_eq_getElem?_getD]
  cases h : w[i]? with
  | none => exact repr_const (Or.inl rfl)
  | some a => exact Or.inl (List.mem_map_of_mem (List.mem_of_getElem? h))
theorem repr_neg {w a} (h : Repr true w a) : Repr true w (neg a) := by
  unfold Repr
  rwa [nrm_neg]
def isNot (g : Gate) : Bool := match g.op with
  | .not => true
  | _ => false
private lemma gate_rep (u : Bool) (w : List Sig) (g : Gate)
    (h : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (mono : u = false → isNot g = false) :
    Repr u (w.map (nrm u)) (gv w g) ∨ (isNot g = false ∧ witness u (w.map (nrm u)) (nrm u (gv w g))) := by
  obtain ⟨o, l⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
  obtain ⟨ho, hl⟩ := h
  have prim (d : Bool) : Repr u (w.map (nrm u)) ((l.map (fun i => w.getD i zero)).foldr (prime d) (if d then zero else one)) ∨
      witness u (w.map (nrm u)) (nrm u ((l.map (fun i => w.getD i zero)).foldr (prime d) (if d then zero else one))) := by
    have unit (v : Sig) : prime d v (if d then zero else one) = v := by
      apply bit_ext
      intro i
      cases d <;> [simp only [ite_false, Bool.false_eq_true, bit_prime, bit_one, Bool.and_true]; simp only [ite_true, bit_prime, bit_zero, Bool.or_false]]
    cases l with
    | nil => exact Or.inl (repr_const (by cases d <;> [exact Or.inr rfl; exact Or.inl rfl]))
    | cons i l =>
      cases l with
      | nil =>
        simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, unit]
        exact Or.inl (get_rep w i)
      | cons j l =>
        cases l with
        | cons a l => simp only [List.length_cons] at hl; omega
        | nil =>
          simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, unit]
          exact prime_rep d (get_rep w i) (get_rep w j)
  rcases ho with rfl | rfl | rfl
  · exact (prim false).imp id (fun h => ⟨rfl, h⟩)
  · exact (prim true).imp id (fun h => ⟨rfl, h⟩)
  · cases u
    · exact Bool.noConfusion (mono rfl)
    left
    cases l with
    | nil => exact repr_const (Or.inr (by simp only [gv, List.map_nil, List.headD_nil, neg_laws]))
    | cons i l => exact repr_neg (get_rep w i)
private lemma pull_gate {u target} {w : List Sig} {z : Sig} {k S c} (h : Live u target k S)
    (hz : represented w z ∨ (c = 1 ∧ witness u w z)) (sub : ∀ a ∈ S, a ∈ w ++ [z]) :
    ∃ k' S', k' ≤ k + c ∧ Live u target k' S' ∧ ∀ a ∈ S', a ∈ w := by
  by_cases hm : z ∈ S
  · by_cases hw : z ∈ w
    · refine ⟨k, S, by omega, h, ?_⟩
      intro a ha
      have hu : a ∈ w ∨ a = z := List.mem_append.mp (sub a ha) |>.imp id List.mem_singleton.mp
      rcases hu with hu | rfl
      · exact hu
      · exact hw
    · have hp := live_proper h z hm
      rcases hz with hr | ⟨rfl, d, a, b, hd, ha, hb, pa, pb, hab, eq⟩
      · exact False.elim ((hr.resolve_left hw) hp)
      · subst z
        let U := S.erase (bin d a b)
        have ht : Live u target k (insert (bin d a b) U) := (Finset.insert_erase hm).symm ▸ h
        have hu : ∀ v ∈ U, v ∈ w := by
          intro v hv
          obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hv
          exact (List.mem_append.mp (sub v hm)).resolve_right (fun h => hne (List.mem_singleton.mp h))
        have hf : bin d a b ∉ insert a (insert b U) := by
          intro hh
          rcases Finset.mem_insert.mp hh with eq | u
          · exact hw (eq.symm ▸ ha)
          rcases Finset.mem_insert.mp u with eq | u
          · exact hw (eq.symm ▸ hb)
          · exact hw (hu _ u)
        exact ⟨_, _, Nat.le_refl _, Live.binary hd pa pb hab hf ht, fun v hv => by rcases Finset.mem_insert.mp hv with rfl | hv; exact ha; rcases Finset.mem_insert.mp hv with rfl | hv; exact hb; exact hu v hv⟩
  · refine ⟨k, S, by omega, h, ?_⟩
    intro a ha
    have hn : a ≠ z := fun hh => hm (hh ▸ ha)
    exact (List.mem_append.mp (sub a ha)).resolve_right (fun h => hn (List.mem_singleton.mp h))
private lemma extract {u target} (gs : List Gate) (w : List Sig)
    (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (mono : u = false → ∀ g ∈ gs, isNot g = false)
    (hp : proper target) (hout : target ∈ (execute gs w).map (nrm u)) :
    ∃ k S, k ≤ gs.countP (fun g => !isNot g) ∧ Live u target k S ∧ ∀ a ∈ S, a ∈ w.map (nrm u) := by
  induction gs generalizing w with
  | nil => exact ⟨0, {target}, Nat.zero_le _, Live.stop hp, fun a ha => by rw [Finset.mem_singleton.mp ha]; exact hout⟩
  | cons g gs ih =>
    obtain ⟨k, S, hk, ht, hs⟩ := ih (w ++ [gv w g]) (fun a ha => legal a (List.mem_cons_of_mem _ ha))
      (fun hu a ha => mono hu a (List.mem_cons_of_mem _ ha)) hout
    have rep := gate_rep u w g (legal g (List.mem_cons_self ..)) (fun hu => mono hu g (List.mem_cons_self ..))
    rw [List.map_append] at hs
    have rep' : represented (w.map (nrm u)) (nrm u (gv w g)) ∨
        ((if isNot g then 0 else 1) = 1 ∧ witness u (w.map (nrm u)) (nrm u (gv w g))) :=
      rep.imp id (fun h => ⟨by simp only [h.1, Bool.false_eq_true, ite_false], h.2⟩)
    obtain ⟨l, T, hl, hu, hT⟩ := pull_gate ht rep' hs
    refine ⟨l, T, ?_, hu, hT⟩
    rw [List.countP_cons]
    cases hn : isNot g <;> simp only [hn, Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_true, ite_false] at hl ⊢ <;> omega
private lemma b_read (i) (w : List Sig) (j : Nat) :
    (w.map (bit i)).getD j false = bit i (w.getD j zero) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases w[j]? with
  | none => exact (bit_zero _).symm
  | some a => rfl
private lemma run_bit (i) (g : Gate) (w : List Sig)
    (hg : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    bit i (gv w g) = g.op.eval (g.inputs.map fun j => (w.map (bit i)).getD j false) := by
  obtain ⟨o, l⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
  simp only [gv, b_read]
  rcases hg with rfl | rfl | rfl
  · induction l with
    | nil => exact bit_one _
    | cons a l ih =>
      change bit i (prime false _ _) = (_ && _)
      rw [bit_prime]; exact congrArg (fun x => bit i (w.getD a zero) && x) ih
  · induction l with
    | nil => exact bit_zero _
    | cons a l ih =>
      change bit i (prime true _ _) = (_ || _)
      rw [bit_prime]; exact congrArg (fun x => bit i (w.getD a zero) || x) ih
  · cases l with
    | nil =>
      change bit i (neg zero) = !false
      rw [bit_neg, bit_zero]
    | cons a l => exact bit_neg _ _
private lemma execute_bits (gs : List Gate) (i) (w : List Sig)
    (hg : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    (execute gs w).map (bit i) =
    gs.foldl (fun (l : List Bool) g => l ++ [g.op.eval (g.inputs.map fun j => l.getD j false)]) (w.map (bit i)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    change (execute gs (w ++ [gv w g])).map _ = _
    rw [ih _ (fun a ha => hg a (List.mem_cons_of_mem _ ha))]
    simp only [List.foldl_cons, List.map_append, List.map_singleton, run_bit i g w (hg g (List.mem_cons_self ..))]
abbrev Wire (R : Type) := R → Bool
def inv {R} (a : Wire R) : Wire R := fun r => !(a r)
def combine {R} (isOr : Bool) (a b : Wire R) : Wire R :=
  if isOr then fun r => a r || b r else fun r => a r && b r
def comb {R} (d : Nat) (a b : Wire R) : Wire R :=
  if d = 0 then combine false a b else if d = 1 then combine true a b else
    if d = 2 then combine false a (inv b) else combine false (inv a) b
def Constant {R} (a : Wire R) : Prop := ∃ b : Bool, a = fun _ => b
noncomputable def cost {R} (a : Wire R) : Nat := by
  classical exact if Constant a then 1 else 0
noncomputable def mass {R} (xs : List (Wire R)) : Nat := (xs.map cost).sum
def Available {R} (u : Bool) (pool : List (Wire R)) (v : Wire R) : Prop :=
  v ∈ pool ∨ Constant v ∨ (u = true ∧ inv v ∈ pool)
def supply {R} (u : Bool) (pool xs : List (Wire R)) := ∀ a ∈ xs, Available u pool a
def Reach {R} (u : Bool) (roots : List (Wire R)) : Nat → List (Wire R) → Prop
  | 0, b => b = roots
  | p + 1, c => ∃ (op : Bool) (bank : List (Wire R)) (a b : Wire R), Reach u roots p bank ∧ Available u bank a ∧
      Available u bank b ∧ c = combine op a b :: bank
theorem Reach.start {R u} {roots : List (Wire R)} : Reach u roots 0 roots := rfl
theorem Reach.two {R u} {roots : List (Wire R)} {p bank a b} (op : Bool) (h : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) : Reach u roots (p + 1) (combine op a b :: bank) :=
  ⟨op, bank, a, b, h, ha, hb, rfl⟩
theorem Reach.ind {R u} {roots : List (Wire R)} {motive : ∀ p bank, Reach u roots p bank → Prop}
    (start : motive 0 roots Reach.start)
    (two : ∀ {p bank a b} (op : Bool) (h : Reach u roots p bank) (ha : Available u bank a)
      (hb : Available u bank b), motive p bank h →
      motive (p + 1) (combine op a b :: bank) (Reach.two op h ha hb))
    {p bank} (h : Reach u roots p bank) : motive p bank h := by
  induction p generalizing bank with
  | zero => obtain rfl := h; exact start
  | succ p ih => obtain ⟨op, bank, a, b, h, ha, hb, rfl⟩ := h; exact two op h ha hb (ih h)
def kept {α : Type} (save : Bool) (x : α) (xs : List α) := if save then x :: xs else xs
def Run {R} (u : Bool) (goal : Wire R) : Nat → List (Wire R) → Prop
  | 0, zs => List.Perm [goal] zs
  | s + 1, zs => ∃ (op : Nat) (ka kb : Bool) (a b : Wire R) (rest : List (Wire R)), allowed u op ∧ (a :: b :: rest).Perm zs ∧
      Run u goal s (comb op a b :: kept ka a (kept kb b rest))
theorem Run.stop {R u} {goal : Wire R} : Run u goal 0 [goal] := List.Perm.refl _
theorem Run.perm {R u} {goal : Wire R} {s : Nat} {xs zs : List (Wire R)} (p : xs.Perm zs)
    (h : Run u goal s xs) : Run u goal s zs := by
  cases s with
  | zero => exact List.Perm.trans h p
  | succ s => obtain ⟨op, ka, kb, a, b, rest, hd, q, h⟩ := h; exact ⟨op, ka, kb, a, b, rest, hd, q.trans p, h⟩
theorem Run.two {R u} {goal : Wire R} {s : Nat} {a b : Wire R} {rest : List (Wire R)} (op : Nat) (hd : allowed u op) (ka kb : Bool)
    (h : Run u goal s (comb op a b :: kept ka a (kept kb b rest))) : Run u goal (s + 1) (a :: b :: rest) :=
  ⟨op, ka, kb, a, b, rest, hd, List.Perm.refl _, h⟩
theorem Run.ind {R u} {goal : Wire R} {motive : ∀ s ws, Run u goal s ws → Prop}
    (stop : motive 0 [goal] Run.stop)
    (perm : ∀ {s xs zs} (p : List.Perm xs zs) (h : Run u goal s xs), motive s xs h → motive s zs (Run.perm p h))
    (two : ∀ {s a b rest} (op : Nat) (hd : allowed u op) (ka kb : Bool) (h : Run u goal s (comb op a b :: kept ka a (kept kb b rest))),
      motive s _ h → motive (s + 1) (a :: b :: rest) (Run.two op hd ka kb h))
    {s ws} (h : Run u goal s ws) : motive s ws h := by
  induction s generalizing ws with
  | zero => exact perm h Run.stop stop
  | succ s ih => obtain ⟨op, ka, kb, a, b, rest, hd, p, h⟩ := h; exact perm p (Run.two op hd ka kb h) (two op hd ka kb h (ih h))
theorem mass_cons {R} (a : Wire R) (xs) : mass (a :: xs) = cost a + mass xs := by simp only [mass, List.map_cons, List.sum_cons]
theorem mass_kept {R} (a : Wire R) (xs) (k : Bool) : mass xs ≤ mass (kept k a xs) := by
  cases k; exact Nat.le_refl _; exact Nat.le_add_left ..
theorem inv_constant {R} {a : Wire R} (h : Constant a) : Constant (inv a) := by obtain ⟨v, rfl⟩ := h; exact ⟨!v, rfl⟩
theorem inv_inv' {R} (a : Wire R) : inv (inv a) = a := by funext r; simp only [inv, Bool.not_not]
theorem cost_inv {R} (a : Wire R) : cost (inv a) = cost a := by
  have : Constant (inv a) ↔ Constant a := ⟨fun h => inv_inv' a ▸ inv_constant h, inv_constant⟩
  by_cases h : Constant a
  · simp only [cost, h, this.mpr h, ite_true]
  · simp only [cost, h, show ¬Constant (inv a) from fun x => h (this.mp x), ite_false]
theorem avail_inv {R u} {bank : List (Wire R)} {a} (hu : u = true) (h : Available u bank a) : Available u bank (inv a) := by
  rcases h with h | h | ⟨_, h⟩
  · exact Or.inr (Or.inr ⟨hu, (inv_inv' a).symm ▸ h⟩)
  · exact Or.inr (Or.inl (inv_constant h))
  · exact Or.inl h
theorem both_constant {R} {a b : Wire R} (op) (h : Constant a) (g : Constant b) : Constant (combine op a b) := by
  obtain ⟨v, rfl⟩ := h; obtain ⟨w, rfl⟩ := g; cases op <;> exact ⟨_, rfl⟩
theorem from_constant {R u} (op) {a b : Wire R} {bank}
    (h : Constant a ∨ Constant b) (ha : Available u bank a) (hb : Available u bank b) : Available u bank (combine op a b) := by
  rcases h with ⟨v, rfl⟩ | ⟨v, rfl⟩
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false, by funext x; simp only [combine, Bool.false_eq_true, ite_false, Bool.false_and]⟩)
    · simpa only [combine, Bool.false_eq_true, ite_false, Bool.true_and] using hb
    · simpa only [combine, ite_true, Bool.false_or] using hb
    · exact Or.inr (Or.inl ⟨true, by funext x; simp only [combine, ite_true, Bool.true_or]⟩)
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false, by funext x; simp only [combine, Bool.false_eq_true, ite_false, Bool.and_false]⟩)
    · simpa only [combine, Bool.false_eq_true, ite_false, Bool.and_true] using ha
    · simpa only [combine, ite_true, Bool.or_false] using ha
    · exact Or.inr (Or.inl ⟨true, by funext x; simp only [combine, ite_true, Bool.or_true]⟩)
theorem available_cons {R u} {bank v} (w : Wire R) (h : Available u bank v) : Available u (w :: bank) v :=
  h.imp (List.mem_cons_of_mem _) (Or.imp id (And.imp id (List.mem_cons_of_mem _)))
theorem extend_two {R u} (roots : List (Wire R)) {p bank a b} (op) (hp : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) :
    ∃ q next, Reach u roots q next ∧ Available u next (combine op a b) ∧
      (∀ v, Available u bank v → Available u next v) ∧ q + cost a + cost b ≤ p + 1 + cost (combine op a b) := by
  classical
  by_cases c : Constant a ∨ Constant b
  · refine ⟨p, bank, hp, from_constant op c ha hb, fun _ h => h, ?_⟩
    by_cases ca : Constant a <;> by_cases cb : Constant b
    · simp only [cost, ca, cb, both_constant op ca cb, ite_true]; omega
    · simp only [cost, ca, cb, ite_true, ite_false]; omega
    · simp only [cost, ca, cb, ite_true, ite_false]; omega
    · exact False.elim (c.elim ca cb)
  · have ca : ¬Constant a := fun h => c (Or.inl h)
    have cb : ¬Constant b := fun h => c (Or.inr h)
    refine ⟨p + 1, _, Reach.two op hp ha hb, Or.inl (List.mem_cons_self ..), fun _ h => available_cons _ h, ?_⟩
    simp only [cost, ca, cb, ite_false]; omega
theorem comb_prime {R u} {bank : List (Wire R)} {d a b} (hd : allowed u d) (ha : Available u bank a) (hb : Available u bank b) :
    ∃ op x y, comb d a b = combine op x y ∧ Available u bank x ∧ Available u bank y ∧ cost x = cost a ∧ cost y = cost b := by
  rcases allowed_four hd with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
  · exact ⟨false, a, b, rfl, ha, hb, rfl, rfl⟩
  · exact ⟨true, a, b, rfl, ha, hb, rfl, rfl⟩
  · exact ⟨false, a, inv b, rfl, ha, avail_inv hu hb, rfl, cost_inv b⟩
  · exact ⟨false, inv a, b, rfl, avail_inv hu ha, hb, cost_inv a, rfl⟩
theorem extend_comb {R u} (roots : List (Wire R)) {p bank a b} (d) (hd : allowed u d) (hp : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) :
    ∃ q next, Reach u roots q next ∧ Available u next (comb d a b) ∧
      (∀ v, Available u bank v → Available u next v) ∧ q + cost a + cost b ≤ p + 1 + cost (comb d a b) := by
  obtain ⟨op, x, y, e, hx, hy, cx, cy⟩ := comb_prime hd ha hb
  rw [e, ← cx, ← cy]
  exact extend_two roots op hp hx hy
theorem mem_kept {α : Type} {k : Bool} {x a : α} {xs} (h : x ∈ kept k a xs) : x = a ∨ x ∈ xs := by
  cases k; exact Or.inr h; exact List.mem_cons.mp h
theorem contraction {R u} {goal : Wire R} (nc : ¬Constant goal) {s ws}
    (h : Run u goal s ws) (roots : List (Wire R)) {p bank}
    (hp : Reach u roots p bank) (hs : supply u bank ws) :
    ∃ q next, Reach u roots q next ∧ Available u next goal ∧ q + mass ws ≤ p + s := by
  classical
  induction h using Run.ind generalizing p bank with
  | stop => exact ⟨p, bank, hp, hs _ (List.mem_cons_self ..), by simp only [mass, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, cost, nc, ite_false]; omega⟩
  | perm eq _ ih =>
    have hsub : supply u bank _ := fun v hv => hs v (eq.mem_iff.mp hv)
    obtain ⟨q, W, hW, hv, hl⟩ := ih hp hsub
    exact ⟨q, W, hW, hv, by simpa only [mass, ← (eq.map cost).sum_eq] using hl⟩
  | @two s a b rest op hd ka kb _ ih =>
    obtain ⟨r, T, hT, hz, inc, le⟩ := extend_comb roots op hd hp (hs a (List.mem_cons_self ..)) (hs b (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    have ht : supply u T (comb op a b :: kept ka a (kept kb b rest)) := by
      intro v h
      rcases List.mem_cons.mp h with rfl | hh
      · exact hz
      · apply inc v; apply hs
        rcases mem_kept hh with rfl | hh
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (List.mem_cons.mpr (mem_kept hh))
    obtain ⟨q, W, hW, hv, hl⟩ := ih hT ht
    have hlen := mass_kept a (kept kb b rest) ka
    have hlen' := mass_kept b rest kb
    rw [mass_cons] at hl
    refine ⟨q, W, hW, hv, ?_⟩
    rw [mass_cons, mass_cons]
    omega
def observe (a : Sig) : Wire Row := fun r => bit r a
def table (f : Wire Row) : Sig := (BitVec.ofBoolListLE (List.ofFn f)).cast (List.length_ofFn)
theorem bit_table (f : Wire Row) (r : Row) : bit r (table f) = f r := by
  simp only [bit, table, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE, List.getD_eq_getElem?_getD, List.getElem?_ofFn, r.isLt, dite_true, Option.getD_some]
theorem table_observe (v : Sig) : table (observe v) = v := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj; exact bit_table (observe v) ⟨j, hj⟩
theorem observe_table (f : Wire Row) : observe (table f) = f := by funext r; exact bit_table f r
theorem obs_neg (a : Sig) : observe (neg a) = inv (observe a) := by funext r; exact bit_neg _ _
theorem obs_bin (d : Nat) (a b : Sig) : observe (bin d a b) = comb d (observe a) (observe b) := by
  funext r; simp only [observe, bit_bin, comb]; split_ifs <;> rfl
theorem map_kept {α β : Type} (f : α → β) (d : Bool) (a : α) (l : List α) :
    (kept d a l).map f = kept d (f a) (l.map f) := by cases d <;> rfl
theorem kept_nd {α : Type} (k : Bool) (a : α) (l : List α)
    (hn : l.Nodup) (ha : a ∉ l) : (kept k a l).Nodup := by cases k; exact hn; exact List.nodup_cons.mpr ⟨ha, hn⟩
theorem kept_fin (k : Bool) (a : Sig) (l : List Sig) :
    (kept k a l).toFinset = if k then insert a l.toFinset else l.toFinset := by cases k; rfl; exact List.toFinset_cons ..
private lemma kept_insert_erase (a b : Sig) (U : Finset Sig) :
    (if decide (a ∈ U) then insert a (if decide (b ∈ U) then insert b ((U.erase a).erase b) else (U.erase a).erase b)
      else if decide (b ∈ U) then insert b ((U.erase a).erase b) else (U.erase a).erase b) = U := by
  ext j
  by_cases aa : a ∈ U <;> by_cases bb : b ∈ U
  · simp only [decide_eq_true aa, decide_eq_true bb, ite_true, Finset.mem_insert, Finset.mem_erase]
    exact ⟨fun h => h.elim (fun ha => ha ▸ aa) (fun h => h.elim (fun hb => hb ▸ bb) (fun h => h.2.2)),
           fun hj => if ha : j = a then Or.inl ha else if hb : j = b then Or.inr (Or.inl hb) else Or.inr (Or.inr ⟨hb, ha, hj⟩)⟩
  · simp only [decide_eq_true aa, decide_eq_false bb, ite_true, Bool.false_eq_true, ite_false, Finset.mem_insert, Finset.mem_erase]
    exact ⟨fun h => h.elim (fun ha => ha ▸ aa) (fun h => h.2.2),
           fun hj => if ha : j = a then Or.inl ha else Or.inr ⟨fun hb => bb (hb ▸ hj), ha, hj⟩⟩
  · simp only [decide_eq_false aa, decide_eq_true bb, Bool.false_eq_true, ite_false, ite_true, Finset.mem_insert, Finset.mem_erase]
    exact ⟨fun h => h.elim (fun hb => hb ▸ bb) (fun h => h.2.2),
           fun hj => if hb : j = b then Or.inl hb else Or.inr ⟨hb, fun ha => aa (ha ▸ hj), hj⟩⟩
  · simp only [decide_eq_false aa, decide_eq_false bb, Bool.false_eq_true, ite_false, Finset.mem_erase]
    exact ⟨fun ⟨_, _, hj⟩ => hj, fun hj => ⟨fun hb => bb (hb ▸ hj), fun ha => aa (ha ▸ hj), hj⟩⟩
theorem list_run {u} {T : Sig} {k S} (h : Live u T k S) (v : List Sig)
    (hv : v.Nodup) (eqv : v.toFinset = S) : Run u (observe T) k (v.map observe) := by
  classical
  induction h using Live.ind generalizing v with
  | stop hp =>
    have eq : [T].Perm v := by apply List.perm_of_nodup_nodup_toFinset_eq (List.nodup_singleton T) hv; rw [eqv]; ext x; simp only [List.mem_toFinset, List.mem_singleton, Finset.mem_singleton]
    exact Run.perm (eq.map _) Run.stop
  | @binary k U a b d hd ha hb hab fresh _ ih =>
    let rest := ((U.erase a).erase b).toList
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let mid := kept kb b rest
    let tail := kept ka a mid
    have er : rest.toFinset = (U.erase a).erase b := Finset.toList_toFinset _
    have ar : a ∉ rest := fun h => Finset.notMem_erase a U (Finset.mem_erase.mp (Finset.mem_toList.mp h)).2
    have br : b ∉ rest := fun h => Finset.notMem_erase b (U.erase a) (Finset.mem_toList.mp h)
    have hr : rest.Nodup := Finset.nodup_toList _
    have bm := kept_nd kb b rest hr br
    have am : a ∉ mid := by
      cases h : kb
      · dsimp only [mid, kept]; rw [h]; exact ar
      · dsimp only [mid, kept]; rw [h]; intro hm; exact (List.mem_cons.mp hm).elim hab ar
    have nd := kept_nd ka a mid bm am
    have ht : tail.toFinset = U := by
      change (kept ka a (kept kb b rest)).toFinset = U
      rw [kept_fin, kept_fin, er]
      exact kept_insert_erase a b U
    have hf : bin d a b ∉ tail := fun hz =>
      fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ht ▸ List.mem_toFinset.mpr hz)))
    have progress := ih (bin d a b :: tail) (List.nodup_cons.mpr ⟨hf, nd⟩) (by rw [List.toFinset_cons, ht])
    change Run _ _ _ ((bin d a b :: kept ka a (kept kb b rest)).map observe) at progress
    rw [List.map_cons, map_kept, map_kept, obs_bin] at progress
    have perm : (a :: b :: rest).Perm v := by
      apply List.perm_of_nodup_nodup_toFinset_eq (List.nodup_cons.mpr ⟨fun hm => (List.mem_cons.mp hm).elim hab ar, List.nodup_cons.mpr ⟨br, hr⟩⟩) hv
      rw [List.toFinset_cons, List.toFinset_cons, er, eqv]
      ext j
      simp only [Finset.mem_insert, Finset.mem_erase]
      exact ⟨fun h => h.elim (fun ha' => Or.inl ha') (fun h => h.elim (fun hb' => Or.inr (Or.inl hb')) (fun h => Or.inr (Or.inr h.2.2))),
             fun h => h.elim (fun ha' => Or.inl ha') (fun h => h.elim (fun hb' => Or.inr (Or.inl hb')) (fun hj => if ha' : j = a then Or.inl ha' else if hb' : j = b then Or.inr (Or.inl hb') else Or.inr (Or.inr ⟨hb', ha', hj⟩)))⟩
    exact Run.perm (perm.map _) (Run.two d hd ka kb progress)
theorem table_inv (f : Wire Row) : table (inv f) = neg (table f) := by
  rw [← table_observe (neg (table f)), obs_neg, observe_table]
theorem table_prime (d : Bool) (f g : Wire Row) : table (combine d f g) = prime d (table f) (table g) := by
  apply bit_ext; intro r; rw [bit_table, bit_prime, bit_table, bit_table]; cases d <;> rfl
theorem available_rep {u} {bank : List (Wire Row)} {a} (h : Available u bank a) :
    Repr u ((bank.map table).map (nrm u)) (table a) := by
  rcases h with hm | ⟨b, rfl⟩ | ⟨rfl, hm⟩
  · exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hm))
  · apply repr_const
    cases b
    · exact Or.inl (bit_ext fun i => (bit_table _ i).trans (bit_zero i).symm)
    · exact Or.inr (bit_ext fun i => (bit_table _ i).trans (bit_one i).symm)
  · have := table_inv a
    refine Or.inl ?_
    rw [← nrm_neg, ← this]
    exact List.mem_map_of_mem (List.mem_map_of_mem hm)
theorem reach_live_sub {u} {roots : List (Wire Row)} {p bank}
    (h : Reach u roots p bank) {T k S} (run : Live u T k S)
    (sub : ∀ a ∈ S, a ∈ (bank.map table).map (nrm u)) :
    ∃ l V, l ≤ p + k ∧ Live u T l V ∧ ∀ a ∈ V, a ∈ (roots.map table).map (nrm u) := by
  induction h using Reach.ind generalizing k S with
  | start => exact ⟨k, S, by omega, run, sub⟩
  | @two p bank a b d h ha hb ih =>
    rw [List.map_cons, List.map_cons, table_prime] at sub
    have rep := prime_rep d (available_rep ha) (available_rep hb)
    obtain ⟨k', S', hk, run', sub'⟩ := pull_gate (c := 1) run (rep.imp id (fun h => ⟨rfl, h⟩))
      (fun a hm => (List.mem_cons.mp (sub a hm)).elim (fun e => List.mem_append_right _ (List.mem_singleton.mpr e)) (fun hm' => List.mem_append_left _ hm'))
    obtain ⟨l, V, hl, hr, hs⟩ := ih run' sub'
    exact ⟨l, V, by omega, hr, hs⟩
def plainWord (a : Sig) : Bool := !(bit 0 a)
theorem nrm_map {u} {w : List Sig} (h : w.all plainWord = true) : w.map (nrm u) = w := by
  have e : w.map (nrm u) = w.map id := by
    apply List.map_congr_left
    intro a ha
    exact nrm_id (by have hw := List.all_eq_true.mp h a ha; simp only [plainWord, Bool.not_eq_true'] at hw; exact hw)
  rw [e, List.map_id]
theorem reach_live {u} {roots : List Sig} {p bank T} (hp : proper T) (nT : plainWord T = true) (nR : roots.all plainWord = true)
    (h : Reach u (roots.map observe) p bank) (hit : Available u bank (observe T)) :
    ∃ k S, k ≤ p ∧ Live u T k S ∧ ∀ a ∈ S, a ∈ roots := by
  have hm := available_rep hit
  rw [table_observe] at hm
  unfold Repr at hm
  rw [nrm_id (by simp only [plainWord, Bool.not_eq_true'] at nT; exact nT)] at hm
  have mem := hm.resolve_right (fun hn => hn hp)
  obtain ⟨l, V, hl, hr, hs⟩ := reach_live_sub h (Live.stop hp) (fun a ha => by rw [Finset.mem_singleton.mp ha]; exact mem)
  refine ⟨l, V, by omega, hr, ?_⟩
  have e : (roots.map observe).map table = roots := by simp only [List.map_map, Function.comp_def, table_observe, List.map_id']
  rw [e, nrm_map nR] at hs
  exact hs
theorem live_row_difference {u T k S} (h : Live u T k S) {r s : Row}
    (diff : bit r T ≠ bit s T) : ∃ a ∈ S, bit r a ≠ bit s a := by
  induction h using Live.ind with
  | stop hp => exact ⟨_, Finset.mem_singleton_self _, diff⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v, hv, hd⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · by_cases aeq : bit r a = bit s a
      · refine ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..), ?_⟩
        intro beq
        exact hd (by rw [bit_bin, bit_bin, aeq, beq])
      · exact ⟨a, Finset.mem_insert_self .., aeq⟩
    · exact ⟨v, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu), hd⟩
theorem raw_required {u T k S} (h : Live u T k S) (roots : List Sig) (a : Sig)
    (sub : ∀ v ∈ S, v ∈ roots) (r s : Row) (diff : bit r T ≠ bit s T)
    (isolated : ∀ v ∈ roots, v ≠ a → bit r v = bit s v) : a ∈ S := by
  obtain ⟨v, hv, hd⟩ := live_row_difference h diff
  by_cases veq : v = a
  · exact veq ▸ hv
  · exact False.elim (hd (isolated v (sub v hv) veq))
theorem mono_row_difference {u T k S} (h : Live u T k S) (none : u = false) {r s : Row}
    (pos : bit r T = true) (negRow : bit s T = false) : ∃ a ∈ S, bit r a = true ∧ bit s a = false := by
  induction h using Live.ind with
  | stop hp => exact ⟨_, Finset.mem_singleton_self _, pos, negRow⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v, hv, hp, hn⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · rw [bit_bin] at hp hn
      subst none
      rcases allowed_four hd with rfl | rfl | ⟨h, _⟩ | ⟨h, _⟩
      · simp only [ite_true, Bool.and_eq_true, Bool.and_eq_false_iff] at hp hn
        rcases hn with hn | hn
        · exact ⟨a, Finset.mem_insert_self .., hp.1, hn⟩
        · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..), hp.2, hn⟩
      · simp only [Nat.reduceEqDiff, ite_false, ite_true, Bool.or_eq_true, Bool.or_eq_false_iff] at hp hn
        rcases hp with hp | hp
        · exact ⟨a, Finset.mem_insert_self .., hp, hn.1⟩
        · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..), hp, hn.2⟩
      · exact Bool.noConfusion h
      · exact Bool.noConfusion h
    · exact ⟨v, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu), hp, hn⟩
def Lower (u : Bool) (roots : List Sig) (T : Sig) (L : Nat) : Prop :=
  ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (observe T) → L ≤ p
def Impossible (u : Bool) (T : Sig) (cap : Nat) (S : Finset Sig) : Prop := ∀ k, k ≤ cap → ¬Live u T k S
def Essential (T : Sig) (roots : List Sig) (a : Sig) : Prop :=
  ∃ r s : Row, bit r T ≠ bit s T ∧ ∀ v ∈ roots, v ≠ a → bit r v = bit s v
theorem lower_impossible {u roots T L} (hp : proper T) (nT : plainWord T = true) (nR : roots.all plainWord = true)
    (essential : ∀ a ∈ roots, Essential T roots a)
    (noRun : Impossible u T L roots.toFinset) : Lower u roots T (L + 1) := by
  intro p bank h ha
  obtain ⟨k, S, hk, run, hs⟩ := reach_live hp nT nR h ha
  have he : roots.toFinset = S := by
    ext a
    rw [List.mem_toFinset]
    refine ⟨fun hm => ?_, hs a⟩
    obtain ⟨r, s, hd, iso⟩ := essential _ hm
    exact raw_required run roots a hs r s hd iso
  by_contra! small
  exact noRun k (by omega) (he.symm ▸ run)
theorem observe_proper {v : Sig} (hv : proper v) : ¬Constant (observe v) := by
  rintro ⟨b, h⟩
  have hr : Repr false [] v := by
    apply repr_const
    cases b
    · exact Or.inl (bit_ext fun i => (congrFun h i).trans (bit_zero i).symm)
    · exact Or.inr (bit_ext fun i => (congrFun h i).trans (bit_one i).symm)
  exact (hr.resolve_left List.not_mem_nil) hv
def W (a : Nat) : Sig := BitVec.ofNat 64 a
def full : Nat := 18446744073709551615
def tbF (w p : Nat) : Bool := Nat.beq (Nat.mod (Nat.div w (Nat.pow 2 p)) 2) 1
theorem tbF_eq (w p : Nat) : tbF w p = w.testBit p := by
  unfold tbF
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
  show (w / 2 ^ p % 2 == 1) = (w / 2 ^ p % 2 != 0)
  rcases Nat.mod_two_eq_zero_or_one (w / 2 ^ p) with h | h <;> rw [h] <;> rfl
theorem mod2_eq_tb (r : Nat) : Nat.beq (Nat.mod r 2) 1 = r.testBit 0 := by
  change (r % 2 == 1) = r.testBit 0
  rw [Nat.testBit_zero]
  rcases Nat.mod_two_eq_zero_or_one r with h | h <;> rw [h] <;> rfl
def tbMask (w m : Nat) : Bool := !(Nat.beq (Nat.land w m) 0)
def xN : Nat → Nat
  | 0 => 12297829382473034410
  | 1 => 14757395258967641292
  | 2 => 17361641481138401520
  | 3 => 18374966859414961920
  | 4 => 18446462603027742720
  | _ => 18446744069414584320
def nb (o a b : Nat) : Nat :=
  bif Nat.beq o 0 then Nat.land a b else bif Nat.beq o 1 then Nat.lor a b else
    bif Nat.beq o 2 then Nat.xor a (Nat.land a b) else Nat.xor b (Nat.land a b)
theorem bit_W (r : Row) (a : Nat) : bit r (W a) = a.testBit r.val := by
  unfold bit W; rw [BitVec.getLsbD_ofNat]; simp only [r.isLt, decide_true, Bool.true_and]
theorem tb_land (a b i : Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := Nat.testBit_and ..
theorem tb_lor (a b i : Nat) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) := Nat.testBit_or ..
theorem tb_xor (a b i : Nat) : (Nat.xor a b).testBit i = (a.testBit i ^^ b.testBit i) := Nat.testBit_xor ..
theorem nbeq {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases e : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true e) h
theorem tbMask_pow2 (w p : Nat) : tbMask w (Nat.pow 2 p) = w.testBit p := by
  unfold tbMask
  cases hw : w.testBit p
  · have hz : Nat.land w (Nat.pow 2 p) = 0 := Nat.eq_of_testBit_eq fun i => by
      rw [tb_land, show Nat.pow 2 p = 2 ^ p from rfl, Nat.testBit_two_pow, Nat.zero_testBit]
      by_cases hi : p = i
      · subst hi; rw [hw]; rfl
      · simp only [hi, decide_false, Bool.and_false]
    rw [hz]; rfl
  · have hnz : Nat.land w (Nat.pow 2 p) ≠ 0 := by
      intro hz
      have htb := congrArg (fun z => z.testBit p) hz
      rw [tb_land, show Nat.pow 2 p = 2 ^ p from rfl, Nat.testBit_two_pow, decide_eq_true rfl, Bool.and_true, hw, Nat.zero_testBit] at htb
      exact Bool.noConfusion htb
    rw [nbeq hnz]; rfl
theorem W_nb (o a b : Nat) : W (nb o a b) = bin o (W a) (W b) := by
  apply bit_ext; intro r; rw [bit_bin, bit_W, bit_W, bit_W]
  by_cases h0 : o = 0
  · subst h0; exact tb_land a b _
  by_cases h1 : o = 1
  · subst h1; exact tb_lor a b _
  by_cases h2 : o = 2
  · subst h2
    change (Nat.xor a (Nat.land a b)).testBit r.val = _
    rw [tb_xor, tb_land]; cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
  · unfold nb; rw [nbeq h0, nbeq h1, nbeq h2]; simp only [Bool.cond_false, h0, h1, h2, ite_false]
    rw [tb_xor, tb_land]; cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
theorem bin_four (u : Bool) (o : Nat) (h : (u || Nat.blt o 2) = true) : ∃ e, allowed u e ∧ ∀ a b, bin o a b = bin e a b := by
  cases u
  · refine ⟨o, Or.inl ?_, fun _ _ => rfl⟩; simpa only [Bool.false_or, Nat.blt_eq] using h
  · by_cases h : o < 4
    · exact ⟨o, Or.inr ⟨rfl, h⟩, fun _ _ => rfl⟩
    · refine ⟨3, Or.inr ⟨rfl, by omega⟩, fun a b => ?_⟩
      have h0 : o ≠ 0 := by omega
      have h1 : o ≠ 1 := by omega
      have h2 : o ≠ 2 := by omega
      simp only [bin, h0, h1, h2, Nat.reduceEqDiff, ite_false]
theorem W_full : W full = one := by
  apply bit_ext; intro r; rw [bit_W, bit_one]; revert r; decide +kernel
theorem W_inj {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : W a = W b) : a = b := by
  have := congrArg BitVec.toNat h
  simpa only [W, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using this
def rootsW (R : List Nat) : List Sig := R.map fun i => W (xN i)
def LowN (u : Bool) (R : List Nat) (T L : Nat) : Prop := Lower u (rootsW R) (W T) L
def baseOK (T : Nat) (R : List Nat) (E : List (Nat × Nat × Nat)) : Bool :=
  decide (T < 2 ^ 64) && !(T.testBit 0) && (E.map Prod.fst == R) && !R.isEmpty && decide (rootsW R).Nodup &&
  R.all (fun i => !((xN i).testBit 0)) &&
  E.all (fun e => decide (e.2.1 < 64) && decide (e.2.2 < 64) && (T.testBit e.2.1 != T.testBit e.2.2) &&
    R.all (fun i => i == e.1 || (xN i).testBit e.2.1 == (xN i).testBit e.2.2))
abbrev BaseP (T : Nat) (R : List Nat) : Prop :=
  T < 2 ^ 64 ∧ plainWord (W T) = true ∧ (rootsW R).Nodup ∧ (rootsW R).all plainWord = true ∧
  (∀ a ∈ rootsW R, Essential (W T) (rootsW R) a) ∧ proper (W T)
theorem baseOK_ok {T R E} (h : baseOK T R E = true) : BaseP T R := by
  simp only [baseOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.not_eq_true', List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hT, h0⟩, hE⟩, hne⟩, nd⟩, pr⟩, he⟩ := h
  have ess : ∀ a ∈ rootsW R, Essential (W T) (rootsW R) a := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    rw [← hE] at hi
    obtain ⟨e, hem, rfl⟩ := List.mem_map.mp hi
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := he e hem
    refine ⟨⟨e.2.1, h1⟩, ⟨e.2.2, h2⟩, ?_, ?_⟩
    · rw [bit_W, bit_W]; intro eq; simp only [eq, bne_self_eq_false, Bool.false_eq_true] at h3
    · intro v hv hne
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv
      rw [bit_W, bit_W]
      have := h4 j hj
      simp only [Bool.or_eq_true, beq_iff_eq] at this
      rcases this with rfl | this
      · exact absurd rfl hne
      · exact this
  refine ⟨hT, ?_, nd, ?_, ess, ?_⟩
  · have : bit 0 (W T) = false := (bit_W 0 T).trans h0; simp only [plainWord, this, Bool.not_false]
  · rw [List.all_eq_true]; intro a ha; obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    have : bit 0 (W (xN i)) = false := (bit_W 0 _).trans (by have hp := pr i hi; cases he : (xN i).testBit 0; exact he; rw [he] at hp; exact Bool.noConfusion hp)
    simp only [plainWord, this, Bool.not_false]
  · cases R with
    | nil => exact False.elim (Bool.noConfusion hne)
    | cons i R =>
      obtain ⟨r, s, hd, _⟩ := ess (W (xN i)) (List.mem_map_of_mem (List.mem_cons_self ..))
      constructor
      · intro hh; rw [hh, bit_zero, bit_zero] at hd; exact hd rfl
      · intro hh; rw [hh, bit_one, bit_one] at hd; exact hd rfl
theorem lowOf {u T R E K} (hB : baseOK T R E = true) (h : Impossible u (W T) K (rootsW R).toFinset) :
    LowN u R T (K + 1) := by
  have b := baseOK_ok hB
  exact lower_impossible b.2.2.2.2.2 b.2.1 b.2.2.2.1 b.2.2.2.2.1 h
theorem lowCount {u T R E K} (hB : baseOK T R E = true) (h : K + 2 ≤ R.length) : LowN u R T (K + 1) := by
  apply lowOf hB
  intro k hk run
  have b := baseOK_ok hB
  have := live_size run
  rw [List.toFinset_card_of_nodup b.2.2.1, rootsW, List.length_map] at this
  omega
theorem xN_tb : ∀ (i : Fin 6) (q : Fin 64), (xN i.val).testBit q.val = q.val.testBit i.val := by
  intro i; fin_cases i <;> decide +kernel
def childTwo (ws : List Sig) (a b : Sig) (d : Nat) (ka kb : Bool) : List Sig :=
  bin d a b :: kept ka a (kept kb b ((ws.erase a).erase b))
theorem erase_fin {l : List Sig} (h : l.Nodup) (a : Sig) : (l.erase a).toFinset = l.toFinset.erase a := by
  ext x; simp only [List.mem_toFinset, h.mem_erase_iff, Finset.mem_erase]
theorem enum_step {u} {T : Sig} {cap : Nat} {ws : List Sig} (hn : ws.Nodup) (out : T ∉ ws)
    (twoStep : ∀ a ∈ ws, ∀ b ∈ ws, ∀ d, allowed u d → ∀ ka kb, a ≠ b → bin d a b ∉ ws →
      proper (bin d a b) → (childTwo ws a b d ka kb).length ≤ cap →
      Impossible u T (cap - 1) (childTwo ws a b d ka kb).toFinset) :
    Impossible u T cap ws.toFinset := by
  classical
  intro k hk h
  generalize he : ws.toFinset = S at h
  induction h using Live.ind with
  | stop hp => exact out (List.mem_toFinset.mp (he.symm ▸ Finset.mem_singleton_self _))
  | @binary k U a b d hd ha hb hab hf tail _ =>
    have am : a ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_self _ _)
    have bm : b ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have fresh : bin d a b ∉ ws := fun h => hf (he ▸ List.mem_toFinset.mpr h)
    have hz := live_proper tail _ (Finset.mem_insert_self _ _)
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let rest := (ws.erase a).erase b
    have er : rest.toFinset = (ws.toFinset.erase a).erase b := by
      rw [show rest = (ws.erase a).erase b by rfl, erase_fin (hn.erase _) b, erase_fin hn a]
    have her : ((insert a (insert b U)).erase a).erase b = (U.erase a).erase b := by
      ext j; simp only [Finset.mem_erase, Finset.mem_insert]
      exact ⟨fun ⟨hbj, haj, hj⟩ => ⟨hbj, haj, hj.elim (fun h => absurd h haj) (fun h => h.elim (fun h => absurd h hbj) id)⟩,
             fun ⟨hbj, haj, hj⟩ => ⟨hbj, haj, Or.inr (Or.inr hj)⟩⟩
    have ke : (kept ka a (kept kb b rest)).toFinset = U := by
      rw [kept_fin, kept_fin, er, he, her]
      exact kept_insert_erase a b U
    have rn : rest.Nodup := (hn.erase _).erase _
    have ar : a ∉ rest := fun h => (hn.not_mem_erase) (List.mem_of_mem_erase h)
    have br : b ∉ rest := (hn.erase a).not_mem_erase
    have nk := kept_nd kb b rest rn br
    have ax : a ∉ kept kb b rest := by cases hkb : kb; exact ar; simp only [kept, ite_true, List.mem_cons, not_or]; exact ⟨hab, ar⟩
    have nd : (childTwo ws a b d ka kb).Nodup := by
      refine List.nodup_cons.mpr ⟨?_, kept_nd ka a _ nk ax⟩
      intro h; exact hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ke ▸ List.mem_toFinset.mpr h)))
    have eq : (childTwo ws a b d ka kb).toFinset = insert (bin d a b) U := by
      change (bin d a b :: kept ka a (kept kb b rest)).toFinset = _; rw [List.toFinset_cons, ke]
    have sc := live_size tail
    have len : (childTwo ws a b d ka kb).length ≤ cap := by rw [← List.toFinset_card_of_nodup nd, eq]; omega
    exact twoStep a am b bm d hd ka kb hab fresh hz len k (by omega) (eq.symm ▸ tail)
def opOK (u : Bool) (o : Nat) : Bool := u || Nat.blt o 2
def bl (b : Bool) : Nat := bif b then 1 else 0
def kidW (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Sig := W z :: kept ka (W a) (kept kb (W b) (rest.map W))
def mem1 (z : Nat) (l : List Nat) : Bool := l.any fun x => Nat.beq x z
def kidRaw (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Nat :=
  z :: (bif ka then a :: (bif kb then b :: rest else rest) else bif kb then b :: rest else rest)
theorem kidRaw_fin (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((kidRaw rest a b z ka kb).map W).toFinset = (kidW rest a b z ka kb).toFinset := by
  ext v; cases ka <;> cases kb <;> simp only [kidRaw, kidW, kept, Bool.cond_false, Bool.cond_true, Bool.false_eq_true, ite_true, ite_false, List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, List.mem_map]
theorem kidRaw_len (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    (kidRaw rest a b z ka kb).length = (kidW rest a b z ka kb).length := by
  cases ka <;> cases kb <;> simp only [kidRaw, kidW, kept, Bool.cond_false, Bool.cond_true, Bool.false_eq_true, ite_true, ite_false, List.length_cons, List.length_map]
theorem mem_kidRaw {rest : List Nat} {a b z x : Nat} {ka kb : Bool} (hx : x ∈ kidRaw rest a b z ka kb) :
    x = z ∨ (ka = true ∧ x = a) ∨ (kb = true ∧ x = b) ∨ x ∈ rest := by
  cases ka <;> cases kb <;> simp only [kidRaw, Bool.cond_false, Bool.cond_true, List.mem_cons] at hx
  · exact hx.elim (fun h => Or.inl h) (fun h => Or.inr (Or.inr (Or.inr h)))
  · exact hx.elim (fun h => Or.inl h) (fun h => h.elim (fun h => Or.inr (Or.inr (Or.inl ⟨rfl, h⟩))) (fun h => Or.inr (Or.inr (Or.inr h))))
  · exact hx.elim (fun h => Or.inl h) (fun h => h.elim (fun h => Or.inr (Or.inl ⟨rfl, h⟩)) (fun h => Or.inr (Or.inr (Or.inr h))))
  · exact hx.elim (fun h => Or.inl h) (fun h => h.elim (fun h => Or.inr (Or.inl ⟨rfl, h⟩)) (fun h => h.elim (fun h => Or.inr (Or.inr (Or.inl ⟨rfl, h⟩))) (fun h => Or.inr (Or.inr (Or.inr h)))))
theorem kidRaw_nd {rest : List Nat} {a b z : Nat} {ka kb : Bool} (nk : (kidW rest a b z ka kb).Nodup) :
    ((kidRaw rest a b z ka kb).map W).Nodup := by
  apply List.dedup_eq_self.mp; apply (List.dedup_sublist _).eq_of_length
  have c1 : ((kidRaw rest a b z ka kb).map W).toFinset.card = (kidW rest a b z ka kb).length := by
    rw [kidRaw_fin, List.toFinset_card_of_nodup nk]
  rw [List.card_toFinset] at c1; rw [c1, List.length_map, kidRaw_len]
def nth : List α → Nat → Option α
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, n + 1 => nth xs n
theorem nth_mem : ∀ {l : List α} {n : Nat} {x : α}, nth l n = some x → x ∈ l
  | [], _, _, h => by cases h
  | _ :: _, 0, _, h => by cases h; exact List.mem_cons_self ..
  | _ :: _, _ + 1, _, h => List.mem_cons_of_mem _ (nth_mem h)
def asc : List Nat → Bool
  | [] => true
  | [x] => Nat.blt x (2 ^ 64)
  | x :: y :: l => Nat.blt x y && asc (y :: l)
theorem asc_ok {l : List Nat} (h : asc l = true) : l.Pairwise (· < ·) ∧ ∀ x ∈ l, x < 2 ^ 64 := by
  induction l with
  | nil => exact ⟨List.Pairwise.nil, fun _ h => by cases h⟩
  | cons x l ih =>
    cases l with
    | nil => simp only [asc, Nat.blt_eq] at h; exact ⟨List.pairwise_singleton _ _, fun v hv => by rw [List.mem_singleton.mp hv]; exact h⟩
    | cons y l =>
      simp only [asc, Bool.and_eq_true, Nat.blt_eq] at h
      obtain ⟨i1, i2⟩ := ih h.2
      have hy := List.pairwise_cons.mp i1
      refine ⟨List.pairwise_cons.mpr ⟨fun v hv => ?_, i1⟩, fun v hv => ?_⟩
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1
        · exact h.1.trans (hy.1 v hv)
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1.trans (i2 y (List.mem_cons_self ..))
        · exact i2 v hv
theorem asc_nodup {l : List Nat} (h : asc l = true) : l.Nodup ∧ (l.map W).Nodup := by
  obtain ⟨h1, h2⟩ := asc_ok h
  have nd : l.Nodup := h1.imp (fun h => Nat.ne_of_lt h)
  refine ⟨nd, nd.map_on fun x hx y hy e => W_inj (h2 x hx) (h2 y hy) e⟩
def LevelN (u : Bool) (T k : Nat) (Ws : List (List Nat)) : Prop :=
  ∀ s ∈ Ws, Impossible u (W T) k (s.map W).toFinset
theorem LevelN_nil (u T k) : LevelN u T k [] := fun _ h => by cases h
theorem LevelN_append {u T k D1 D2} (h1 : LevelN u T k D1) (h2 : LevelN u T k D2) : LevelN u T k (D1 ++ D2) := by
  intro st hst; rcases List.mem_append.mp hst with h | h
  · exact h1 st h
  · exact h2 st h
private lemma not_skip_of {z : Nat} {s : List Nat} (hnot0 : W z ≠ zero) (hnot1 : W z ≠ one) (hfresh : W z ∉ s.map W) :
    (Nat.beq z 0 || Nat.beq z full || mem1 z s) = false := by
  cases h : Nat.beq z 0 || Nat.beq z full || mem1 z s
  · rfl
  · simp only [Bool.or_eq_true] at h
    rcases h with (hz0 | hzf) | hzs
    · exact False.elim (hnot0 (by rw [Nat.eq_of_beq_eq_true hz0]; rfl))
    · exact False.elim (hnot1 (by rw [Nat.eq_of_beq_eq_true hzf]; exact W_full))
    · obtain ⟨y, hy, e⟩ := List.any_eq_true.mp hzs
      exact False.elim (hfresh (by rw [← Nat.eq_of_beq_eq_true e]; exact List.mem_map_of_mem hy))
theorem lowSearch {u R T E K W'} (hB : baseOK T R E = true) (hI : LevelN u T K W')
    (h : W'.contains (R.map xN) = true) : LowN u R T (K + 1) := by
  apply lowOf hB
  simp only [List.contains_eq_mem, decide_eq_true_eq] at h
  have := hI (R.map xN) h
  simpa only [rootsW, List.map_map, Function.comp_def] using this
def restrictRows {R S : Type} (rows : S → R) (a : Wire R) : Wire S := fun r => a (rows r)
theorem restrict_kept {R S : Type} (rows : S → R) (k : Bool) (a : Wire R) (ws) :
    (kept k a ws).map (restrictRows rows) = kept k (restrictRows rows a) (ws.map (restrictRows rows)) := by cases k <;> rfl
theorem restrict_comb {R S : Type} (rows : S → R) (d) (a b : Wire R) :
    restrictRows rows (comb d a b) = comb d (restrictRows rows a) (restrictRows rows b) := by unfold comb; split_ifs <;> rfl
theorem restrict_run {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws) :
    Run u (restrictRows rows goal) s (ws.map (restrictRows rows)) := by
  induction h using Run.ind with
  | stop => exact Run.stop
  | perm p _ ih => exact Run.perm (p.map _) ih
  | two op hd ka kb _ ih => simp only [List.map_cons, restrict_kept, restrict_comb] at ih ⊢; exact Run.two op hd ka kb ih
theorem projected_bound {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws)
    (nc : ¬Constant (restrictRows rows goal)) {roots : List (Wire S)} {p bank L}
    (hp : Reach u roots p bank) (hs : supply u bank (ws.map (restrictRows rows)))
    (hl : ∀ q bs, Reach u roots q bs → Available u bs (restrictRows rows goal) → L ≤ q) :
    L + mass (ws.map (restrictRows rows)) ≤ p + s := by
  obtain ⟨q, bs, hq, ht, hle⟩ := contraction nc (restrict_run rows h) roots hp hs
  have hqle := hl q bs hq ht
  omega
abbrev SliceD := Nat × Nat × List Nat × Bool
def SliceProp (u : Bool) (R : List Nat) (T : Nat) (s : SliceD) : Prop :=
  (∃ (f : Row → Row) (roots : List Sig), (∀ r, bit (f r) (W s.1) = true) ∧
    (∀ a ∈ rootsW R, Available u (roots.map observe) (restrictRows f (observe a))) ∧
    ¬Constant (restrictRows f (observe (W T))) ∧
    ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (restrictRows f (observe (W T))) → s.2.1 ≤ p) ∧
  ∀ v ∈ s.2.2.1, v ∈ R
def nodupB : List Nat → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && nodupB xs
theorem nodupB_ok {l : List Nat} (h : nodupB l = true) : l.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    simp only [nodupB, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at h
    exact List.nodup_cons.mpr ⟨h.1, ih h.2⟩
def rowOf : List Nat → Nat → Nat → Nat
  | [], w, _ => w
  | v :: vs, w, r => rowOf vs (Nat.lor w (if Nat.beq (Nat.mod r 2) 1 then Nat.pow 2 v else 0)) (r / 2)
theorem tb_bit_add (v i : Nat) (b : Bool) :
    (if b = true then Nat.pow 2 v else 0 : Nat).testBit i = (b && decide (i = v)) := by
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_testBit, Bool.false_and]
  · simp only [↓reduceIte, Bool.true_and, show Nat.pow 2 v = 2 ^ v from rfl]
    by_cases h : i = v
    · subst h; rw [Nat.testBit_two_pow_self, decide_eq_true rfl]
    · rw [Nat.testBit_two_pow, decide_eq_false (Ne.symm h), decide_eq_false h]
theorem rowOf_lt (vs : List Nat) (w r : Nat) (hw : w < 64) (hv : ∀ v ∈ vs, v < 6) :
    rowOf vs w r < 64 := by
  induction vs generalizing w r with
  | nil => exact hw
  | cons v vs ih =>
    apply ih _ _ _ (fun x hx => hv x (List.mem_cons_of_mem v hx))
    have hv6 : v < 6 := hv v (List.mem_cons_self ..)
    change Nat.lor w (if Nat.beq (Nat.mod r 2) 1 = true then Nat.pow 2 v else 0) < 2 ^ 6
    refine Nat.or_lt_two_pow hw ?_
    split_ifs
    · exact Nat.pow_lt_pow_right (by omega) hv6
    · decide
theorem rowOf_tb_not_mem (vs : List Nat) (w r i : Nat) (hi : i ∉ vs) :
    (rowOf vs w r).testBit i = w.testBit i := by
  induction vs generalizing w r with
  | nil => rfl
  | cons v vs ih =>
    have hne : i ≠ v := fun h => hi (h ▸ List.mem_cons_self ..)
    have hni : i ∉ vs := fun h => hi (List.mem_cons_of_mem v h)
    rw [rowOf, ih _ _ hni, tb_lor, tb_bit_add, decide_eq_false hne, Bool.and_false, Bool.or_false]
theorem rowOf_tb_get (vs : List Nat) (w r j : Nat) (hj : j < vs.length) (nd : vs.Nodup)
    (hw : ∀ v ∈ vs, w.testBit v = false) :
    (rowOf vs w r).testBit vs[j] = r.testBit j := by
  induction vs generalizing w r j with
  | nil => exact absurd hj (Nat.not_lt_zero _)
  | cons v vs ih =>
    obtain ⟨hv_not, nd_vs⟩ := List.nodup_cons.mp nd
    cases j with
    | zero =>
      simp only [rowOf, List.getElem_cons_zero]
      rw [rowOf_tb_not_mem vs _ _ v hv_not, tb_lor, tb_bit_add, hw v (List.mem_cons_self ..), mod2_eq_tb, decide_eq_true rfl, Bool.and_true, Bool.false_or]
    | succ j =>
      simp only [rowOf, List.getElem_cons_succ]
      have hj' : j < vs.length := by simp only [List.length_cons, Nat.add_lt_add_iff_right] at hj; exact hj
      have hw' : ∀ x ∈ vs, (Nat.lor w (if Nat.beq (Nat.mod r 2) 1 = true then Nat.pow 2 v else 0)).testBit x = false := by
        intro x hx
        have hxv : x ≠ v := fun h => hv_not (h ▸ hx)
        rw [tb_lor, tb_bit_add, hw x (List.mem_cons_of_mem v hx), decide_eq_false hxv, Bool.and_false, Bool.or_false]
      rw [ih _ (r / 2) j hj' nd_vs hw', ← Nat.pow_one 2, ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight, Nat.add_comm 1 j]
def sliceChk (u : Bool) (R : List Nat) (T : Nat) (R' : List Nat) (G d : Nat) (vs : List Nat) (w : Nat) (flip : Bool) : Bool :=
  (!flip || u) &&
  Nat.blt w 64 &&
  R.all (fun i => Nat.blt i 6) &&
  vs.all (fun v => R.contains v && !(tbF w v)) &&
  nodupB vs &&
  (List.range vs.length).all (fun j => Nat.blt j 6 && R'.contains j) &&
  (List.range 64).all (fun r => let q := rowOf vs w r; tbF d q && ((tbF T q ^^ flip) == tbF G r))
theorem mkSlice {u R T E R' E' G d L vs w flip} (_hB : baseOK T R E = true) (hB' : baseOK G R' E' = true)
    (hL : LowN u R' G L) (h : sliceChk u R T R' G d vs w flip = true) : SliceProp u R T (d, L, vs, flip) := by
  have b' := baseOK_ok hB'
  simp only [sliceChk, tbF_eq, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq,
    Bool.not_eq_true', Nat.blt_eq, List.contains_eq_mem, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hfu, hw64⟩, hR6⟩, hvs⟩, hnd⟩, hR'⟩, hr⟩ := h
  have hv6 : ∀ v ∈ vs, v < 6 := fun v hv' => hR6 v (hvs v hv').1
  have nd_vs : vs.Nodup := nodupB_ok hnd
  let f : Row → Row := fun r => ⟨rowOf vs w r.val, rowOf_lt vs w r.val hw64 hv6⟩
  have fe (r : Row) (a : Nat) : bit (f r) (W a) = a.testBit (f r).val := bit_W _ _
  have hdom : ∀ r, bit (f r) (W d) = true := fun r => (fe r d).trans (hr r.val r.isLt).1
  have hav : ∀ a ∈ rootsW R, Available u ((rootsW R').map observe) (restrictRows f (observe a)) := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    have hi6 : i < 6 := hR6 i hi
    by_cases hiv : i ∈ vs
    · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hiv
      obtain ⟨hj6, hjR'⟩ := hR' j hj
      have e : restrictRows f (observe (W (xN vs[j]))) = observe (W (xN j)) := by
        funext r
        change bit (f r) (W (xN vs[j])) = bit r (W (xN j))
        rw [fe, bit_W, xN_tb ⟨vs[j], hi6⟩ (f r), xN_tb ⟨j, hj6⟩ r]
        exact rowOf_tb_get vs w r.val j hj nd_vs (fun x hx => (hvs x hx).2)
      rw [e]; exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hjR'))
    · have e : restrictRows f (observe (W (xN i))) = fun _ => w.testBit i := by
        funext r
        change bit (f r) (W (xN i)) = w.testBit i
        rw [fe, xN_tb ⟨i, hi6⟩ (f r)]
        exact rowOf_tb_not_mem vs w r.val i hiv
      exact Or.inr (Or.inl ⟨w.testBit i, e⟩)
  refine ⟨⟨f, rootsW R', hdom, hav, ?_, ?_⟩, fun v hv' => (hvs v hv').1⟩
  · cases flip
    · have obs : restrictRows f (observe (W T)) = observe (W G) := by
        funext r; change bit (f r) (W T) = bit r (W G); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_false] at hq; exact hq
      rw [obs]; exact observe_proper b'.2.2.2.2.2
    · have hu : u = true := hfu.resolve_left (fun hh => Bool.noConfusion hh)
      have obs : restrictRows f (observe (W T)) = inv (observe (W G)) := by
        funext r; change bit (f r) (W T) = !(bit r (W G)); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_true] at hq
        rw [← hq, Bool.not_not]
      rw [obs]; exact fun hc => observe_proper b'.2.2.2.2.2 (by rw [← inv_inv' (observe (W G))]; exact inv_constant hc)
  · cases flip
    · have obs : restrictRows f (observe (W T)) = observe (W G) := by
        funext r; change bit (f r) (W T) = bit r (W G); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_false] at hq; exact hq
      rw [obs]; exact hL
    · have hu : u = true := hfu.resolve_left (fun hh => Bool.noConfusion hh)
      have obs : restrictRows f (observe (W T)) = inv (observe (W G)) := by
        funext r; change bit (f r) (W T) = !(bit r (W G)); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_true] at hq
        rw [← hq, Bool.not_not]
      intro p bank hrp ha
      rw [obs] at ha
      have ha' := avail_inv hu ha
      rw [inv_inv'] at ha'
      exact hL p bank hrp ha'
def av (u : Bool) (d : Nat) (P : List Nat) (v : Nat) : Bool :=
  let m := Nat.land v d
  Nat.beq m 0 || Nat.beq m d || P.any (fun x => Nat.beq x m || (u && Nat.beq x (Nat.xor d m)))
def cn (d v : Nat) : Nat :=
  let m := Nat.land v d
  bif Nat.beq m 0 || Nat.beq m d then 1 else 0
def sumc (d : Nat) : List Nat → Nat
  | [] => 0
  | v :: l => Nat.add (cn d v) (sumc d l)
def mkPool (u : Bool) (P : List Nat) : List (Nat × Nat × Nat) → List Nat
  | [] => P
  | c :: cs => mkPool u (bif opOK u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) cs
def initPool (d : Nat) (vs : List Nat) : List Nat := vs.map fun v => Nat.land (xN v) d
abbrev RF (f : Row → Row) (v : Nat) : Wire Row := restrictRows f (observe (W v))
def PS (u : Bool) (f : Row → Row) (bank : List (Wire Row)) (P : List Nat) : Prop := ∀ v ∈ P, Available u bank (RF f v)
theorem rf_apply (f : Row → Row) (v : Nat) (r : Row) : RF f v r = v.testBit (f r).val := bit_W _ _
theorem rf_land {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (v : Nat) : RF f (Nat.land v d) = RF f v := by
  funext r; have h := dom r; rw [bit_W] at h; rw [rf_apply, rf_apply]
  have : (Nat.land v d).testBit (f r).val = (v.testBit (f r).val && d.testBit (f r).val) := Nat.testBit_and ..
  rw [this, h, Bool.and_true]
theorem rf_zero {f : Row → Row} : RF f 0 = fun _ => false := by funext r; rw [rf_apply]; exact Nat.zero_testBit _
theorem rf_dom {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) : RF f d = fun _ => true := by funext r; exact dom r
theorem rf_xor {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (m : Nat) : RF f (Nat.xor d m) = inv (RF f m) := by
  funext r; have h := dom r; rw [bit_W] at h; change RF f (Nat.xor d m) r = !(RF f m r); rw [rf_apply, rf_apply]
  have : (Nat.xor d m).testBit (f r).val = ((d.testBit (f r).val) ^^ (m.testBit (f r).val)) := Nat.testBit_xor ..
  rw [this, h, Bool.true_xor]
theorem cn_ok {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (v : Nat) : cn d v ≤ cost (RF f v) := by
  change (bif (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d) then 1 else 0) ≤ _
  cases h : (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d)
  · exact Nat.zero_le _
  · have c : Constant (RF f v) := by
      rw [← rf_land dom v]; rw [Bool.or_eq_true] at h
      rcases h with h | h
      · rw [Nat.eq_of_beq_eq_true h, rf_zero]; exact ⟨false, rfl⟩
      · rw [Nat.eq_of_beq_eq_true h, rf_dom dom]; exact ⟨true, rfl⟩
    simp only [cost, c, ↓reduceIte]; exact Nat.le_refl 1
theorem av_ok {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P v} (hP : PS u f bank P)
    (h : av u d P v = true) : Available u bank (RF f v) := by
  simp only [av, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true] at h
  rw [← rf_land dom v]
  rcases h with (h | h) | ⟨x, hx, h | ⟨hu, h⟩⟩
  · rw [Nat.eq_of_beq_eq_true h, rf_zero]; exact Or.inr (Or.inl ⟨false, rfl⟩)
  · rw [Nat.eq_of_beq_eq_true h, rf_dom dom]; exact Or.inr (Or.inl ⟨true, rfl⟩)
  · rw [← Nat.eq_of_beq_eq_true h]; exact hP x hx
  · have e := hP x hx; rw [Nat.eq_of_beq_eq_true h, rf_xor dom] at e
    have e' := avail_inv hu e; rwa [inv_inv'] at e'
theorem pay_nb {u} {f : Row → Row} {roots bank p P} (o a b : Nat) (ho : opOK u o = true) (hr : Reach u roots p bank) (hP : PS u f bank P)
    (ha : Available u bank (RF f a)) (hb : Available u bank (RF f b)) :
    ∃ next, Reach u roots (p + 1) next ∧ PS u f next P ∧ Available u next (RF f (nb o a b)) ∧ ∀ v, Available u bank v → Available u next v := by
  obtain ⟨e, he, heq⟩ := bin_four u o ho
  have hn : RF f (nb o a b) = comb e (RF f a) (RF f b) := by unfold RF; rw [W_nb, heq, obs_bin, restrict_comb]
  obtain ⟨op, x, y, e1, hx, hy, _, _⟩ := comb_prime (d := e) he ha hb
  refine ⟨_, Reach.two op hr hx hy, fun v hv => available_cons _ (hP v hv), ?_, fun v hv => available_cons _ hv⟩
  rw [hn, e1]; exact Or.inl (List.mem_cons_self ..)
theorem getD_ps {u} {f : Row → Row} {bank P} (hP : PS u f bank P) (i : Nat) : Available u bank (RF f (P.getD i 0)) := by
  rw [List.getD_eq_getElem?_getD]
  cases h : P[i]? with
  | none => exact Or.inr (Or.inl ⟨false, rf_zero⟩)
  | some a => exact hP a (List.mem_of_getElem? h)
theorem mkPool_ok {u} {f : Row → Row} {roots} (cs : List (Nat × Nat × Nat)) {bank p P} (hr : Reach u roots p bank)
    (hP : PS u f bank P) : ∃ next, Reach u roots (p + cs.length) next ∧ PS u f next (mkPool u P cs) := by
  induction cs generalizing bank p P with
  | nil => exact ⟨bank, hr, hP⟩
  | cons c cs ih =>
    have big : ∃ next, Reach u roots (p + 1) next ∧ PS u f next (bif opOK u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) := by
      cases ho : opOK u c.1
      · refine ⟨_, Reach.two false hr (Or.inr (Or.inl ⟨false, rfl⟩)) (Or.inr (Or.inl ⟨false, rfl⟩)), fun v hv => available_cons _ (hP v hv)⟩
      · obtain ⟨next, h1, h2, h3, _⟩ := pay_nb c.1 _ _ ho hr hP (getD_ps hP c.2.1) (getD_ps hP c.2.2)
        refine ⟨next, h1, fun v hv => ?_⟩
        rw [Bool.cond_true] at hv
        rcases List.mem_append.mp hv with hv | hv
        · exact h2 v hv
        · rw [List.mem_singleton.mp hv]; exact h3
    obtain ⟨next, h1, this⟩ := big
    obtain ⟨out, o1, o2⟩ := ih h1 this
    exact ⟨out, by rw [List.length_cons, show p + (cs.length + 1) = p + 1 + cs.length by omega]; exact o1, o2⟩
abbrev CutV := Nat × Nat × Nat × List Nat
def avD (u : Bool) (d : Nat) (P : List Nat) (m : Nat) : Bool :=
  let dm := Nat.xor d m
  P.any (fun x => Nat.beq x m || (u && Nat.beq x dm))
def cutRest (u : Bool) (d : Nat) (P : List Nat) : List Nat → Nat → Option Nat
  | [], acc => some acc
  | v :: vs, acc =>
    let m := Nat.land v d
    if Nat.beq m 0 || Nat.beq m d then cutRest u d P vs (Nat.add acc 1)
    else if avD u d P m then cutRest u d P vs acc
    else none
def keepC (d : Nat) (ka : Bool) (a : Nat) : Nat := bif ka then cn d a else 0
def cutEval (u : Bool) (k : Nat) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (c : CutV) : Bool :=
  match cutRest u c.1 c.2.2.2 rest 0 with
  | none => false
  | some s0 =>
    let ma := Nat.land a c.1
    let ca := Nat.beq ma 0 || Nat.beq ma c.1
    if ka && !(ca || avD u c.1 c.2.2.2 ma) then false else
    let mb := Nat.land b c.1
    let cb := Nat.beq mb 0 || Nat.beq mb c.1
    if kb && !(cb || avD u c.1 c.2.2.2 mb) then false else
    let mz := Nat.land z c.1
    let cz := Nat.beq mz 0 || Nat.beq mz c.1
    let sum := Nat.add s0 (Nat.add (bif cz then 1 else 0) (Nat.add (bif ka && ca then 1 else 0) (bif kb && cb then 1 else 0)))
    if cz || avD u c.1 c.2.2.2 mz then Nat.blt (Nat.add k c.2.2.1) (Nat.add c.2.1 sum)
    else (ca || avD u c.1 c.2.2.2 ma) && (cb || avD u c.1 c.2.2.2 mb) &&
      Nat.blt (Nat.add (Nat.add k c.2.2.1) 1) (Nat.add c.2.1 sum)
theorem avD_ok {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P} (hP : PS u f bank P) {v}
    (h : (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d || avD u d P (Nat.land v d)) = true) :
    Available u bank (RF f v) :=
  av_ok dom hP (by simpa only [av, avD] using h)
theorem cutRest_ok {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P} (hP : PS u f bank P) :
    ∀ (l : List Nat) (acc s0 : Nat), cutRest u d P l acc = some s0 →
      (∀ v ∈ l, Available u bank (RF f v)) ∧ acc + sumc d l = s0
  | [], acc, s0, h => by
    simp only [cutRest, Option.some.injEq] at h
    exact ⟨fun _ hv => (by cases hv), by rw [sumc, Nat.add_zero]; exact h⟩
  | v :: vs, acc, s0, h => by
    unfold cutRest at h; dsimp only at h
    cases hc : Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
      cases ha : avD u d P (Nat.land v d)
      · simp only [ha, Bool.false_eq_true, ↓reduceIte] at h; cases h
      · simp only [ha, ↓reduceIte] at h
        obtain ⟨ih1, ih2⟩ := cutRest_ok dom hP vs acc s0 h
        refine ⟨fun x hx => ?_, ?_⟩
        · rcases List.mem_cons.mp hx with rfl | hx
          · exact avD_ok dom hP (by rw [ha, Bool.or_true])
          · exact ih1 x hx
        · change acc + (Nat.add (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then 1 else 0) (sumc d vs)) = s0
          rw [hc]; simp only [Bool.cond_false, Nat.add_eq, Nat.zero_add]; exact ih2
    · simp only [hc, ↓reduceIte] at h
      obtain ⟨ih1, ih2⟩ := cutRest_ok dom hP vs (Nat.add acc 1) s0 h
      refine ⟨fun x hx => ?_, ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact avD_ok dom hP (by rw [hc, Bool.true_or])
        · exact ih1 x hx
      · change acc + (Nat.add (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then 1 else 0) (sumc d vs)) = s0
        rw [hc]
        simp only [Bool.cond_true, Nat.add_eq] at ih2 ⊢
        omega
theorem sumc_ok {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (l : List Nat) :
    sumc d l ≤ mass (l.map (RF f)) := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons v l ih => rw [List.map_cons, mass_cons]; exact Nat.add_le_add (cn_ok dom v) ih
theorem mass_keep {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (ka : Bool) (a : Nat) (l : List (Wire Row)) :
    keepC d ka a + mass l ≤ mass (kept ka (RF f a) l) := by
  cases ka
  · simp only [keepC, kept, Bool.cond_false, Bool.false_eq_true, ite_false, Nat.zero_add, Nat.le_refl]
  · exact Nat.add_le_add_right (cn_ok dom a) _
theorem kid_map (f : Row → Row) (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((kidW rest a b z ka kb).map observe).map (restrictRows f) =
      RF f z :: kept ka (RF f a) (kept kb (RF f b) (rest.map (RF f))) := by
  cases ka <;> cases kb <;> simp only [kidW, kept, Bool.false_eq_true, ite_true, ite_false, List.map_cons, List.map_map, Function.comp_def, RF]
def CutP (u : Bool) (_R : List Nat) (T : Nat) (c : CutV) : Prop :=
  ∃ (f : Row → Row) (roots : List Sig) (bank : List (Wire Row)), (∀ r, bit (f r) (W c.1) = true) ∧
    ¬Constant (restrictRows f (observe (W T))) ∧ Reach u (roots.map observe) c.2.2.1 bank ∧ PS u f bank c.2.2.2 ∧
    ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (restrictRows f (observe (W T))) → c.2.1 ≤ p
theorem cut_sound {u R T c k rest a b o ka kb} (hc : CutP u R T c) (ho : opOK u o = true)
    (nd : (kidW rest a b (nb o a b) ka kb).Nodup)
    (h : cutEval u k rest a b (nb o a b) ka kb c = true) :
    Impossible u (W T) k (kidW rest a b (nb o a b) ka kb).toFinset := by
  obtain ⟨f, roots, bank, dom, nc, hr, hP, lo⟩ := hc
  unfold cutEval at h
  cases hr0 : cutRest u c.1 c.2.2.2 rest 0 with
  | none => rw [hr0] at h; exact Bool.noConfusion h
  | some s0 =>
    rw [hr0] at h; dsimp only at h
    obtain ⟨h1, hs0⟩ := cutRest_ok dom hP rest 0 s0 hr0
    simp only [Nat.zero_add] at hs0
    set ma := Nat.land a c.1
    set ca := Nat.beq ma 0 || Nat.beq ma c.1
    set mb := Nat.land b c.1
    set cb := Nat.beq mb 0 || Nat.beq mb c.1
    set mz := Nat.land (nb o a b) c.1
    set cz := Nat.beq mz 0 || Nat.beq mz c.1
    have hka : ka = true → (ca || avD u c.1 c.2.2.2 ma) = true := by
      intro hkt; subst hkt; simp only [Bool.true_and] at h
      cases hx : (ca || avD u c.1 c.2.2.2 ma)
      · rw [hx] at h; exact Bool.noConfusion h
      · rfl
    simp only [show (ka && !(ca || avD u c.1 c.2.2.2 ma)) = false by cases ka; rfl; simp only [Bool.true_and, hka rfl, Bool.not_true], Bool.false_eq_true, ↓reduceIte] at h
    have hkb : kb = true → (cb || avD u c.1 c.2.2.2 mb) = true := by
      intro hkt; subst hkt; simp only [Bool.true_and] at h
      cases hx : (cb || avD u c.1 c.2.2.2 mb)
      · rw [hx] at h; exact Bool.noConfusion h
      · rfl
    simp only [show (kb && !(cb || avD u c.1 c.2.2.2 mb)) = false by cases kb; rfl; simp only [Bool.true_and, hkb rfl, Bool.not_true], Bool.false_eq_true, ↓reduceIte] at h
    have hsum : s0 + ((bif cz then 1 else 0) + ((bif ka && ca then 1 else 0) + (bif kb && cb then 1 else 0))) =
        (sumc c.1 rest + cn c.1 (nb o a b)) + (keepC c.1 ka a + keepC c.1 kb b) := by
      have e1 : (bif cz then 1 else 0) = cn c.1 (nb o a b) := rfl
      have e2 : (bif ka && ca then 1 else 0) = keepC c.1 ka a := by cases ka <;> rfl
      have e3 : (bif kb && cb then 1 else 0) = keepC c.1 kb b := by cases kb <;> rfl
      rw [← hs0, e1, e2, e3]; omega
    have key : ∃ q bank', Reach u (roots.map observe) q bank' ∧ PS u f bank' c.2.2.2 ∧ Available u bank' (RF f (nb o a b)) ∧
        (∀ v, Available u bank v → Available u bank' v) ∧
        k + q < c.2.1 + ((sumc c.1 rest + cn c.1 (nb o a b)) + (keepC c.1 ka a + keepC c.1 kb b)) := by
      cases hz : cz || avD u c.1 c.2.2.2 mz
      · simp only [hz, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.blt_eq] at h
        obtain ⟨⟨ha', hb'⟩, hlt⟩ := h
        obtain ⟨next, n1, n2, n3, n4⟩ := pay_nb o a b ho hr hP (avD_ok dom hP ha') (avD_ok dom hP hb')
        refine ⟨_, next, n1, n2, n3, n4, ?_⟩
        simp only [Nat.add_eq] at hlt
        rw [hsum] at hlt
        exact hlt
      · simp only [hz, ↓reduceIte, Nat.blt_eq] at h
        refine ⟨_, bank, hr, hP, avD_ok dom hP hz, fun _ h => h, ?_⟩
        simp only [Nat.add_eq] at h
        rw [hsum] at h
        exact h
    obtain ⟨q, bank', r1, r2, r3, hadv, r4⟩ := key
    intro k' hk run
    have supp : supply u bank' (((kidW rest a b (nb o a b) ka kb).map observe).map (restrictRows f)) := by
      rw [kid_map]
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact r3
      have kb' : ∀ v ∈ kept kb (RF f b) (rest.map (RF f)), Available u bank' v := by
        intro v hv
        cases kb
        · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv; exact hadv _ (h1 x hx)
        · rcases List.mem_cons.mp hv with rfl | hv
          · exact avD_ok dom r2 (hkb rfl)
          · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv; exact hadv _ (h1 x hx)
      cases ka
      · exact kb' v hv
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact avD_ok dom r2 (hka rfl)
        · exact kb' v hv
    have bound := projected_bound f (list_run run _ nd rfl) nc r1 supp lo
    rw [kid_map, mass_cons] at bound
    have m1 := mass_keep dom ka a (kept kb (RF f b) (rest.map (RF f)))
    have m2 := mass_keep dom kb b (rest.map (RF f))
    have m3 := sumc_ok dom rest
    have m4 := cn_ok dom (nb o a b)
    omega
def mkCut (u : Bool) (Z : List SliceD) (c : Nat × List (Nat × Nat × Nat)) : CutV :=
  let s := Z.getD c.1 (0, 0, [], false)
  (s.1, s.2.1, c.2.length, mkPool u (initPool s.1 s.2.2.1) c.2)
theorem cutsGood {u R T} {Z : List SliceD} {C : List (Nat × List (Nat × Nat × Nat))} (hZ : ∀ s ∈ Z, SliceProp u R T s)
    (hC : C.all (fun c => Nat.blt c.1 Z.length) = true) : ∀ c ∈ C.map (mkCut u Z), CutP u R T c := by
  intro c hc
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hc
  have hi : q.1 < Z.length := by simpa only [Nat.blt_eq] using List.all_eq_true.mp hC q hq
  have hm : Z.getD q.1 (0, 0, [], false) ∈ Z := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact List.getElem_mem hi
  obtain ⟨⟨f, roots, dom, base, nc, lo⟩, hv⟩ := hZ _ hm
  have ps : PS u f (roots.map observe) (initPool (Z.getD q.1 (0, 0, [], false)).1 (Z.getD q.1 (0, 0, [], false)).2.2.1) := by
    intro v hv'
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv'
    rw [rf_land dom]
    exact base _ (List.mem_map_of_mem (hv j hj))
  obtain ⟨bank, b1, b2⟩ := mkPool_ok q.2 (Reach.start (u := u) (roots := roots.map observe)) ps
  exact ⟨f, roots, bank, dom, nc, by simpa only [mkCut, Nat.zero_add] using b1, b2, lo⟩
def rename (f : Row → Row) (a : Sig) := table fun r => bit (f r) a
theorem bit_rename (f : Row → Row) (a : Sig) (r : Row) : bit r (rename f a) = bit (f r) a := bit_table _ _
theorem rename_bin (f : Row → Row) (d : Nat) (a b : Sig) : rename f (bin d a b) = bin d (rename f a) (rename f b) := by
  apply bit_ext; intro r; simp only [bit_rename, bit_bin]
theorem rename_inj (f : Row → Row) (onto : Function.Surjective f) : Function.Injective (rename f) := by
  intro a b h
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  obtain ⟨r, hr⟩ := onto ⟨j, hj⟩
  have he := congrArg (bit r) h
  change bit ⟨j, hj⟩ a = bit ⟨j, hj⟩ b
  rw [bit_rename, bit_rename, hr] at he
  exact he
theorem rename_constants (f : Row → Row) : rename f zero = zero ∧ rename f one = one := by
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro j hj
  · exact (bit_rename f zero ⟨j, hj⟩).trans ((bit_zero _).trans (bit_zero ⟨j, hj⟩).symm)
  · exact (bit_rename f one ⟨j, hj⟩).trans ((bit_one _).trans (bit_one ⟨j, hj⟩).symm)
theorem live_rename {u T k S} (h : Live u T k S) (f : Row → Row) (onto : Function.Surjective f) :
    Live u (rename f T) k (S.image (rename f)) := by
  have inj := rename_inj f onto
  obtain ⟨fz, fo⟩ := rename_constants f
  have pp (v) (p : proper v) : proper (rename f v) :=
    ⟨fun e => p.1 (inj (e.trans fz.symm)), fun e => p.2 (inj (e.trans fo.symm))⟩
  induction h using Live.ind with
  | stop hp => simp only [Finset.image_singleton]; exact Live.stop (pp _ hp)
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have fresh : rename f (bin d a b) ∉ (insert a (insert b U)).image (rename f) := by
      intro hm; obtain ⟨v, hv, eq⟩ := Finset.mem_image.mp hm; exact hf (inj eq ▸ hv)
    simp only [Finset.image_insert, rename_bin] at fresh ih ⊢
    exact Live.binary hd (pp _ ha) (pp _ hb) (fun hh => hab (inj hh)) fresh ih
def hiM : Nat → Nat
  | 0 => 2459565876494606882 | 1 => 868082074056920076 | 2 => 67555025218437360
  | 3 => 280375465148160 | _ => 4294901760
def loM : Nat → Nat
  | 0 => 4919131752989213764 | 1 => 3472328296227680304 | 2 => 1080880403494997760
  | 3 => 71776119077928960 | _ => 281470681743360
def keM : Nat → Nat
  | 0 => 11068046444225730969 | 1 => 14106333703424951235 | 2 => 17298308644996116495
  | 3 => 18374687579166474495 | _ => 18446462598732906495
def shM : Nat → Nat | 0 => 1 | 1 => 2 | 2 => 4 | 3 => 8 | _ => 16
def swapN (i v : Nat) : Nat :=
  Nat.lor (Nat.lor (Nat.land v (keM i)) (Nat.land v (hiM i) <<< shM i)) (Nat.land v (loM i) >>> shM i)
def sig (i : Nat) (r : Row) : Row :=
  if (hiM i).testBit r.val then Fin.ofNat 64 (r.val + shM i) else
    if (loM i).testBit r.val then Fin.ofNat 64 (r.val - shM i) else r
def swapFacts (i : Nat) (r : Row) : Prop :=
  ((keM i).testBit r.val = true ∧ (sig i r).val = r.val ∧ (decide (shM i ≤ r.val) && (hiM i).testBit (r.val - shM i)) = false ∧ (loM i).testBit (shM i + r.val) = false) ∨
  ((keM i).testBit r.val = false ∧ shM i ≤ r.val ∧ (sig i r).val = r.val - shM i ∧ (hiM i).testBit (r.val - shM i) = true ∧ (loM i).testBit (shM i + r.val) = false) ∨
  ((keM i).testBit r.val = false ∧ (sig i r).val = shM i + r.val ∧ (decide (shM i ≤ r.val) && (hiM i).testBit (r.val - shM i)) = false ∧ (loM i).testBit (shM i + r.val) = true)
theorem swap_facts : ∀ (i : Fin 5) (r : Row), swapFacts i.val r ∧ sig i.val (sig i.val r) = r := by
  unfold swapFacts; decide +kernel
theorem swap_ok (i : Nat) (hi : i < 5) (v : Nat) : W (swapN i v) = rename (sig i) (W v) := by
  apply bit_ext; intro r; rw [bit_W, bit_rename, bit_W]
  have e : (swapN i v).testBit r.val = (((v.testBit r.val && (keM i).testBit r.val) ||
      (decide (shM i ≤ r.val) && (v.testBit (r.val - shM i) && (hiM i).testBit (r.val - shM i)))) ||
      (v.testBit (shM i + r.val) && (loM i).testBit (shM i + r.val))) := by
    have s1 : ((Nat.land v (hiM i) <<< shM i).testBit r.val) =
        (decide (shM i ≤ r.val) && (Nat.land v (hiM i)).testBit (r.val - shM i)) := by
      simpa only [ge_iff_le] using Nat.testBit_shiftLeft (Nat.land v (hiM i))
    have s2 : ((Nat.land v (loM i) >>> shM i).testBit r.val) =
        (Nat.land v (loM i)).testBit (shM i + r.val) :=
      Nat.testBit_shiftRight (Nat.land v (loM i))
    unfold swapN; rw [tb_lor, tb_lor, s1, s2, tb_land, tb_land, tb_land]
  rw [e]
  rcases (swap_facts ⟨i, hi⟩ r).1 with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4, h5⟩ | ⟨h1, h2, h3, h4⟩
  · change (sig i r).val = r.val at h2; rw [h2]; simp only [] at h1 h3 h4; rw [h1, h4]
    cases hd : decide (shM i ≤ r.val) <;> simp only [hd, Bool.false_and, Bool.true_and] at h3 ⊢
    · simp only [Bool.and_true, Bool.and_false, Bool.or_false]
    · rw [h3]; simp only [Bool.and_false, Bool.or_false, Bool.and_true]
  · change (sig i r).val = r.val - shM i at h3; rw [h3]; simp only [] at h1 h2 h4 h5; rw [h1, h4, h5, decide_eq_true h2]
    simp only [Bool.and_false, Bool.and_true, Bool.true_and, Bool.false_or, Bool.or_false]
  · change (sig i r).val = shM i + r.val at h2; rw [h2]; simp only [] at h1 h3 h4; rw [h1, h4]
    cases hd : decide (shM i ≤ r.val) <;> simp only [hd, Bool.false_and, Bool.true_and] at h3 ⊢
    · simp only [Bool.and_false, Bool.false_or, Bool.and_true]
    · rw [h3]; simp only [Bool.and_false, Bool.false_or, Bool.and_true]
def permN (l : List Nat) (v : Nat) : Nat := l.foldl (fun v i => swapN i v) v
theorem permN_inj : ∀ (l : List Nat) (_hl : ∀ i ∈ l, i < 5) {a b : Nat}, W (permN l a) = W (permN l b) → W a = W b
  | [], _, _, _, h => h
  | i :: l, hl, a, b, h => by
    have hi : i < 5 := hl i (List.mem_cons_self ..)
    have hl' : ∀ j ∈ l, j < 5 := fun j hj => hl j (List.mem_cons_of_mem _ hj)
    have e : W (swapN i a) = W (swapN i b) := permN_inj l hl' h
    rw [swap_ok i hi a, swap_ok i hi b] at e
    apply bit_ext; intro r
    have e' := congrArg (bit (sig i r)) e
    rw [bit_rename, bit_rename, (swap_facts ⟨i, hi⟩ r).2] at e'
    exact e'
def symOK (T : Nat) (l : List Nat) : Bool := l.all (fun i => Nat.blt i 5) && Nat.beq (permN l T) T
theorem perm_sound {u T k} (l : List Nat) (hT : symOK T l = true) (s : List Nat)
    (h : Impossible u (W T) k ((s.map (permN l)).map W).toFinset) : Impossible u (W T) k (s.map W).toFinset := by
  simp only [symOK, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq] at hT
  have hp : ∀ (l : List Nat) (hl : ∀ i ∈ l, i < 5) (T : Nat) (s : List Nat)
      (h : Impossible u (W (permN l T)) k ((s.map (permN l)).map W).toFinset),
      Impossible u (W T) k (s.map W).toFinset := by
    intro l
    induction l with
    | nil => intro _ _ s hs; rw [show (s.map (permN [])) = s from List.map_id s] at hs; exact hs
    | cons i l ih =>
      intro hl T s h
      have hi : i < 5 := hl i (List.mem_cons_self ..)
      have hl' : ∀ j ∈ l, j < 5 := fun j hj => hl j (List.mem_cons_of_mem _ hj)
      have hs' : Impossible u (W (swapN i T)) k ((s.map (swapN i)).map W).toFinset := by
        apply ih hl' (swapN i T) (s.map (swapN i))
        have e1 : (s.map (swapN i)).map (permN l) = s.map (permN (i :: l)) := by rw [List.map_map]; rfl
        have e2 : permN l (swapN i T) = permN (i :: l) T := rfl
        rw [e1, e2]; exact h
      intro k' hk run
      have onto : Function.Surjective (sig i) := fun r => ⟨sig i r, (swap_facts ⟨i, hi⟩ r).2⟩
      have r2 := live_rename run (sig i) onto
      rw [← swap_ok i hi T] at r2
      apply hs' k' hk
      have e : ((s.map (swapN i)).map W).toFinset = (s.map W).toFinset.image (rename (sig i)) := by
        ext v; simp only [List.mem_toFinset, List.mem_map, Finset.mem_image, exists_exists_and_eq_and, swap_ok i hi]
      rw [e]; exact r2
  apply hp l hT.1 T s
  rw [Nat.eq_of_beq_eq_true hT.2]; exact h
def KWOwn (S : Finset Sig) (T : Sig) (owns : Sig → Row → Row → Prop) : Prop :=
  (∀ p n, bit p T = true → bit n T = false → ∃ v, owns v p n) ∧
  (∀ v p n, owns v p n → v ∈ S ∧ bit p v = true ∧ bit n v = false) ∧
  (∀ v w p n, owns v p n → owns w p n → v = w) ∧
  (∀ v p n p' n', owns v p n → owns v p' n' → owns v p n')
abbrev KWRooms (S : Finset Sig) (T : Sig) := {o : Sig → Row → Row → Prop // KWOwn S T o}
def KWRooms.owns {S T} (H : KWRooms S T) : Sig → Row → Row → Prop := H.1
theorem KWRooms.total {S T} (H : KWRooms S T) : ∀ p n, bit p T = true → bit n T = false → ∃ v, H.owns v p n := H.2.1
theorem KWRooms.valid {S T} (H : KWRooms S T) {v p n} : H.owns v p n → v ∈ S ∧ bit p v = true ∧ bit n v = false := H.2.2.1 v p n
theorem KWRooms.unique {S T} (H : KWRooms S T) {v w p n} : H.owns v p n → H.owns w p n → v = w := H.2.2.2.1 v w p n
theorem KWRooms.rect {S T} (H : KWRooms S T) {v p n p' n'} : H.owns v p n → H.owns v p' n' → H.owns v p n' := H.2.2.2.2 v p n p' n'
theorem kwLeaf (T : Sig) : Nonempty (KWRooms {T} T) := by
  refine ⟨⟨fun v p n => v = T ∧ bit p T = true ∧ bit n T = false, ?_, ?_, ?_, ?_⟩⟩
  · intro p n hp hn; exact ⟨T, rfl, hp, hn⟩
  · rintro v p n ⟨rfl, hp, hn⟩; exact ⟨Finset.mem_singleton_self _, hp, hn⟩
  · rintro v w p n ⟨rfl, _⟩ ⟨rfl, _⟩; rfl
  · rintro v p n p' n' ⟨rfl, hp, _⟩ ⟨_, _, hn⟩; exact ⟨rfl, hp, hn⟩
theorem kwFork {T : Sig} {U : Finset Sig} {a b : Sig} {d : Nat} (d01 : d = 0 ∨ d = 1) (_hab : a ≠ b) (ha : a ∉ U) (hb : b ∉ U)
    (hz : bin d a b ∉ U) (H : KWRooms (insert (bin d a b) U) T) : Nonempty (KWRooms (insert a (insert b U)) T) := by
  classical
  let z := bin d a b
  let own : Sig → Row → Row → Prop := fun v p n => (v ∈ U ∧ H.owns v p n) ∨
    (H.owns z p n ∧ v = (if d = 0 then (if bit n a = false then a else b) else (if bit p a = true then a else b)))
  have pickU : ∀ (p n : Row), (if d = 0 then (if bit n a = false then a else b) else (if bit p a = true then a else b)) ∉ U := by
    intro p n; split <;> split <;> assumption
  refine ⟨⟨own, ?_, ?_, ?_, ?_⟩⟩
  · intro p n hp hn
    obtain ⟨v, hv⟩ := H.total p n hp hn
    rcases Finset.mem_insert.mp (H.valid hv).1 with e | hm
    · refine ⟨_, Or.inr ⟨?_, rfl⟩⟩; rw [show v = z from e] at hv; exact hv
    · exact ⟨v, Or.inl ⟨hm, hv⟩⟩
  · intro v p n h
    rcases h with ⟨hm, hv⟩ | ⟨hv, rfl⟩
    · exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm), (H.valid hv).2⟩
    · obtain ⟨_, hp, hn⟩ := H.valid hv
      change bit p (bin d a b) = true at hp
      change bit n (bin d a b) = false at hn
      rw [bit_bin] at hp hn
      rcases d01 with rfl | rfl
      · simp only [ite_true, Bool.and_eq_true] at hp hn ⊢
        cases hna : bit n a
        · simp only [ite_true]; exact ⟨Finset.mem_insert_self .., hp.1, hna⟩
        · rw [hna] at hn; simp only [Bool.true_and, Bool.true_eq_false, ite_false] at hn ⊢; exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self ..), hp.2, hn⟩
      · simp only [Nat.reduceEqDiff, ite_false, ite_true, Bool.or_eq_true, Bool.or_eq_false_iff] at hp hn ⊢
        cases hpa : bit p a
        · rw [hpa] at hp; simp only [Bool.false_eq_true, ite_false] at hp ⊢; exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self ..), hp.elim False.elim id, hn.2⟩
        · simp only [ite_true]; exact ⟨Finset.mem_insert_self .., hpa, hn.1⟩
  · intro v w p n h1 h2
    rcases h1 with ⟨vU, hv⟩ | ⟨hv, rfl⟩ <;> rcases h2 with ⟨wU, hw⟩ | ⟨hw, rfl⟩
    · exact H.unique hv hw
    · exact absurd (show z ∈ U by rw [← H.unique hv hw]; exact vU) hz
    · exact absurd (show z ∈ U by rw [← H.unique hw hv]; exact wU) hz
    · rfl
  · intro v p n p' n' h1 h2
    rcases h1 with ⟨vU, hv⟩ | ⟨hv, e1⟩ <;> rcases h2 with ⟨wU, hw⟩ | ⟨hw, e2⟩
    · exact Or.inl ⟨vU, H.rect hv hw⟩
    · exact absurd (e2 ▸ vU) (pickU p' n')
    · exact absurd (e1 ▸ wU) (pickU p n)
    · refine Or.inr ⟨H.rect hv hw, ?_⟩
      by_cases h : d = 0
      · simp only [h, ite_true] at e2 ⊢; exact e2
      · simp only [h, ite_false] at e1 ⊢; exact e1
theorem kwTight {T : Sig} {k : Nat} {S : Finset Sig} (run : Live false T k S) (tight : S.card = k + 1) :
    Nonempty (KWRooms S T) := by
  induction k generalizing S with
  | zero => obtain ⟨rfl, _⟩ := run; exact kwLeaf T
  | succ k ih =>
    obtain ⟨U, a, b, d, hd, rfl, _, _, hab, hfresh, tail⟩ := run
    have fresh : bin d a b ∉ U := fun h => hfresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    have li := live_size tail
    rw [Finset.card_insert_of_notMem fresh] at li
    have le1 := Finset.card_insert_le a (insert b U)
    have le2 := Finset.card_insert_le b U
    have ha : a ∉ U := by intro h; rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem h : a ∈ insert b U)] at tight; omega
    have hb : b ∉ U := by intro h; rw [Finset.insert_eq_of_mem h] at tight le1; omega
    have eq : (insert (bin d a b) U).card = k + 1 := by rw [Finset.card_insert_of_notMem fresh]; omega
    obtain ⟨H⟩ := ih tail eq
    have d01 : d = 0 ∨ d = 1 := by
      rcases hd with h | ⟨h, _⟩
      · omega
      · exact Bool.noConfusion h
    exact kwFork d01 hab ha hb fresh H
def only (l : List Nat) (p n a : Nat) : Bool :=
  Nat.blt p 64 && Nat.blt n 64 && l.all (fun x => !(Nat.testBit x p) || Nat.testBit x n || Nat.beq x a)
abbrev KwD := Nat × Nat × Nat × Nat × Nat × Nat
abbrev KwM := Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Bool
def mkKwM (q : KwD) : KwM :=
  let ep0 := Nat.pow 2 q.1
  let en0 := Nat.pow 2 q.2.1
  (Nat.lor ep0 (Nat.pow 2 q.2.2.1), ep0,
   Nat.lor (Nat.pow 2 q.2.2.2.1) en0, Nat.pow 2 q.2.2.2.1,
   Nat.lor ep0 (Nat.pow 2 q.2.2.2.2.1),
   Nat.lor (Nat.pow 2 q.2.2.2.2.2) en0, Nat.pow 2 q.2.2.2.2.2,
   Nat.lor ep0 en0,
   Nat.beq q.1 q.2.2.2.2.2 && Nat.beq q.2.1 q.2.2.2.2.1)
def kwScan (m1 e1 m2 e2 : Nat) : Nat → List Nat → Bool × Nat
  | a, [] => (true, a)
  | a, w :: ws =>
    if Nat.beq (Nat.land w m1) e1 || Nat.beq (Nat.land w m2) e2 then
      if Nat.beq a 0 then kwScan m1 e1 m2 e2 w ws
      else if Nat.beq a w then kwScan m1 e1 m2 e2 a ws
      else (false, 0)
    else kwScan m1 e1 m2 e2 a ws
def kwOK (T : Nat) (q : KwD) : Bool :=
  Nat.blt q.1 64 && Nat.blt q.2.1 64 && Nat.blt q.2.2.1 64 &&
  Nat.blt q.2.2.2.1 64 && Nat.blt q.2.2.2.2.1 64 && Nat.blt q.2.2.2.2.2 64 &&
  tbF T q.1 && tbF T q.2.2.2.1 && tbF T q.2.2.2.2.2 &&
  !(tbF T q.2.1) && !(tbF T q.2.2.1) && !(tbF T q.2.2.2.2.1)
def kwFast (l : List Nat) (q : KwM) : Bool :=
  let r1 := kwScan q.1 q.2.1 q.2.2.1 q.2.2.2.1 0 l
  r1.1 && (bif q.2.2.2.2.2.2.2.2 then !(Nat.beq (Nat.land r1.2 q.2.2.2.2.2.2.2.1) q.2.1)
    else let r2 := kwScan q.2.2.2.2.1 q.2.1 q.2.2.2.2.2.1 q.2.2.2.2.2.2.1 0 l
      r2.1 && !(Nat.beq r1.2 r2.2))
theorem only_own {l : List Nat} {T p n a : Nat} (H : KWRooms ((l.map W).toFinset) (W T))
    (h : only l p n a = true) (tp : T.testBit p = true) (tn : T.testBit n = false) :
    ∃ (hp : p < 64) (hn : n < 64), H.owns (W a) ⟨p, hp⟩ ⟨n, hn⟩ := by
  simp only [only, Bool.and_eq_true, Nat.blt_eq, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨hp, hn⟩, hl⟩ := h
  refine ⟨hp, hn, ?_⟩
  obtain ⟨v, hv⟩ := H.total ⟨p, hp⟩ ⟨n, hn⟩ (by rw [bit_W]; exact tp) (by rw [bit_W]; exact tn)
  obtain ⟨hm, h1, h2⟩ := H.valid hv
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
  rw [bit_W] at h1 h2
  rcases hl x hx with (h | h) | h
  · rw [h] at h1; exact Bool.noConfusion h1
  · rw [h] at h2; exact Bool.noConfusion h2
  · rw [Nat.eq_of_beq_eq_true h] at hv; exact hv
theorem shl1_tb_self (p : Nat) : (Nat.pow 2 p).testBit p = true := by
  change (2 ^ p).testBit p = true; rw [Nat.testBit_two_pow]; simp only [decide_true]
theorem shl1_tb_ne {p i : Nat} (h : i ≠ p) : (Nat.pow 2 p).testBit i = false := by
  change (2 ^ p).testBit i = false; rw [Nat.testBit_two_pow]; simp only [decide_eq_false_iff_not, Ne.symm h, not_false_eq_true]
theorem shl1_ne_zero (p : Nat) : Nat.pow 2 p ≠ 0 :=
  Nat.ne_of_gt (Nat.two_pow_pos p)
theorem bitPair_eq {p q : Nat} (hpq : p ≠ q) (w : Nat) :
    Nat.beq (Nat.land w (Nat.lor (Nat.pow 2 p) (Nat.pow 2 q))) (Nat.pow 2 p) = (w.testBit p && !(w.testBit q)) := by
  cases hwp : w.testBit p <;> cases hwq : w.testBit q
  · simp only [Bool.false_and]
    by_contra h; simp only [Bool.not_eq_false] at h
    have e := congrArg (fun x => x.testBit p) (Nat.eq_of_beq_eq_true h)
    rw [tb_land, hwp, Bool.false_and, shl1_tb_self] at e; exact Bool.noConfusion e
  · simp only [Bool.false_and]
    by_contra h; simp only [Bool.not_eq_false] at h
    have e := congrArg (fun x => x.testBit p) (Nat.eq_of_beq_eq_true h)
    rw [tb_land, hwp, Bool.false_and, shl1_tb_self] at e; exact Bool.noConfusion e
  · simp only [Bool.true_and, Bool.not_false]
    have heq : Nat.land w (Nat.lor (Nat.pow 2 p) (Nat.pow 2 q)) = Nat.pow 2 p := by
      apply Nat.eq_of_testBit_eq; intro i
      rw [tb_land, tb_lor]
      by_cases hip : i = p
      · subst hip; rw [hwp, shl1_tb_self]; rfl
      · by_cases hiq : i = q
        · subst hiq; rw [hwq, shl1_tb_ne hip]; rfl
        · rw [shl1_tb_ne hip, shl1_tb_ne hiq, Bool.or_false, Bool.and_false]
    rw [heq, Nat.beq_refl]
  · simp only [Bool.true_and, Bool.not_true]
    by_contra h; simp only [Bool.not_eq_false] at h
    have e := congrArg (fun x => x.testBit q) (Nat.eq_of_beq_eq_true h)
    rw [tb_land, tb_lor, hwq, shl1_tb_self, Bool.or_true, Bool.true_and, shl1_tb_ne hpq.symm] at e
    exact Bool.noConfusion e
theorem kwScan_ok {m1 e1 m2 e2 : Nat} (he1 : e1 ≠ 0) (he2 : e2 ≠ 0) :
    ∀ (ws : List Nat) (a : Nat),
    (kwScan m1 e1 m2 e2 a ws).1 = true →
    (a ≠ 0 → (kwScan m1 e1 m2 e2 a ws).2 = a) ∧
    (∀ w ∈ ws, (Nat.beq (Nat.land w m1) e1 = true ∨ Nat.beq (Nat.land w m2) e2 = true) → w = (kwScan m1 e1 m2 e2 a ws).2) ∧
    ((kwScan m1 e1 m2 e2 a ws).2 = 0 ∨ (kwScan m1 e1 m2 e2 a ws).2 = a ∨ (kwScan m1 e1 m2 e2 a ws).2 ∈ ws) := by
  intro ws
  induction ws with
  | nil =>
    intro a _
    exact ⟨fun _ => rfl, fun _ hw => False.elim (by cases hw), Or.inr (Or.inl rfl)⟩
  | cons w ws ih =>
    intro a h
    unfold kwScan at h ⊢
    cases hc : (Nat.beq (Nat.land w m1) e1 || Nat.beq (Nat.land w m2) e2)
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h ⊢
      have hc' : Nat.beq (Nat.land w m1) e1 = false ∧ Nat.beq (Nat.land w m2) e2 = false := Bool.or_eq_false_iff.mp hc
      obtain ⟨ih1, ih2, ih3⟩ := ih a h
      refine ⟨ih1, fun x hx hcx => ?_, ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · rcases hcx with hcx | hcx <;> [rw [hc'.1] at hcx; rw [hc'.2] at hcx] <;> exact Bool.noConfusion hcx
        · exact ih2 x hx hcx
      · rcases ih3 with h3 | h3 | h3
        · exact Or.inl h3
        · exact Or.inr (Or.inl h3)
        · exact Or.inr (Or.inr (List.mem_cons_of_mem _ h3))
    · simp only [hc, ↓reduceIte] at h ⊢
      have hw0 : w ≠ 0 := by
        intro hw
        rcases Bool.or_eq_true _ _ |>.mp hc with h1 | h2
        · have e := Nat.eq_of_beq_eq_true h1; rw [hw] at e; change (0 &&& m1) = e1 at e; rw [Nat.zero_and] at e; exact he1 e.symm
        · have e := Nat.eq_of_beq_eq_true h2; rw [hw] at e; change (0 &&& m2) = e2 at e; rw [Nat.zero_and] at e; exact he2 e.symm
      cases ha0 : Nat.beq a 0
      · simp only [ha0, Bool.false_eq_true, ↓reduceIte] at h ⊢
        cases haw : Nat.beq a w
        · simp only [haw, Bool.false_eq_true, ↓reduceIte] at h
        · simp only [haw, ↓reduceIte] at h ⊢
          have eaw : a = w := Nat.eq_of_beq_eq_true haw
          obtain ⟨ih1, ih2, ih3⟩ := ih a h
          refine ⟨ih1, fun x hx hcx => ?_, ?_⟩
          · rcases List.mem_cons.mp hx with rfl | hx
            · exact eaw.symm.trans (ih1 (fun h0 => by rw [h0, Nat.beq_refl] at ha0; exact Bool.noConfusion ha0)).symm
            · exact ih2 x hx hcx
          · rcases ih3 with h3 | h3 | h3
            · exact Or.inl h3
            · exact Or.inr (Or.inl h3)
            · exact Or.inr (Or.inr (List.mem_cons_of_mem _ h3))
      · simp only [ha0, ↓reduceIte] at h ⊢
        have ea0 : a = 0 := Nat.eq_of_beq_eq_true ha0
        obtain ⟨ih1, ih2, _⟩ := ih w h
        have hrw : (kwScan m1 e1 m2 e2 w ws).2 = w := ih1 hw0
        refine ⟨fun ha => absurd ea0 ha, fun x hx hcx => ?_, Or.inr (Or.inr (by rw [hrw]; exact List.mem_cons_self ..))⟩
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hrw.symm
        · exact ih2 x hx hcx
theorem only_of_cov {p n a : Nat} (hp : p < 64) (hn : n < 64) (hpn : p ≠ n) (l : List Nat)
    (h : ∀ w ∈ l, Nat.beq (Nat.land w (Nat.lor (Nat.pow 2 p) (Nat.pow 2 n))) (Nat.pow 2 p) = true → w = a) :
    only l p n a = true := by
  simp only [only, Bool.and_eq_true, Nat.blt_eq, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true']
  refine ⟨⟨hp, hn⟩, fun w hw => ?_⟩
  cases hwp : w.testBit p
  · left; left; rfl
  · cases hwn : w.testBit n
    · right; rw [h w hw (by rw [bitPair_eq hpn, hwp, hwn]; rfl), Nat.beq_refl]
    · left; right; rfl
theorem kw_sound {T k : Nat} {l : List Nat} (nd : (l.map W).Nodup) (size : l.length = k + 1) (lt : ∀ x ∈ l, x < 2 ^ 64) (q : KwD)
    (hT : kwOK T q = true) (h : kwFast l (mkKwM q) = true) : Impossible false (W T) k (l.map W).toFinset := by
  intro k' hk run
  have lb := live_size run
  rw [List.toFinset_card_of_nodup nd, List.length_map] at lb
  obtain ⟨H⟩ := kwTight run (by rw [List.toFinset_card_of_nodup nd, List.length_map]; omega)
  simp only [kwOK, tbF_eq, Bool.and_eq_true, Bool.not_eq_true', Nat.blt_eq] at hT
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp, hn⟩, hq1⟩, hp1⟩, hq2⟩, hp2⟩, t1⟩, t2⟩, t3⟩, t4⟩, t5⟩, t6⟩ := hT
  have ne_T : ∀ x y, T.testBit x = true → T.testBit y = false → x ≠ y := fun x y hx hy e => by
    subst e; rw [hx] at hy; exact Bool.noConfusion hy
  have pq1 : q.1 ≠ q.2.2.1 := ne_T _ _ t1 t5
  have p1n : q.2.2.2.1 ≠ q.2.1 := ne_T _ _ t2 t4
  have pq2 : q.1 ≠ q.2.2.2.2.1 := ne_T _ _ t1 t6
  have p2n : q.2.2.2.2.2 ≠ q.2.1 := ne_T _ _ t3 t4
  have pn : q.1 ≠ q.2.1 := ne_T _ _ t1 t4
  unfold kwFast mkKwM at h
  dsimp only at h
  rw [Bool.and_eq_true] at h
  obtain ⟨hr1, hrest⟩ := h
  obtain ⟨_, cov1, mem1_r⟩ := kwScan_ok (shl1_ne_zero q.1) (shl1_ne_zero q.2.2.2.1) l 0 hr1
  have ho1 := only_of_cov hp hq1 pq1 l (fun w hw hc => cov1 w hw (Or.inl hc))
  have ho2 := only_of_cov hp1 hn p1n l (fun w hw hc => cov1 w hw (Or.inr hc))
  obtain ⟨_, _, o1⟩ := only_own H ho1 t1 t5
  obtain ⟨_, _, o2⟩ := only_own H ho2 t2 t4
  have own := H.rect o1 o2
  have r1_lt : (kwScan (Nat.lor (Nat.pow 2 q.1) (Nat.pow 2 q.2.2.1)) (Nat.pow 2 q.1)
      (Nat.lor (Nat.pow 2 q.2.2.2.1) (Nat.pow 2 q.2.1)) (Nat.pow 2 q.2.2.2.1) 0 l).2 < 2 ^ 64 := by
    rcases mem1_r with h0 | h0 | hm
    · rw [h0]; exact Nat.two_pow_pos 64
    · rw [h0]; exact Nat.two_pow_pos 64
    · exact lt _ hm
  cases hc : (Nat.beq q.1 q.2.2.2.2.2 && Nat.beq q.2.1 q.2.2.2.2.1)
  · rw [hc, Bool.cond_false, Bool.and_eq_true, Bool.not_eq_true'] at hrest
    obtain ⟨hr2, hneq⟩ := hrest
    obtain ⟨_, cov2, mem2_r⟩ := kwScan_ok (shl1_ne_zero q.1) (shl1_ne_zero q.2.2.2.2.2) l 0 hr2
    have ho3 := only_of_cov hp hq2 pq2 l (fun w hw hc => cov2 w hw (Or.inl hc))
    have ho4 := only_of_cov hp2 hn p2n l (fun w hw hc => cov2 w hw (Or.inr hc))
    obtain ⟨_, _, o3⟩ := only_own H ho3 t1 t6
    obtain ⟨_, _, o4⟩ := only_own H ho4 t3 t4
    have ee := H.unique own (H.rect o3 o4)
    have r2_lt : (kwScan (Nat.lor (Nat.pow 2 q.1) (Nat.pow 2 q.2.2.2.2.1)) (Nat.pow 2 q.1)
        (Nat.lor (Nat.pow 2 q.2.2.2.2.2) (Nat.pow 2 q.2.1)) (Nat.pow 2 q.2.2.2.2.2) 0 l).2 < 2 ^ 64 := by
      rcases mem2_r with h0 | h0 | hm
      · rw [h0]; exact Nat.two_pow_pos 64
      · rw [h0]; exact Nat.two_pow_pos 64
      · exact lt _ hm
    have := W_inj r1_lt r2_lt ee
    rw [this, Nat.beq_refl] at hneq
    exact Bool.noConfusion hneq
  · rw [hc, Bool.cond_true, Bool.not_eq_true', bitPair_eq pn] at hrest
    have v := (H.valid own).2
    rw [bit_W, bit_W] at v
    rw [v.1, v.2] at hrest
    exact Bool.noConfusion hrest
def ofL : List Nat → Nat
  | [] => 0
  | x :: xs => Nat.add x (Nat.mul (ofL xs) 1152921504606846976)
theorem disjoint_add_eq_xor (x y : Nat) (h : x &&& y = 0) : x + y = x ^^^ y := by
  induction x using Nat.strong_induction_on generalizing y with
  | ind x ih =>
    by_cases hx : x = 0
    · subst hx; simp only [Nat.zero_add, Nat.zero_xor]
    · have h0 : x.testBit 0 = false ∨ y.testBit 0 = false := by
        have hb := congrArg (fun t => t.testBit 0) h
        simp only [Nat.testBit_and, Nat.zero_testBit, Bool.and_eq_false_iff] at hb
        exact hb
      have hxdiv : (x &&& y) / 2 = (x / 2) &&& (y / 2) := by
        apply Nat.eq_of_testBit_eq; intro i
        simp only [Nat.testBit_div_two, Nat.testBit_and]
      have ih' := ih (x / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hx) (by decide)) (y / 2)
        (by rw [← hxdiv, h])
      have hdiv : (x ^^^ y) / 2 = x / 2 ^^^ y / 2 := by
        apply Nat.eq_of_testBit_eq; intro i
        simp only [Nat.testBit_div_two, Nat.testBit_xor]
      have hmod_x : x % 2 = 0 ∨ x % 2 = 1 := Nat.mod_two_eq_zero_or_one x
      have hmod_y : y % 2 = 0 ∨ y % 2 = 1 := Nat.mod_two_eq_zero_or_one y
      have hxm : (x ^^^ y) % 2 = (x + y) % 2 := by
        have hb : (x ^^^ y).testBit 0 = (x + y).testBit 0 := by
          rw [Nat.testBit_xor, Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero, Nat.add_mod]
          rcases hmod_x with h1 | h1 <;> rcases hmod_y with h2 | h2 <;> rw [h1, h2]
          · rfl
          · rfl
          · rfl
          · exfalso; rw [Nat.testBit_zero, Nat.testBit_zero, h1, h2] at h0; exact absurd h0 (by decide)
        simp only [Nat.testBit_zero, decide_eq_decide] at hb
        have : (x ^^^ y) % 2 < 2 := Nat.mod_lt _ (by decide)
        have : (x + y) % 2 < 2 := Nat.mod_lt _ (by decide)
        omega
      have hc : (x + y) / 2 = x / 2 + y / 2 := by
        rcases hmod_x with h1 | h1 <;> rcases hmod_y with h2 | h2 <;> rw [Nat.testBit_zero, Nat.testBit_zero, h1, h2] at h0
        · omega
        · omega
        · omega
        · exact absurd h0 (by decide)
      have hd1 := Nat.div_add_mod (x ^^^ y) 2
      have hd2 := Nat.div_add_mod (x + y) 2
      omega
theorem and_sub_eq_xor (a b : Nat) : b - (a &&& b) = (a &&& b) ^^^ b := by
  have h0 : (a &&& b) &&& ((a &&& b) ^^^ b) = 0 := by
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit]
    cases a.testBit i <;> cases b.testBit i <;> rfl
  have h1 : (a &&& b) ^^^ ((a &&& b) ^^^ b) = b := by
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_xor, Nat.testBit_and]
    cases a.testBit i <;> cases b.testBit i <;> rfl
  have hadd := disjoint_add_eq_xor (a &&& b) ((a &&& b) ^^^ b) h0
  rw [h1] at hadd
  omega
theorem sub_land_lt {a b K : Nat} (ha : a < 2 ^ K) : Nat.sub a (Nat.land a b) < 2 ^ K :=
  Nat.lt_of_le_of_lt (Nat.sub_le _ _) ha
theorem sub_land_tb (a b i : Nat) : (Nat.sub a (Nat.land a b)).testBit i = (a.testBit i && !(b.testBit i)) := by
  change (a - (a &&& b)).testBit i = _
  rw [Nat.and_comm a b]
  have he := and_sub_eq_xor b a
  rw [he, Nat.testBit_xor, Nat.testBit_and]
  cases a.testBit i <;> cases b.testBit i <;> rfl
theorem sub_allM_lt {K v : Nat} : Nat.sub (2 ^ K - 1) v < 2 ^ K := by
  change (2 ^ K - 1) - v < 2 ^ K
  have hpos : 0 < 2 ^ K := Nat.two_pow_pos K
  omega
theorem allM_land_eq {K v : Nat} (hv : v < 2 ^ K) : Nat.land (2 ^ K - 1) v = v := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [tb_land, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < K
  · simp only [hi, decide_true, Bool.true_and]
  · have hv0 : v.testBit i = false := Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega) (by omega)))
    simp only [hi, hv0, decide_false, Bool.false_and]
theorem sub_allM_tb {K v : Nat} (hv : v < 2 ^ K) {i : Nat} (hi : i < K) :
    (Nat.sub (2 ^ K - 1) v).testBit i = !(v.testBit i) := by
  conv_lhs => rw [← allM_land_eq hv]
  rw [sub_land_tb, Nat.testBit_two_pow_sub_one]
  simp only [hi, decide_true, Bool.true_and]
theorem exists_false_tb_of_lt_ne_all {K m : Nat} (hm : m < 2 ^ K) (hne : Nat.beq m (2 ^ K - 1) = false) :
    ∃ idx < K, m.testBit idx = false := by
  by_contra h
  have hm_eq : m = 2 ^ K - 1 := by
    apply Nat.eq_of_testBit_eq; intro idx
    rw [Nat.testBit_two_pow_sub_one]
    by_cases hlt : idx < K
    · simp only [hlt, decide_true]
      cases hb : m.testBit idx
      · exact False.elim (h ⟨idx, hlt, hb⟩)
      · rfl
    · simp only [hlt, decide_false]
      exact Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hm (Nat.pow_le_pow_right (by omega) (by omega)))
  rw [hm_eq, Nat.beq_refl] at hne
  exact Bool.noConfusion hne
def mkRep (N : Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => Nat.add 1 (Nat.mul (mkRep N m) (Nat.pow 2 N))
theorem mul_mkRep_lt (N : Nat) : ∀ (m x : Nat), x < 2 ^ N → Nat.mul x (mkRep N m) < 2 ^ (m * N)
  | 0, x, _ => by simp only [mkRep, Nat.zero_mul, Nat.pow_zero]; exact Nat.zero_lt_one
  | m + 1, x, hx => by
    have ih := mul_mkRep_lt N m x hx
    change x * (1 + mkRep N m * 2 ^ N) < 2 ^ ((m + 1) * N)
    rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm x (mkRep N m), Nat.succ_mul, Nat.pow_add, Nat.mul_comm (2 ^ (m * N)) (2 ^ N)]
    have h1 : x * mkRep N m + 1 ≤ 2 ^ (m * N) := ih
    calc x + mkRep N m * x * 2 ^ N < 2 ^ N + mkRep N m * x * 2 ^ N := Nat.add_lt_add_right hx _
      _ = mkRep N m * x * 2 ^ N + 2 ^ N := Nat.add_comm _ _
      _ = (x * mkRep N m + 1) * 2 ^ N := by rw [Nat.mul_comm (mkRep N m) x, Nat.add_mul, Nat.one_mul]
      _ ≤ 2 ^ (m * N) * 2 ^ N := Nat.mul_le_mul_right _ h1
      _ = 2 ^ N * 2 ^ (m * N) := Nat.mul_comm _ _
theorem mul_mkRep_tb (N : Nat) : ∀ (m x : Nat), x < 2 ^ N → ∀ i j, i < m → j < N →
    (Nat.mul x (mkRep N m)).testBit (i * N + j) = x.testBit j
  | 0, _, _, i, _, hi, _ => by omega
  | m + 1, x, hx, i, j, hi, hj => by
    have e : Nat.mul x (mkRep N (m + 1)) = 2 ^ N * Nat.mul x (mkRep N m) + x := by
      change x * (1 + mkRep N m * 2 ^ N) = _
      rw [Nat.mul_add, Nat.mul_one, Nat.add_comm x, ← Nat.mul_assoc, Nat.mul_comm x (mkRep N m)]
      rw [Nat.mul_comm (mkRep N m) x, Nat.mul_comm (x * mkRep N m) (2 ^ N)]
      rfl
    rw [e, Nat.testBit_two_pow_mul_add _ hx]
    cases i with
    | zero => simp only [Nat.zero_mul, Nat.zero_add, hj, ite_true]
    | succ i' =>
      have hge : ¬ (Nat.succ i' * N + j < N) := by
        have h1 : N ≤ Nat.succ i' * N := Nat.le_mul_of_pos_left N (Nat.succ_pos i')
        omega
      simp only [hge, ↓reduceIte]
      rw [Nat.succ_mul, Nat.add_assoc, Nat.add_comm N j, ← Nat.add_assoc, Nat.add_sub_cancel]
      exact mul_mkRep_tb N m x hx i' j (by omega) hj
def packU (blkM pow2N : Nat) (w : Nat) : List Nat → Nat
  | [] => 0
  | m :: ms => Nat.lor (bif tbMask w m then blkM else 0) (Nat.mul (packU blkM pow2N w ms) pow2N)
theorem packU_lt (N w : Nat) : ∀ P : List Nat,
    packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2)) < 2 ^ (P.length * N)
  | [] => by simp only [List.map_nil, packU, List.length_nil, Nat.zero_mul, Nat.pow_zero, Nat.lt_one_iff]
  | p :: ps => by
    have ih := packU_lt N w ps
    simp only [List.map_cons, packU, List.length_cons, Nat.succ_mul, tbMask_pow2]
    apply Nat.or_lt_two_pow
    · have h1 : (bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0) < 2 ^ N := by
        cases w.testBit p
        · exact Nat.two_pow_pos N
        · change (2 ^ N - 1) < 2 ^ N; exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (Nat.le_add_left N _))
    · change packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N < 2 ^ (ps.length * N + N)
      rw [Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos N)
theorem packU_tb (N w : Nat) : ∀ (P : List Nat) i j (hi : i < P.length) (_hj : j < N),
    (packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))).testBit (i * N + j) = w.testBit P[i]
  | [], _, _, hi, _ => by simp only [List.length_nil, Nat.not_lt_zero] at hi
  | p :: ps, i, j, hi, hj => by
    simp only [List.map_cons, packU, tb_lor, tbMask_pow2]
    have hblk : (bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0) < 2 ^ N := by
      cases w.testBit p
      · exact Nat.two_pow_pos N
      · change (2 ^ N - 1) < 2 ^ N; exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos
    cases i with
    | zero =>
      simp only [Nat.zero_mul, Nat.zero_add, List.getElem_cons_zero]
      have h2 : (Nat.mul (packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2))) (Nat.pow 2 N)).testBit j = false := by
        change (packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N).testBit j = false
        rw [show packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N =
          packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) <<< N from (Nat.shiftLeft_eq _ N).symm]
        rw [Nat.testBit_shiftLeft]; simp only [show ¬(j ≥ N) by omega, decide_false, Bool.false_and]
      rw [h2, Bool.or_false]
      cases w.testBit p
      · simp only [Bool.cond_false, Nat.zero_testBit]
      · simp only [Bool.cond_true]
        change (2 ^ N - 1).testBit j = true
        rw [Nat.testBit_two_pow_sub_one]; simp only [hj, decide_true]
    | succ i' =>
      simp only [List.getElem_cons_succ]
      have h1 : (bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0).testBit (Nat.succ i' * N + j) = false := by
        apply Nat.testBit_eq_false_of_lt
        refine Nat.lt_of_lt_of_le hblk (Nat.pow_le_pow_right (by omega) ?_)
        have := Nat.le_mul_of_pos_left N (Nat.succ_pos i'); omega
      rw [h1, Bool.false_or]
      change (packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N).testBit (Nat.succ i' * N + j) = _
      rw [show packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N =
        packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) <<< N from (Nat.shiftLeft_eq _ N).symm]
      rw [Nat.testBit_shiftLeft, Nat.succ_mul]
      have hge : i' * N + N + j ≥ N := by omega
      rw [decide_eq_true hge, Bool.true_and]
      have hsub : i' * N + N + j - N = i' * N + j := by omega
      rw [hsub]
      exact packU_tb N w ps i' j (by simp only [List.length_cons, Nat.add_lt_add_iff_right] at hi; exact hi) hj
def packVraw (w : Nat) : List Nat → Nat
  | [] => 0
  | m :: ms => Nat.lor (bif tbMask w m then 1 else 0) (Nat.mul (packVraw w ms) 2)
theorem packVraw_lt (w : Nat) : ∀ Q : List Nat, packVraw w (Q.map (Nat.pow 2)) < 2 ^ Q.length
  | [] => by simp only [List.map_nil, packVraw, List.length_nil, Nat.pow_zero, Nat.lt_one_iff]
  | q :: qs => by
    have ih := packVraw_lt w qs
    simp only [List.map_cons, packVraw, List.length_cons, Nat.pow_succ, tbMask_pow2]
    change ((bif w.testBit q then 1 else 0) ||| (packVraw w (qs.map (Nat.pow 2)) * 2)) < 2 ^ qs.length * 2
    rw [show 2 ^ qs.length * 2 = 2 ^ (qs.length + 1) by rw [Nat.pow_succ]]
    apply Nat.or_lt_two_pow
    · have h1 : (bif w.testBit q then 1 else 0) < 2 ^ 1 := by cases w.testBit q <;> decide
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (by omega))
    · rw [Nat.pow_succ]; exact Nat.mul_lt_mul_of_pos_right ih (by decide)
theorem packVraw_tb (w : Nat) : ∀ (Q : List Nat) j (hj : j < Q.length),
    (packVraw w (Q.map (Nat.pow 2))).testBit j = w.testBit Q[j]
  | [], _, hj => by simp only [List.length_nil, Nat.not_lt_zero] at hj
  | q :: qs, j, hj => by
    simp only [List.map_cons, packVraw, tb_lor, tbMask_pow2]
    cases j with
    | zero =>
      simp only [List.getElem_cons_zero]
      have h2 : (Nat.mul (packVraw w (qs.map (Nat.pow 2))) 2).testBit 0 = false := by
        change (packVraw w (qs.map (Nat.pow 2)) * 2).testBit 0 = false
        rw [show packVraw w (qs.map (Nat.pow 2)) * 2 = packVraw w (qs.map (Nat.pow 2)) <<< 1 from (Nat.shiftLeft_eq _ 1).symm, Nat.testBit_shiftLeft]
        simp only [Nat.not_le_of_gt Nat.zero_lt_one, decide_false, Bool.false_and]
      rw [h2, Bool.or_false]
      cases w.testBit q <;> rfl
    | succ j' =>
      simp only [List.getElem_cons_succ]
      have h1 : (bif w.testBit q then 1 else 0).testBit (j' + 1) = false := by
        apply Nat.testBit_eq_false_of_lt
        have : (bif w.testBit q then 1 else 0) < 2 ^ 1 := by cases w.testBit q <;> decide
        exact Nat.lt_of_lt_of_le this (Nat.pow_le_pow_right (by omega) (by omega))
      rw [h1, Bool.false_or]
      change (packVraw w (qs.map (Nat.pow 2)) * 2).testBit (j' + 1) = _
      rw [show packVraw w (qs.map (Nat.pow 2)) * 2 = packVraw w (qs.map (Nat.pow 2)) <<< 1 from (Nat.shiftLeft_eq _ 1).symm, Nat.testBit_shiftLeft]
      simp only [show decide (j' + 1 ≥ 1) = true by simp, Bool.true_and, Nat.add_sub_cancel]
      exact packVraw_tb w qs j' (by simp only [List.length_cons, Nat.add_lt_add_iff_right] at hj; exact hj)
theorem killMask_sound {T k : Nat} {uB : Bool} {P Q l : List Nat} {mask : Nat}
    (hP : P.all (fun p => Nat.blt p 64 && T.testBit p) = true)
    (hQ : Q.all (fun q => Nat.blt q 64 && !(T.testBit q)) = true)
    (hlt : mask < 2 ^ (P.length * Q.length))
    (hne : Nat.beq mask (2 ^ (P.length * Q.length) - 1) = false)
    (hcov : ∀ i j (_hi : i < P.length) (_hj : j < Q.length), ∀ w ∈ l,
      mask.testBit (i * Q.length + j) = false →
      if uB = true then w.testBit P[i] = w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j]) = true) :
    Impossible uB (W T) k (l.map W).toFinset := by
  obtain ⟨idx, hidx, htb⟩ := exists_false_tb_of_lt_ne_all hlt hne
  have hQpos : 0 < Q.length := by
    by_contra hq0
    have he0 : Q.length = 0 := by omega
    rw [he0, Nat.mul_zero] at hidx; omega
  let i := idx / Q.length
  let j := idx % Q.length
  have hi : i < P.length := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hidx)
  have hj : j < Q.length := Nat.mod_lt idx hQpos
  have eidx : i * Q.length + j = idx := by rw [Nat.mul_comm]; exact Nat.div_add_mod idx Q.length
  have hpi := List.all_eq_true.mp hP P[i] (List.getElem_mem hi)
  have hqj := List.all_eq_true.mp hQ Q[j] (List.getElem_mem hj)
  simp only [Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at hpi hqj
  have hw0 : ∀ w ∈ l, if uB = true then w.testBit P[i] = w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j]) = true :=
    fun w hw => hcov i j hi hj w hw (eidx.symm ▸ htb)
  intro k' _ run
  cases uB
  · obtain ⟨v, hv, hvp, hvq⟩ := mono_row_difference run rfl (r := ⟨P[i], hpi.1⟩) (s := ⟨Q[j], hqj.1⟩)
      (by rw [bit_W]; exact hpi.2) (by rw [bit_W]; exact hqj.2)
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    rw [bit_W] at hvp hvq
    have hwx := hw0 x hx
    simp only [hvp, hvq, Bool.not_true, Bool.false_or] at hwx; exact Bool.noConfusion hwx
  · obtain ⟨v, hv, hne'⟩ := live_row_difference run (r := ⟨P[i], hpi.1⟩) (s := ⟨Q[j], hqj.1⟩)
      (by rw [bit_W, bit_W, hpi.2, hqj.2]; decide)
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    apply hne'; rw [bit_W, bit_W]; exact hw0 x hx
def grp16 : Nat → List α → List α → List (List α)
  | _, acc, [] => bif acc.isEmpty then [] else [acc.reverse]
  | 0, acc, x :: xs => acc.reverse :: grp16 15 [x] xs
  | n + 1, acc, x :: xs => grp16 n (x :: acc) xs
def toC16 (l : List α) : List (List α) := grp16 16 [] l
theorem grp16_mem {l : List α} : ∀ {k : Nat} {acc : List α} {b : List α} {x : α},
    b ∈ grp16 k acc l → x ∈ b → x ∈ acc ∨ x ∈ l := by
  induction l with
  | nil =>
    intro k acc b x hb hx; unfold grp16 at hb
    cases he : acc.isEmpty
    · rw [he, Bool.cond_false, List.mem_singleton] at hb; subst hb; exact Or.inl (List.mem_reverse.mp hx)
    · rw [he, Bool.cond_true] at hb; cases hb
  | cons y ys ih =>
    intro k acc b x hb hx
    cases k with
    | zero =>
      unfold grp16 at hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact Or.inl (List.mem_reverse.mp hx)
      · rcases ih hb hx with h | h
        · rw [List.mem_singleton] at h; subst h; exact Or.inr (List.mem_cons_self ..)
        · exact Or.inr (List.mem_cons_of_mem _ h)
    | succ n =>
      unfold grp16 at hb
      rcases ih hb hx with h | h
      · rcases List.mem_cons.mp h with rfl | h
        · exact Or.inr (List.mem_cons_self ..)
        · exact Or.inl h
      · exact Or.inr (List.mem_cons_of_mem _ h)
theorem toC16_mem {l b : List α} {x : α} (hb : b ∈ toC16 l) (hx : x ∈ b) : x ∈ l := by
  rcases grp16_mem hb hx with h | h
  · cases h
  · exact h
def get16 (cs : List (List α)) (i : Nat) : Option α :=
  match nth cs (Nat.div i 16) with
  | some blk => nth blk (Nat.mod i 16)
  | none => none
theorem get16_mem {l : List α} {i : Nat} {x : α} (h : get16 (toC16 l) i = some x) : x ∈ l := by
  unfold get16 at h
  cases hb : nth (toC16 l) (Nat.div i 16) with
  | none => rw [hb] at h; cases h
  | some blk => rw [hb] at h; exact toC16_mem (nth_mem hb) (nth_mem h)
abbrev Tabs := List CutV × List KwD × List (List Nat) × List Nat × List Nat
def Tabs.cuts (t : Tabs) : List CutV := t.1
def Tabs.kws (t : Tabs) : List KwD := t.2.1
def Tabs.perms (t : Tabs) : List (List Nat) := t.2.2.1
def Tabs.mts (t : Tabs) : List Nat := t.2.2.2.1
def Tabs.xts (t : Tabs) : List Nat := t.2.2.2.2
def hintOK (u : Bool) (k n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (rest : List Nat) (a b z : Nat) (ka kb : Bool) (i : Nat) : Bool :=
  bif Nat.blt i n0 then (match get16 cuts i with
    | some c => cutEval u k rest a b z ka kb c
    | none => false)
  else bif Nat.blt i n1 then
    if !u && Nat.beq (Nat.add rest.length (Nat.add (bl ka) (bl kb))) k then
      match get16 kwms (Nat.sub i n0) with
      | some q => kwFast (kidRaw rest a b z ka kb) q
      | none => false
    else false
  else
    let d := Nat.sub i n1
    match nth perms (Nat.div d nl), get16 nx (Nat.mod d nl) with
    | some l, some s =>
      let kd := kidRaw rest a b z ka kb
      Nat.beq kd.length s.length &&
      (bif l.isEmpty then kd.all (fun w => mem1 w s) else kd.all (fun w => mem1 (permN l w) s))
    | _, _ => false
def suffOr : List (Nat × Nat × Nat × Nat) → List Nat
  | [] => [0]
  | (_, _, _, kw) :: ws => match suffOr ws with | [] => [kw] | sf :: sfs => Nat.lor kw sf :: sf :: sfs
def chkBr (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (prefWs bsWs : List Nat) (a b z : Nat) (ka kb : Bool) (m : Nat) (hs : List Nat) : Option (List Nat) :=
  if Nat.blt k (Nat.add rlen (Nat.add (bl ka) (bl kb))) || !(Nat.beq m allM) then some hs
  else match hs with
    | h :: hs' => if hintOK u k n0 n1 nl cuts kwms perms nx (prefWs ++ bsWs) a b z ka kb h then some hs' else none
    | [] => none
def chkOpKill (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (a b z kaM kbM kRest kz : Nat) (prefWs bsWs hs : List Nat) : Option (List Nat) :=
  let m0 := Nat.lor kRest kz
  match chkBr u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z true true (Nat.lor m0 (Nat.lor kaM kbM)) hs with
  | none => none
  | some hs1 =>
  match chkBr u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z true false (Nat.lor m0 kaM) hs1 with
  | none => none
  | some hs2 =>
  match chkBr u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z false true (Nat.lor m0 kbM) hs2 with
  | none => none
  | some hs3 =>
  chkBr u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z false false m0 hs3
def pairKill (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (a ua va kaM b ub vb kbM kRest : Nat) (prefWs bsWs hs : List Nat) : Option (List Nat) :=
  bif u then
    let z0 := Nat.land a b
    match (if Nat.beq z0 0 || Nat.beq z0 full || mem1 z0 s then some hs
      else chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx a b z0 kaM kbM kRest (Nat.xor (Nat.land ua ub) (Nat.land va vb)) prefWs bsWs hs) with
    | none => none
    | some hs1 =>
    let z1 := Nat.lor a b
    match (if Nat.beq z1 0 || Nat.beq z1 full || mem1 z1 s then some hs1
      else chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx a b z1 kaM kbM kRest (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) prefWs bsWs hs1) with
    | none => none
    | some hs2 =>
    let z2 := Nat.xor a (Nat.land a b)
    match (if Nat.beq z2 0 || Nat.beq z2 full || mem1 z2 s then some hs2
      else chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx a b z2 kaM kbM kRest (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) prefWs bsWs hs2) with
    | none => none
    | some hs3 =>
    let z3 := Nat.xor b (Nat.land a b)
    if Nat.beq z3 0 || Nat.beq z3 full || mem1 z3 s then some hs3
    else chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx a b z3 kaM kbM kRest (Nat.xor (Nat.sub ub (Nat.land ub ua)) (Nat.sub vb (Nat.land vb va))) prefWs bsWs hs3
  else
    let z0 := Nat.land a b
    match (if Nat.beq z0 0 || Nat.beq z0 full || mem1 z0 s then some hs
      else chkOpKill false allM k rlen n0 n1 nl cuts kwms perms nx a b z0 kaM kbM kRest (Nat.land (Nat.land ua ub) (Nat.lor va vb)) prefWs bsWs hs) with
    | none => none
    | some hs1 =>
    let z1 := Nat.lor a b
    if Nat.beq z1 0 || Nat.beq z1 full || mem1 z1 s then some hs1
    else chkOpKill false allM k rlen n0 n1 nl cuts kwms perms nx a b z1 kaM kbM kRest (Nat.land (Nat.lor ua ub) (Nat.land va vb)) prefWs bsWs hs1
def goBK (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (a ua va kaM : Nat) (prefWs : List Nat) :
    List (Nat × Nat × Nat × Nat) → List Nat → List Nat → Nat → List Nat → Option (List Nat)
  | [], _, _, _, hs => some hs
  | (b, ub, vb, kbM) :: bs, _ :: bsWs, _ :: sfs, prefK, hs =>
    let sfAfter := match sfs with | x :: _ => x | [] => 0
    let kRest := Nat.lor prefK sfAfter
    match pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM b ub vb kbM kRest prefWs bsWs hs with
    | none => none
    | some hs' => goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM (b :: prefWs) bs bsWs sfs (Nat.lor prefK kbM) hs'
  | _, _, _, _, hs => some hs
def goAK (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (prefWs : List Nat) :
    List (Nat × Nat × Nat × Nat) → List Nat → List Nat → Nat → List Nat → Option (List Nat)
  | [], _, _, _, hs => some hs
  | (a, ua, va, kaM) :: as, _ :: asWs, _ :: sfs, prefK, hs =>
    match goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM prefWs as asWs sfs prefK hs with
    | none => none
    | some hs' => goAK u allM k rlen n0 n1 nl cuts kwms perms nx s (a :: prefWs) as asWs sfs (Nat.lor prefK kaM) hs'
  | _, _, _, _, hs => some hs
def mkWI (u : Bool) (blkM pow2N repM allM : Nat) (PM QM : List Nat) (w : Nat) : Nat × Nat × Nat × Nat :=
  let uw := packU blkM pow2N w PM
  let vw := Nat.mul (packVraw w QM) repM
  let vw' := bif u then vw else Nat.sub allM vw
  (w, uw, vw', bif u then Nat.xor uw vw' else Nat.land uw vw')
def stOK (u : Bool) (T : Nat) (k n0 n1 nl blkM pow2N repM allM : Nat) (PM QM : List Nat)
    (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s hs : List Nat) : Option (List Nat) :=
  if !(asc s && !(mem1 T s)) then none
  else
    let winfo := s.map (mkWI u blkM pow2N repM allM PM QM)
    goAK u allM k (s.length - 2) n0 n1 nl cuts kwms perms nx s [] winfo s (suffOr winfo) 0 hs
def levelLoop (u : Bool) (T k n0 n1 nl blkM pow2N repM allM : Nat) (PM QM : List Nat)
    (cuts : List (List CutV)) (kwms : List (List KwM)) (perms : List (List Nat)) (nx : List (List (List Nat))) :
    List (List Nat) → List Nat → Bool
  | [], _ => true
  | s :: ss, hs =>
    match stOK u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms perms nx s hs with
    | none => false
    | some hs' => levelLoop u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms perms nx ss hs'
abbrev TabsP (u : Bool) (R : List Nat) (T : Nat) (t : Tabs) : Prop :=
  (∀ c ∈ t.cuts, CutP u R T c) ∧ t.kws.all (kwOK T) = true ∧ t.perms.all (symOK T) = true ∧
  t.mts.all (fun p => Nat.blt p 64 && T.testBit p) = true ∧
  t.xts.all (fun n => Nat.blt n 64 && !(T.testBit n)) = true
def tabsRestOK (T : Nat) (t : Tabs) : Bool :=
  t.kws.all (kwOK T) && t.perms.all (symOK T) &&
  t.mts.all (fun p => Nat.blt p 64 && tbF T p) &&
  t.xts.all (fun n => Nat.blt n 64 && !(tbF T n))
theorem mkTabsP {u R T t} (hc : ∀ c ∈ t.cuts, CutP u R T c) (h : tabsRestOK T t = true) : TabsP u R T t := by
  simp only [tabsRestOK, tbF_eq, Bool.and_eq_true] at h
  exact ⟨hc, h.1.1.1, h.1.1.2, h.1.2, h.2⟩
theorem hint_sound {u R T t k next o rest a b ja jb i} (ht : TabsP u R T t)
    (hn : ∀ s ∈ next, Impossible u (W T) k (s.map W).toFinset)
    (ho4 : opOK u o = true) (nk : (kidW rest a b (nb o a b) ja jb).Nodup)
    (sub : ∀ x ∈ kidRaw rest a b (nb o a b) ja jb, x < 2 ^ 64)
    (hi : hintOK u k t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) rest a b (nb o a b) ja jb i = true) :
    Impossible u (W T) k (kidW rest a b (nb o a b) ja jb).toFinset := by
  unfold hintOK at hi
  dsimp only at hi
  cases h1 : Nat.blt i t.cuts.length
  · rw [h1, Bool.cond_false] at hi
    cases h2 : Nat.blt i (t.cuts.length + t.kws.length)
    · rw [h2, Bool.cond_false] at hi
      cases hp1 : nth t.perms (Nat.div (Nat.sub i (t.cuts.length + t.kws.length)) next.length) with
      | none => rw [hp1] at hi; exact Bool.noConfusion hi
      | some l =>
        cases hn1 : get16 (toC16 next) (Nat.mod (Nat.sub i (t.cuts.length + t.kws.length)) next.length) with
        | none => rw [hp1, hn1] at hi; exact Bool.noConfusion hi
        | some s =>
          rw [hp1, hn1] at hi
          dsimp only at hi
          simp only [Bool.and_eq_true] at hi
          obtain ⟨hlen, hall0⟩ := hi
          have hall : ∀ x ∈ kidRaw rest a b (nb o a b) ja jb, mem1 (permN l x) s = true := by
            cases hel : l.isEmpty
            · rw [hel, Bool.cond_false, List.all_eq_true] at hall0; exact hall0
            · rw [hel, Bool.cond_true, List.all_eq_true] at hall0
              have hl0 : l = [] := by cases l with | nil => rfl | cons _ _ => exact False.elim (Bool.false_ne_true hel)
              subst hl0; exact hall0
          have hsym := List.all_eq_true.mp ht.2.2.1 l (nth_mem hp1)
          have hlt5 : ∀ j ∈ l, j < 5 := by
            simp only [symOK, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq] at hsym; exact hsym.1
          rw [← kidRaw_fin]
          apply perm_sound l hsym
          have hsub : (((kidRaw rest a b (nb o a b) ja jb).map (permN l)).map W).toFinset ⊆ (s.map W).toFinset := by
            intro v hv
            rw [List.mem_toFinset, List.mem_map] at hv
            obtain ⟨y, hy, rfl⟩ := hv
            rw [List.mem_map] at hy
            obtain ⟨x, hx, rfl⟩ := hy
            have hm := hall x hx
            obtain ⟨y, hy, he⟩ := List.any_eq_true.mp hm
            rw [List.mem_toFinset]
            exact List.mem_map.mpr ⟨y, hy, by rw [Nat.eq_of_beq_eq_true he]⟩
          have ndp : (((kidRaw rest a b (nb o a b) ja jb).map (permN l)).map W).Nodup := by
            have hgen : ∀ kr : List Nat, (kr.map W).Nodup → ((kr.map (permN l)).map W).Nodup := by
              intro kr
              induction kr with
              | nil => intro _; exact List.nodup_nil
              | cons x xs ih =>
                intro hd
                simp only [List.map_cons, List.nodup_cons, List.mem_map] at hd ⊢
                refine ⟨?_, ih hd.2⟩
                rintro ⟨_, ⟨y, hy, rfl⟩, he⟩
                exact hd.1 ⟨y, hy, permN_inj l hlt5 he⟩
            exact hgen _ (kidRaw_nd nk)
          have hcard : (s.map W).toFinset.card ≤ (((kidRaw rest a b (nb o a b) ja jb).map (permN l)).map W).toFinset.card := by
            rw [List.toFinset_card_of_nodup ndp, List.length_map, List.length_map, Nat.eq_of_beq_eq_true hlen]
            have hle := List.toFinset_card_le (s.map W)
            rw [List.length_map] at hle
            exact hle
          rw [Finset.eq_of_subset_of_card_le hsub hcard]
          exact hn s (get16_mem hn1)
    · rw [h2, Bool.cond_true] at hi
      by_cases hkwu : (!u && Nat.beq (Nat.add rest.length (Nat.add (bl ja) (bl jb))) k) = true
      · simp only [hkwu, ite_true] at hi
        cases hg : get16 (toC16 (t.kws.map mkKwM)) (Nat.sub i t.cuts.length) with
        | none => rw [hg] at hi; exact Bool.noConfusion hi
        | some qm =>
          rw [hg] at hi
          dsimp only at hi
          rw [← kidRaw_fin]
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp (get16_mem hg)
          have hqok : kwOK T q = true := List.all_eq_true.mp ht.2.1 q hq
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hkwu
          obtain ⟨hu, hlen⟩ := hkwu
          have hlen' : (kidRaw rest a b (nb o a b) ja jb).length = k + 1 := by
            rw [kidRaw_len]
            have e := Nat.eq_of_beq_eq_true hlen
            cases ja <;> cases jb <;> simp only [kidW, kept, Bool.false_eq_true, ite_true, ite_false, List.length_cons, List.length_map, bl, Bool.cond_true, Bool.cond_false, Nat.add_eq] at e ⊢ <;> omega
          subst hu
          exact kw_sound (kidRaw_nd nk) hlen' sub q hqok hi
      · simp only [hkwu] at hi; exact False.elim (Bool.noConfusion hi)
  · rw [h1, Bool.cond_true] at hi
    cases hg : get16 (toC16 t.cuts) i with
    | none => rw [hg] at hi; exact Bool.noConfusion hi
    | some q => rw [hg] at hi; exact cut_sound (ht.1 q (get16_mem hg)) ho4 nk hi
def WInv (u : Bool) (P Q : List Nat) (x : Nat × Nat × Nat × Nat) : Prop :=
  x.2.1 < 2 ^ (P.length * Q.length) ∧
  x.2.2.1 < 2 ^ (P.length * Q.length) ∧
  x.2.2.2 < 2 ^ (P.length * Q.length) ∧
  x.1 < 2 ^ 64 ∧
  ∀ i j (_hi : i < P.length) (_hj : j < Q.length),
    x.2.1.testBit (i * Q.length + j) = x.1.testBit P[i] ∧
    x.2.2.1.testBit (i * Q.length + j) = (if u = true then x.1.testBit Q[j] else !(x.1.testBit Q[j])) ∧
    x.2.2.2.testBit (i * Q.length + j) = (if u = true then (x.1.testBit P[i] != x.1.testBit Q[j]) else (x.1.testBit P[i] && !(x.1.testBit Q[j])))
def KMaskCov (u : Bool) (P Q : List Nat) (mask : Nat) (l : List Nat) : Prop :=
  mask < 2 ^ (P.length * Q.length) ∧
  ∀ i j (_hi : i < P.length) (_hj : j < Q.length), ∀ w ∈ l,
    mask.testBit (i * Q.length + j) = false →
    if u = true then w.testBit P[i] = w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j]) = true
theorem kmCov_zero (u : Bool) (P Q : List Nat) : KMaskCov u P Q 0 [] :=
  ⟨Nat.two_pow_pos _, fun _ _ _ _ _ hw => by cases hw⟩
theorem kmCov_lor {u P Q m1 m2 l1 l2} (h1 : KMaskCov u P Q m1 l1) (h2 : KMaskCov u P Q m2 l2) :
    KMaskCov u P Q (Nat.lor m1 m2) (l1 ++ l2) := by
  refine ⟨Nat.or_lt_two_pow h1.1 h2.1, fun i j hi hj w hw hm => ?_⟩
  rw [tb_lor, Bool.or_eq_false_iff] at hm
  rcases List.mem_append.mp hw with hw | hw
  · exact h1.2 i j hi hj w hw hm.1
  · exact h2.2 i j hi hj w hw hm.2
theorem kmCov_single {u P Q x} (hx : WInv u P Q x) : KMaskCov u P Q x.2.2.2 [x.1] := by
  refine ⟨hx.2.2.1, fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw; subst hw
  have htb := (hx.2.2.2.2 i j hi hj).2.2
  rw [hm] at htb
  cases hu : u <;> simp only [hu, Bool.false_eq_true, ite_false, ite_true] at htb ⊢
  · cases hx1 : x.1.testBit P[i] <;> cases hx2 : x.1.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [hx1, hx2] at htb; exact htb))
  · cases hx1 : x.1.testBit P[i] <;> cases hx2 : x.1.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [hx1, hx2] at htb; exact htb))
theorem wInv_mk (u : Bool) (P Q : List Nat) {w : Nat} (hw : w < 2 ^ 64) :
    let vw := Nat.mul (packVraw w (Q.map (Nat.pow 2))) (mkRep Q.length P.length)
    let vw' := bif u then vw else Nat.sub (Nat.sub (Nat.pow 2 (Nat.mul P.length Q.length)) 1) vw
    WInv u P Q (w, packU (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2)),
      vw',
      bif u then Nat.xor (packU (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2))) vw'
      else Nat.land (packU (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2))) vw') := by
  set M := P.length; set N := Q.length
  set uw := packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))
  set vw := Nat.mul (packVraw w (Q.map (Nat.pow 2))) (mkRep N M)
  set vw' := bif u then vw else Nat.sub (Nat.sub (Nat.pow 2 (Nat.mul M N)) 1) vw
  have huw : uw < 2 ^ (M * N) := packU_lt N w P
  have hvw : vw < 2 ^ (M * N) := mul_mkRep_lt N M (packVraw w (Q.map (Nat.pow 2))) (packVraw_lt w Q)
  have hall : Nat.sub (Nat.pow 2 (Nat.mul M N)) 1 = 2 ^ (M * N) - 1 := rfl
  have hvw' : vw' < 2 ^ (M * N) := by
    cases hu : u
    · simp only [vw', hu, Bool.cond_false, hall]; exact sub_allM_lt
    · simp only [vw', hu, Bool.cond_true]; exact hvw
  have hkw : (bif u then Nat.xor uw vw' else Nat.land uw vw') < 2 ^ (M * N) := by
    cases u
    · exact Nat.and_lt_two_pow _ hvw'
    · exact Nat.xor_lt_two_pow huw hvw'
  refine ⟨huw, hvw', hkw, hw, fun i j hi hj => ?_⟩
  have etu := packU_tb N w P i j hi hj
  have etv : vw.testBit (i * N + j) = w.testBit Q[j] := by
    rw [mul_mkRep_tb N M (packVraw w (Q.map (Nat.pow 2))) (packVraw_lt w Q) i j hi hj, packVraw_tb w Q j hj]
  have hlt_idx : i * N + j < M * N := by
    calc i * N + j < i * N + N := Nat.add_lt_add_left hj _
      _ = (i + 1) * N := by rw [Nat.succ_mul]
      _ ≤ M * N := Nat.mul_le_mul_right N hi
  have etv' : vw'.testBit (i * N + j) = (if u = true then w.testBit Q[j] else !(w.testBit Q[j])) := by
    cases hu : u
    · simp only [vw', hu, Bool.cond_false, Bool.false_eq_true, ↓reduceIte]
      rw [hall, sub_allM_tb hvw hlt_idx, etv]
    · simp only [vw', hu, Bool.cond_true, ↓reduceIte]; exact etv
  refine ⟨etu, etv', ?_⟩
  cases u
  · dsimp only [M, N, vw'] at etu etv' ⊢
    rw [Bool.cond_false, tb_land, etu, etv']
    simp only [Bool.false_eq_true, ↓reduceIte]
  · dsimp only [M, N, vw'] at etu etv' ⊢
    rw [Bool.cond_true, tb_xor, etu, etv']
    simp only [↓reduceIte]
theorem suffOr_ok (u : Bool) (P Q : List Nat) : ∀ (ws : List (Nat × Nat × Nat × Nat)),
    (∀ x ∈ ws, WInv u P Q x) →
    KMaskCov u P Q ((suffOr ws).headD 0) (ws.map Prod.fst)
  | [], _ => kmCov_zero u P Q
  | x :: xs, hxs => by
    have ih := suffOr_ok u P Q xs (fun y hy => hxs y (List.mem_cons_of_mem _ hy))
    have hx := kmCov_single (hxs x (List.mem_cons_self ..))
    unfold suffOr
    cases hs : suffOr xs with
    | nil =>
      rw [hs] at ih
      simp only [List.headD_nil] at ih ⊢
      have hlz : Nat.lor x.2.2.2 0 = x.2.2.2 := Nat.eq_of_testBit_eq fun i => by rw [tb_lor, Nat.zero_testBit, Bool.or_false]
      rw [List.headD_cons, List.map_cons, ← hlz, ← List.singleton_append]
      exact kmCov_lor hx ih
    | cons sf tl =>
      rw [hs] at ih
      simp only [List.headD_cons] at ih ⊢
      simpa only [List.map_cons, List.singleton_append] using kmCov_lor hx ih
theorem kz_cov_raw {u : Bool} {P Q : List Nat} {z kz : Nat}
    (hk_lt : kz < 2 ^ (P.length * Q.length))
    (hz_bit : ∀ i j (_hi : i < P.length) (_hj : j < Q.length),
      kz.testBit (i * Q.length + j) =
        (if u = true then (z.testBit P[i] != z.testBit Q[j]) else (z.testBit P[i] && !(z.testBit Q[j])))) :
    KMaskCov u P Q kz [z] := by
  refine ⟨hk_lt, fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw; subst hw
  have eb := hz_bit i j hi hj
  rw [hm] at eb
  cases hu : u <;> simp only [hu, ite_true, ite_false, Bool.false_eq_true] at eb ⊢
  · cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at eb; exact eb))
  · cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at eb; exact eb))
theorem kz_cov {u : Bool} {P Q : List Nat} {z uz vz : Nat}
    (hu_lt : uz < 2 ^ (P.length * Q.length)) (hv_lt : vz < 2 ^ (P.length * Q.length))
    (hz_bit : ∀ i j (_hi : i < P.length) (_hj : j < Q.length),
      uz.testBit (i * Q.length + j) = z.testBit P[i] ∧ vz.testBit (i * Q.length + j) = z.testBit Q[j]) :
    KMaskCov u P Q (bif u then Nat.xor uz vz else Nat.land uz (Nat.sub (2 ^ (P.length * Q.length) - 1) vz)) [z] := by
  set K := P.length * Q.length
  have hk_lt : (bif u then Nat.xor uz vz else Nat.land uz (Nat.sub (2 ^ K - 1) vz)) < 2 ^ K := by
    cases u
    · exact Nat.and_lt_two_pow _ sub_allM_lt
    · exact Nat.xor_lt_two_pow hu_lt hv_lt
  refine ⟨hk_lt, fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw; subst hw
  obtain ⟨eu, ev⟩ := hz_bit i j hi hj
  have hlt_idx : i * Q.length + j < K := by
    calc i * Q.length + j < i * Q.length + Q.length := Nat.add_lt_add_left hj _
      _ = (i + 1) * Q.length := by rw [Nat.succ_mul]
      _ ≤ P.length * Q.length := Nat.mul_le_mul_right Q.length hi
  cases hu : u <;> simp only [hu, Bool.cond_false, Bool.cond_true, Bool.false_eq_true, ite_false, ite_true] at hm ⊢
  · rw [tb_land, sub_allM_tb hv_lt hlt_idx, eu, ev] at hm
    cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at hm; exact hm))
  · rw [tb_xor, eu, ev] at hm
    cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at hm; exact hm))
theorem kidW_append_fin (rest : List Nat) (a b z : Nat) (ja jb : Bool) :
    ((rest ++ z :: kept ja a (kept jb b [])).map W).toFinset = (kidW rest a b z ja jb).toFinset := by
  ext v; cases ja <;> cases jb <;> simp only [kidW, kept, Bool.false_eq_true, ite_true, ite_false, List.map_append, List.map_cons, List.map_nil, List.toFinset_append, List.toFinset_cons, List.toFinset_nil, Finset.mem_union, Finset.mem_insert, Finset.notMem_empty, or_false] <;> simp only [or_comm, or_left_comm, or_assoc]
theorem chkBr_ok {u : Bool} {R : List Nat} {T0 : Nat} {t : Tabs} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a b o : Nat} {ja jb : Bool}
    {m : Nat} {prefWs bsWs hs hs' : List Nat} {extra : List Nat}
    (ht : TabsP u R T0 t) (hn : ∀ sx ∈ next, Impossible u (W T0) k (sx.map W).toFinset)
    (ho4 : opOK u o = true) (nk : (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).Nodup)
    (sub : ∀ x ∈ kidRaw (prefWs ++ bsWs) a b (nb o a b) ja jb, x < 2 ^ 64)
    (rlen_eq : s.length - 2 = (prefWs ++ bsWs).length) (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (hmc : KMaskCov u t.mts t.xts m ((prefWs ++ bsWs) ++ extra))
    (hefin : (((prefWs ++ bsWs) ++ extra).map W).toFinset = (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset)
    (hbr : chkBr u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
      prefWs bsWs a b (nb o a b) ja jb m hs = some hs') :
    Impossible u (W T0) k (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset := by
  unfold chkBr at hbr
  cases hc : Nat.blt k (Nat.add (s.length - 2) (Nat.add (bl ja) (bl jb))) || !(Nat.beq m (2 ^ (t.mts.length * t.xts.length) - 1))
  · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hbr
    cases hs with
    | nil => cases hbr
    | cons h hs'' =>
      dsimp only at hbr
      cases hi : hintOK u k t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) (prefWs ++ bsWs) a b (nb o a b) ja jb h
      · rw [hi] at hbr; cases hbr
      · exact hint_sound ht hn ho4 nk sub hi
  · simp only [Bool.or_eq_true, Bool.not_eq_true'] at hc
    rcases hc with hsz | hkm
    · exfalso; rw [Nat.blt_eq] at hsz; change k < s.length - 2 + (bl ja + bl jb) at hsz; rw [rlen_eq] at hsz; omega
    · rw [← hefin]; exact killMask_sound ht.2.2.2.1 ht.2.2.2.2 hmc.1 hkm hmc.2
theorem chkOpKill_ok {u : Bool} {R : List Nat} {T0 : Nat} {t : Tabs} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a b o : Nat} {ja jb : Bool}
    {kaM kbM kRest kz : Nat} {prefWs bsWs hs hs' : List Nat}
    (ht : TabsP u R T0 t) (hn : ∀ sx ∈ next, Impossible u (W T0) k (sx.map W).toFinset)
    (ndW : (s.map W).Nodup) (hlt_s : ∀ x ∈ s, x < 2 ^ 64) (ho4 : allowed u o)
    (hperm : (a :: b :: (prefWs ++ bsWs)).Perm s)
    (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (ha_lt : a < 2 ^ 64) (hb_lt : b < 2 ^ 64)
    (hfresh : W (nb o a b) ∉ s.map W)
    (hkR : KMaskCov u t.mts t.xts kRest (prefWs ++ bsWs))
    (hka : KMaskCov u t.mts t.xts kaM [a]) (hkb : KMaskCov u t.mts t.xts kbM [b])
    (hkz : KMaskCov u t.mts t.xts kz [nb o a b])
    (hchk : chkOpKill u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
      a b (nb o a b) kaM kbM kRest kz prefWs bsWs hs = some hs') :
    Impossible u (W T0) k (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset := by
  have _ := R
  set z := nb o a b
  have opk : opOK u o = true := by
    cases u
    · rcases ho4 with h | ⟨h, _⟩
      · simpa only [opOK, Bool.false_or, Nat.blt_eq] using h
      · exact Bool.noConfusion h
    · rfl
  have ndp : ((a :: b :: (prefWs ++ bsWs)).map W).Nodup := (hperm.map W).nodup_iff.mpr ndW
  simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or] at ndp
  have nk : (kidW (prefWs ++ bsWs) a b z ja jb).Nodup := by
    have n1 := kept_nd jb (W b) _ ndp.2.2 ndp.2.1
    have n2 : W a ∉ kept jb (W b) ((prefWs ++ bsWs).map W) := by
      cases jb
      · exact ndp.1.2
      · simp only [kept, ite_true, List.mem_cons, not_or]; exact ndp.1
    refine List.nodup_cons.mpr ⟨?_, kept_nd ja _ _ n1 n2⟩
    intro hm; apply hfresh
    have sub : W z ∈ (a :: b :: (prefWs ++ bsWs)).map W := by
      rcases mem_kept hm with h | h
      · rw [h]; exact List.mem_cons_self ..
      · rcases mem_kept h with h | h
        · rw [h]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
    exact (hperm.map W).mem_iff.mp sub
  have sub : ∀ x ∈ kidRaw (prefWs ++ bsWs) a b z ja jb, x < 2 ^ 64 := by
    intro x hx'
    rcases mem_kidRaw hx' with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | hx'
    · have la : Nat.land a b < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.and_le_left) ha_lt
      dsimp only [z, nb]
      cases Nat.beq o 0 <;> cases Nat.beq o 1 <;> cases Nat.beq o 2 <;>
        first | exact la | exact Nat.or_lt_two_pow ha_lt hb_lt | exact Nat.xor_lt_two_pow ha_lt la | exact Nat.xor_lt_two_pow hb_lt la
    · exact ha_lt
    · exact hb_lt
    · exact hlt_s x (hperm.mem_iff.mp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx')))
  unfold chkOpKill at hchk
  dsimp only at hchk
  have rlen_eq : s.length - 2 = (prefWs ++ bsWs).length := by
    have hp := hperm.length_eq; simp only [List.length_cons] at hp; omega
  set allM := 2 ^ (t.mts.length * t.xts.length) - 1
  set n0 := t.cuts.length
  set n1 := t.cuts.length + t.kws.length
  set nl := next.length
  set cuts := toC16 t.cuts
  set kwms := toC16 (t.kws.map mkKwM)
  set nx := toC16 next
  set m0 := Nat.lor kRest kz
  cases h1 : chkBr u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs a b z true true (Nat.lor m0 (Nat.lor kaM kbM)) hs with
  | none => rw [h1] at hchk; cases hchk
  | some hs1 =>
    rw [h1] at hchk; dsimp only at hchk
    cases h2 : chkBr u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs a b z true false (Nat.lor m0 kaM) hs1 with
    | none => rw [h2] at hchk; cases hchk
    | some hs2 =>
      rw [h2] at hchk; dsimp only at hchk
      cases h3 : chkBr u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs a b z false true (Nat.lor m0 kbM) hs2 with
      | none => rw [h3] at hchk; cases hchk
      | some hs3 =>
        rw [h3] at hchk; dsimp only at hchk
        cases ja <;> cases jb
        · exact chkBr_ok ht hn opk nk sub rlen_eq hfit (kmCov_lor hkR hkz) (kidW_append_fin (prefWs ++ bsWs) a b z false false) hchk
        · exact chkBr_ok ht hn opk nk sub rlen_eq hfit (by have h := kmCov_lor (kmCov_lor hkR hkz) hkb; rwa [List.append_assoc] at h) (kidW_append_fin (prefWs ++ bsWs) a b z false true) h3
        · exact chkBr_ok ht hn opk nk sub rlen_eq hfit (by have h := kmCov_lor (kmCov_lor hkR hkz) hka; rwa [List.append_assoc] at h) (kidW_append_fin (prefWs ++ bsWs) a b z true false) h2
        · exact chkBr_ok ht hn opk nk sub rlen_eq hfit (by have h := kmCov_lor (kmCov_lor hkR hkz) (kmCov_lor hka hkb); rwa [List.append_assoc] at h) (kidW_append_fin (prefWs ++ bsWs) a b z true true) h1
theorem pairKill_ok {u : Bool} {R : List Nat} {T : Nat} {t : Tabs} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a ua va kaM b ub vb kbM kRest o : Nat} {ja jb : Bool}
    {prefWs bsWs hs hs_out : List Nat}
    (ht : TabsP u R T t) (hn : ∀ sx ∈ next, Impossible u (W T) k (sx.map W).toFinset)
    (ndW : (s.map W).Nodup) (hlt_s : ∀ x ∈ s, x < 2 ^ 64) (ho4 : allowed u o)
    (hperm : (a :: b :: (prefWs ++ bsWs)).Perm s) (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (ha : WInv u t.mts t.xts (a, ua, va, kaM)) (hb : WInv u t.mts t.xts (b, ub, vb, kbM))
    (hkR : KMaskCov u t.mts t.xts kRest (prefWs ++ bsWs))
    (hfresh : W (nb o a b) ∉ s.map W) (hnot0 : W (nb o a b) ≠ zero) (hnot1 : W (nb o a b) ≠ one)
    (hpk : pairKill u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
      s a ua va kaM b ub vb kbM kRest prefWs bsWs hs = some hs_out) :
    Impossible u (W T) k (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset := by
  have chk1 := fun hs1 hs2 kz hkz hchk =>
    chkOpKill_ok ht hn ndW hlt_s ho4 hperm hfit ha.2.2.2.1 hb.2.2.2.1 hfresh hkR (kmCov_single ha) (kmCov_single hb) (kz := kz) hkz (hs := hs1) (hs' := hs2) hchk
  have ha_u := fun i j hi hj => (ha.2.2.2.2 i j hi hj).1
  have ha_v := fun i j hi hj => (ha.2.2.2.2 i j hi hj).2.1
  have hb_u := fun i j hi hj => (hb.2.2.2.2 i j hi hj).1
  have hb_v := fun i j hi hj => (hb.2.2.2.2 i j hi hj).2.1
  dsimp only at ha_u ha_v hb_u hb_v
  unfold pairKill at hpk
  cases u
  · simp only [Bool.cond_false] at hpk
    simp only [Bool.false_eq_true, ↓reduceIte] at ha_v hb_v
    cases hr0 : (if Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s then some hs
        else chkOpKill false (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
          a b (Nat.land a b) kaM kbM kRest (Nat.land (Nat.land ua ub) (Nat.lor va vb)) prefWs bsWs hs) with
    | none => rw [hr0] at hpk; cases hpk
    | some hs1 =>
      rw [hr0] at hpk; dsimp only at hpk
      rcases ho4 with ho2 | ⟨hf, _⟩
      · have ho01 : o = 0 ∨ o = 1 := by omega
        rcases ho01 with rfl | rfl
        · have hns := not_skip_of hnot0 hnot1 hfresh
          change (Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s) = false at hns
          simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr0
          have hkz := kz_cov_raw (u := false) (z := nb 0 a b) (kz := Nat.land (Nat.land ua ub) (Nat.lor va vb))
            (Nat.and_lt_two_pow (Nat.land ua ub) (Nat.or_lt_two_pow ha.2.1 hb.2.1)) (fun i j hi hj => by
            rw [tb_land, tb_land, tb_lor, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
            change _ = (if false = true then _ else ((Nat.land a b).testBit _ && !((Nat.land a b).testBit _)))
            rw [tb_land, tb_land]; cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs hs1 _ hkz hr0
        · have hns := not_skip_of hnot0 hnot1 hfresh
          change (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || mem1 (Nat.lor a b) s) = false at hns
          simp only [hns, Bool.false_eq_true, ↓reduceIte] at hpk
          have hkz := kz_cov_raw (u := false) (z := nb 1 a b) (kz := Nat.land (Nat.lor ua ub) (Nat.land va vb))
            (Nat.and_lt_two_pow (Nat.lor ua ub) (Nat.and_lt_two_pow va hb.2.1)) (fun i j hi hj => by
            rw [tb_land, tb_lor, tb_land, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
            change _ = (if false = true then _ else ((Nat.lor a b).testBit _ && !((Nat.lor a b).testBit _)))
            rw [tb_lor, tb_lor]; cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs1 hs_out _ hkz hpk
      · exact Bool.noConfusion hf
  · simp only [Bool.cond_true] at hpk
    simp only [↓reduceIte] at ha_v hb_v
    cases hr0 : (if Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s then some hs
        else chkOpKill true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
          a b (Nat.land a b) kaM kbM kRest (Nat.xor (Nat.land ua ub) (Nat.land va vb)) prefWs bsWs hs) with
    | none => rw [hr0] at hpk; cases hpk
    | some hs1 =>
      rw [hr0] at hpk; dsimp only at hpk
      cases hr1 : (if Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || mem1 (Nat.lor a b) s then some hs1
          else chkOpKill true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
            t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
            a b (Nat.lor a b) kaM kbM kRest (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) prefWs bsWs hs1) with
      | none => rw [hr1] at hpk; cases hpk
      | some hs2 =>
        rw [hr1] at hpk; dsimp only at hpk
        cases hr2 : (if Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) full || mem1 (Nat.xor a (Nat.land a b)) s then some hs2
            else chkOpKill true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
              t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
              a b (Nat.xor a (Nat.land a b)) kaM kbM kRest (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) prefWs bsWs hs2) with
        | none => rw [hr2] at hpk; cases hpk
        | some hs3 =>
          rw [hr2] at hpk; dsimp only at hpk
          have ho03 : o = 0 ∨ o = 1 ∨ o = 2 ∨ o = 3 := by rcases ho4 with h | ⟨_, h⟩ <;> omega
          rcases ho03 with rfl | rfl | rfl | rfl
          · have hns := not_skip_of hnot0 hnot1 hfresh
            change (Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr0
            have hkz := kz_cov (u := true) (z := nb 0 a b) (Nat.and_lt_two_pow ua hb.1) (Nat.and_lt_two_pow va hb.2.1) (fun i j hi hj => by
              dsimp only; rw [Nat.testBit_and, Nat.testBit_and, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
              change _ = (Nat.land a b).testBit _ ∧ _ = (Nat.land a b).testBit _
              rw [tb_land, tb_land]; exact ⟨rfl, rfl⟩)
            exact chk1 hs hs1 _ hkz hr0
          · have hns := not_skip_of hnot0 hnot1 hfresh
            change (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || mem1 (Nat.lor a b) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr1
            have hkz := kz_cov (u := true) (z := nb 1 a b) (Nat.or_lt_two_pow ha.1 hb.1) (Nat.or_lt_two_pow ha.2.1 hb.2.1) (fun i j hi hj => by
              dsimp only; rw [Nat.testBit_or, Nat.testBit_or, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
              change _ = (Nat.lor a b).testBit _ ∧ _ = (Nat.lor a b).testBit _
              rw [tb_lor, tb_lor]; exact ⟨rfl, rfl⟩)
            exact chk1 hs1 hs2 _ hkz hr1
          · have hns := not_skip_of hnot0 hnot1 hfresh
            change (Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) full || mem1 (Nat.xor a (Nat.land a b)) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr2
            have hkz := kz_cov (u := true) (z := nb 2 a b) (@sub_land_lt ua ub _ ha.1) (@sub_land_lt va vb _ ha.2.1) (fun i j hi hj => by
              rw [sub_land_tb, sub_land_tb, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
              change _ = (Nat.xor a (Nat.land a b)).testBit _ ∧ _ = (Nat.xor a (Nat.land a b)).testBit _
              rw [tb_xor, tb_land, tb_xor, tb_land]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl, by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
            exact chk1 hs2 hs3 _ hkz hr2
          · have hns := not_skip_of hnot0 hnot1 hfresh
            change (Nat.beq (Nat.xor b (Nat.land a b)) 0 || Nat.beq (Nat.xor b (Nat.land a b)) full || mem1 (Nat.xor b (Nat.land a b)) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hpk
            have hkz := kz_cov (u := true) (z := nb 3 a b) (@sub_land_lt ub ua _ hb.1) (@sub_land_lt vb va _ hb.2.1) (fun i j hi hj => by
              rw [sub_land_tb, sub_land_tb, hb_u i j hi hj, ha_u i j hi hj, hb_v i j hi hj, ha_v i j hi hj]
              change _ = (Nat.xor b (Nat.land a b)).testBit _ ∧ _ = (Nat.xor b (Nat.land a b)).testBit _
              rw [tb_xor, tb_land, tb_xor, tb_land]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl, by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
            exact chk1 hs3 hs_out _ hkz hpk
theorem goBK_ok {u : Bool} {allM k rlen n0 n1 nl : Nat} {cuts : List (List CutV)} {kwms : List (List KwM)}
    {perms : List (List Nat)} {nx : List (List (List Nat))} {s : List Nat} {P Q : List Nat}
    {a ua va kaM : Nat} :
    ∀ (ws : List (Nat × Nat × Nat × Nat)) (wsWs prefWs : List Nat) (prefK : Nat) (hs hs_out : List Nat),
    wsWs = ws.map Prod.fst →
    (∀ x ∈ ws, WInv u P Q x) → KMaskCov u P Q prefK prefWs →
    goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM prefWs ws wsWs (suffOr ws) prefK hs = some hs_out →
    ∀ w ∈ ws, ∃ (pW bW : List Nat) (kRest : Nat) (hs' hs_r : List Nat),
      (w.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧
      KMaskCov u P Q kRest (pW ++ bW) ∧
      pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM w.1 w.2.1 w.2.2.1 w.2.2.2 kRest pW bW hs' = some hs_r := by
  intro ws
  induction ws with
  | nil => intro _ _ _ _ _ _ _ _ _ w hw; cases hw
  | cons hd tl ih =>
    intro wsWs prefWs prefK hs hs_out hwsWs hws hkP hgo w hw
    cases wsWs with
    | nil => cases hwsWs
    | cons b0 tlWs =>
      have htlWs : tlWs = tl.map Prod.fst := (List.cons.inj hwsWs).2
      have hhd : WInv u P Q hd := hws hd (List.mem_cons_self ..)
      have htl : ∀ x ∈ tl, WInv u P Q x := fun x hx => hws x (List.mem_cons_of_mem _ hx)
      have hsuf := suffOr_ok u P Q tl htl
      unfold goBK at hgo
      cases hst : suffOr tl with
      | nil =>
        have : ∀ l : List (Nat × Nat × Nat × Nat), suffOr l ≠ [] := fun l => by
          cases l with | nil => decide | cons hd tl => unfold suffOr; cases suffOr tl <;> exact List.cons_ne_nil _ _
        exact False.elim (this tl hst)
      | cons sf sfs =>
        have hsuf_eq : suffOr (hd :: tl) = (Nat.lor hd.2.2.2 sf) :: sf :: sfs := by
          unfold suffOr; rw [hst]
        rw [hsuf_eq] at hgo
        dsimp only at hgo
        have hsf_cov : KMaskCov u P Q sf (tl.map Prod.fst) := by simp only [hst, List.headD_cons] at hsuf; exact hsuf
        have hkR := kmCov_lor hkP hsf_cov
        cases hpk_eq : pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 (Nat.lor prefK sf) prefWs tlWs hs with
        | none => rw [hpk_eq] at hgo; cases hgo
        | some hs1 =>
          rw [hpk_eq] at hgo; dsimp only at hgo
          rcases List.mem_cons.mp hw with rfl | hw
          · refine ⟨prefWs, tlWs, Nat.lor prefK sf, hs, hs1, ?_, ?_, hpk_eq⟩
            · rw [htlWs, List.map_cons]; exact List.perm_middle.symm
            · rw [htlWs]; exact hkR
          · have hkP' : KMaskCov u P Q (Nat.lor prefK hd.2.2.2) (hd.1 :: prefWs) := by
              have hc := kmCov_lor (kmCov_single hhd) hkP
              rwa [show Nat.lor hd.2.2.2 prefK = Nat.lor prefK hd.2.2.2 from Nat.or_comm _ _] at hc
            have hgo'' : goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM (hd.1 :: prefWs) tl tlWs (suffOr tl) (Nat.lor prefK hd.2.2.2) hs1 = some hs_out := by
              rw [hst]; exact hgo
            obtain ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ := ih tlWs (hd.1 :: prefWs) (Nat.lor prefK hd.2.2.2) hs1 hs_out htlWs htl hkP' hgo'' w hw
            refine ⟨pW, bW, kRest, hs', hs_r, hp'.trans ?_, hk', hpk'⟩
            rw [List.map_cons]
            exact List.perm_middle.symm
theorem goAK_ok {u : Bool} {allM k rlen n0 n1 nl : Nat} {cuts : List (List CutV)} {kwms : List (List KwM)}
    {perms : List (List Nat)} {nx : List (List (List Nat))} {s : List Nat} {P Q : List Nat} :
    ∀ (ws : List (Nat × Nat × Nat × Nat)) (wsWs prefWs : List Nat) (prefK : Nat) (hs hs_out : List Nat),
    wsWs = ws.map Prod.fst →
    (∀ x ∈ ws, WInv u P Q x) → KMaskCov u P Q prefK prefWs →
    goAK u allM k rlen n0 n1 nl cuts kwms perms nx s prefWs ws wsWs (suffOr ws) prefK hs = some hs_out →
    ∀ x ∈ ws, ∀ y ∈ ws, x.1 ≠ y.1 →
      (∃ (pW bW : List Nat) (kRest : Nat) (hs' hs_r : List Nat),
        (x.1 :: y.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧
        KMaskCov u P Q kRest (pW ++ bW) ∧
        pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s x.1 x.2.1 x.2.2.1 x.2.2.2 y.1 y.2.1 y.2.2.1 y.2.2.2 kRest pW bW hs' = some hs_r) ∨
      (∃ (pW bW : List Nat) (kRest : Nat) (hs' hs_r : List Nat),
        (y.1 :: x.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧
        KMaskCov u P Q kRest (pW ++ bW) ∧
        pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s y.1 y.2.1 y.2.2.1 y.2.2.2 x.1 x.2.1 x.2.2.1 x.2.2.2 kRest pW bW hs' = some hs_r) := by
  intro ws
  induction ws with
  | nil => intro _ _ _ _ _ _ _ _ _ x hx; cases hx
  | cons hd tl ih =>
    intro wsWs prefWs prefK hs hs_out hwsWs hws hkP hgo x hx y hy hxy
    cases wsWs with
    | nil => cases hwsWs
    | cons a0 tlWs =>
      have htlWs : tlWs = tl.map Prod.fst := (List.cons.inj hwsWs).2
      have hhd : WInv u P Q hd := hws hd (List.mem_cons_self ..)
      have htl : ∀ z ∈ tl, WInv u P Q z := fun z hz => hws z (List.mem_cons_of_mem _ hz)
      unfold goAK at hgo
      cases hst : suffOr tl with
      | nil =>
        have : ∀ l : List (Nat × Nat × Nat × Nat), suffOr l ≠ [] := fun l => by
          cases l with | nil => decide | cons hd tl => unfold suffOr; cases suffOr tl <;> exact List.cons_ne_nil _ _
        exact False.elim (this tl hst)
      | cons sf sfs =>
        have hsuf_eq : suffOr (hd :: tl) = (Nat.lor hd.2.2.2 sf) :: sf :: sfs := by
          unfold suffOr; rw [hst]
        rw [hsuf_eq] at hgo
        dsimp only at hgo
        cases hbk0 : goBK u allM k rlen n0 n1 nl cuts kwms perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 prefWs tl tlWs (sf :: sfs) prefK hs with
        | none => rw [hbk0] at hgo; cases hgo
        | some hs1 =>
          rw [hbk0] at hgo; dsimp only at hgo
          have hbk : goBK u allM k rlen n0 n1 nl cuts kwms perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 prefWs tl tlWs (suffOr tl) prefK hs = some hs1 := by
            rw [hst]; exact hbk0
          rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
          · exact absurd rfl hxy
          · obtain ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ := goBK_ok tl tlWs prefWs prefK hs hs1 htlWs htl hkP hbk y hy'
            refine Or.inl ⟨pW, bW, kRest, hs', hs_r, (List.Perm.cons x.1 hp').trans ?_, hk', hpk'⟩
            rw [List.map_cons]; exact List.perm_middle.symm
          · obtain ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ := goBK_ok tl tlWs prefWs prefK hs hs1 htlWs htl hkP hbk x hx'
            refine Or.inr ⟨pW, bW, kRest, hs', hs_r, (List.Perm.cons y.1 hp').trans ?_, hk', hpk'⟩
            rw [List.map_cons]; exact List.perm_middle.symm
          · have hkP' : KMaskCov u P Q (Nat.lor prefK hd.2.2.2) (hd.1 :: prefWs) := by
              have hc := kmCov_lor (kmCov_single hhd) hkP
              rwa [show Nat.lor hd.2.2.2 prefK = Nat.lor prefK hd.2.2.2 from Nat.or_comm _ _] at hc
            have hgo' : goAK u allM k rlen n0 n1 nl cuts kwms perms nx s (hd.1 :: prefWs) tl tlWs (suffOr tl) (Nat.lor prefK hd.2.2.2) hs1 = some hs_out := by rw [hst]; exact hgo
            have res := ih tlWs (hd.1 :: prefWs) (Nat.lor prefK hd.2.2.2) hs1 hs_out htlWs htl hkP' hgo' x hx' y hy' hxy
            have hm : ((hd.1 :: prefWs) ++ tl.map Prod.fst).Perm (prefWs ++ (hd :: tl).map Prod.fst) := by
              rw [List.map_cons]; exact List.perm_middle.symm
            rcases res with ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ | ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩
            · exact Or.inl ⟨pW, bW, kRest, hs', hs_r, hp'.trans hm, hk', hpk'⟩
            · exact Or.inr ⟨pW, bW, kRest, hs', hs_r, hp'.trans hm, hk', hpk'⟩
theorem stStep {u R T E t k next s hs hs_out} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hn : ∀ sx ∈ next, Impossible u (W T) k (sx.map W).toFinset)
    (h : stOK u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mkRep t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) s hs = some hs_out) :
    Impossible u (W T) (k + 1) (s.map W).toFinset := by
  have b := baseOK_ok hB
  unfold stOK at h
  dsimp only at h
  cases hpre : asc s && !(mem1 T s)
  · simp only [hpre, Bool.not_false, ↓reduceIte] at h; cases h
  · simp only [hpre, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hpre
    obtain ⟨ha, hT⟩ := hpre
    obtain ⟨nd, ndW⟩ := asc_nodup ha
    have lt := (asc_ok ha).2
    have hTm : W T ∉ s.map W := by
      intro hm; obtain ⟨x, hx, e⟩ := List.mem_map.mp hm
      have := W_inj (lt x hx) b.1 e; subst this
      have : mem1 x s = true := List.any_eq_true.mpr ⟨x, hx, Nat.beq_refl x⟩
      rw [hT] at this; exact Bool.noConfusion this
    let winfo := s.map (mkWI u (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length)
      (mkRep t.xts.length t.mts.length) (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1)
      (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2)))
    have hfst : winfo.map Prod.fst = s := by
      rw [List.map_map]; exact (List.map_congr_left fun _ _ => rfl).trans (List.map_id s)
    have hwinfo : ∀ x ∈ winfo, WInv u t.mts t.xts x := by
      intro x hx
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
      exact wInv_mk u t.mts t.xts (lt w hw)
    apply enum_step ndW hTm
    intro a' ha' b' hb' d hd ka kb hab fresh hprop hlen
    obtain ⟨a, ham, rfl⟩ := List.mem_map.mp ha'
    obtain ⟨c, hcm, rfl⟩ := List.mem_map.mp hb'
    have hac : a ≠ c := fun h => hab (by rw [h])
    have ha_ex : ∃ xa ∈ winfo, xa.1 = a := by
      rw [← hfst] at ham
      obtain ⟨xa, hxa, e⟩ := List.mem_map.mp ham
      exact ⟨xa, hxa, e⟩
    have hc_ex : ∃ xc ∈ winfo, xc.1 = c := by
      rw [← hfst] at hcm
      obtain ⟨xc, hxc, e⟩ := List.mem_map.mp hcm
      exact ⟨xc, hxc, e⟩
    obtain ⟨xa, hxa, exa⟩ := ha_ex
    obtain ⟨xc, hxc, exc⟩ := hc_ex
    have hne_xc : xa.1 ≠ xc.1 := by rw [exa, exc]; exact hac
    have allM_eq : Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1 = 2 ^ (t.mts.length * t.xts.length) - 1 := rfl
    have hgo' : goAK u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
        t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
        s [] winfo s (suffOr winfo) 0 hs = some hs_out := by rw [← allM_eq]; exact h
    have hpairs := goAK_ok winfo s [] 0 hs hs_out hfst.symm hwinfo (kmCov_zero u t.mts t.xts) hgo' xa hxa xc hxc hne_xc
    have runPair : ∀ {p1 p2 u1 v1 k1 u2 v2 k2 pW bW kRest hs' hs_r o ja jb},
        WInv u t.mts t.xts (p1, u1, v1, k1) → WInv u t.mts t.xts (p2, u2, v2, k2) →
        (p1 :: p2 :: (pW ++ bW)).Perm s →
        KMaskCov u t.mts t.xts kRest (pW ++ bW) →
        pairKill u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
          s p1 u1 v1 k1 p2 u2 v2 k2 kRest pW bW hs' = some hs_r →
        allowed u o → W (nb o p1 p2) = bin d (W a) (W c) →
        ((pW ++ bW).length + (bl ja + bl jb) ≤ k) →
        Impossible u (W T) k (kidW (pW ++ bW) p1 p2 (nb o p1 p2) ja jb).toFinset := by
      intro p1 p2 u1 v1 k1 u2 v2 k2 pW bW kRest hs' hs_r o ja jb hp1 hp2 hperm hkR hpk ho4 hW hfit
      exact pairKill_ok ht hn ndW lt ho4 hperm hfit hp1 hp2 hkR (hW ▸ fresh) (hW ▸ hprop.1) (hW ▸ hprop.2) hpk
    rw [Nat.add_sub_cancel]
    rcases hpairs with ⟨pW, bW, kRest, hs', hs_r, hperm, hkR, hpk⟩ | ⟨pW, bW, kRest, hs', hs_r, hperm, hkR, hpk⟩
    · rw [hfst, List.nil_append, exa, exc] at hperm
      rw [exa, exc] at hpk
      have rp : (((s.map W).erase (W a)).erase (W c)).Perm ((pW ++ bW).map W) := by
        have e1 := (hperm.map W).erase (W a); simp only [List.map_cons, List.erase_cons_head] at e1
        have e2 := e1.erase (W c); simp only [List.erase_cons_head] at e2; exact e2.symm
      have lenr : (((s.map W).erase (W a)).erase (W c)).length = (pW ++ bW).length := by rw [rp.length_eq, List.length_map]
      have fits : (pW ++ bW).length + (bl ka + bl kb) ≤ k := by
        have h := hlen; unfold childTwo at h
        cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.length_cons, lenr] at h <;> simp only [bl, Bool.cond_true, Bool.cond_false] <;> omega
      have r := runPair (exa ▸ hwinfo xa hxa) (exc ▸ hwinfo xc hxc) hperm hkR hpk hd (W_nb d a c) fits
      have e : (childTwo (s.map W) (W a) (W c) d ka kb).toFinset = (kidW (pW ++ bW) a c (nb d a c) ka kb).toFinset := by
        unfold childTwo kidW; rw [W_nb]; ext v; cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, rp.mem_iff]
      rw [e]; exact r
    · rw [hfst, List.nil_append, exa, exc] at hperm
      rw [exa, exc] at hpk
      have rp : (((s.map W).erase (W a)).erase (W c)).Perm ((pW ++ bW).map W) := by
        have e := ((List.Perm.swap _ _ _).trans hperm).map W
        have e1 := e.erase (W a); simp only [List.map_cons, List.erase_cons_head] at e1
        have e2 := e1.erase (W c); simp only [List.erase_cons_head] at e2; exact e2.symm
      have lenr : (((s.map W).erase (W a)).erase (W c)).length = (pW ++ bW).length := by rw [rp.length_eq, List.length_map]
      have fits : (pW ++ bW).length + (bl kb + bl ka) ≤ k := by
        have h := hlen; unfold childTwo at h
        cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.length_cons, lenr] at h <;> simp only [bl, Bool.cond_true, Bool.cond_false] <;> omega
      have hfl := flip_flip hd
      have r := runPair (exc ▸ hwinfo xc hxc) (exa ▸ hwinfo xa hxa) hperm hkR hpk hfl.1 (by rw [W_nb]; exact (bin_flip hd _ _).symm) fits
      have e : (childTwo (s.map W) (W a) (W c) d ka kb).toFinset = (kidW (pW ++ bW) c a (nb (flipOp d) c a) kb ka).toFinset := by
        unfold childTwo kidW; rw [W_nb, bin_flip hd]; ext v; cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, rp.mem_iff, or_left_comm]
      rw [e]; exact r
theorem levelLoop_ok {u R T E t k next} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hn : ∀ sx ∈ next, Impossible u (W T) k (sx.map W).toFinset) :
    ∀ (Ws : List (List Nat)) (hs : List Nat),
    levelLoop u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mkRep t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) Ws hs = true →
    LevelN u T (k + 1) Ws
  | [], _, _, _, h => by cases h
  | s :: ss, hs, hl, st, hst => by
    unfold levelLoop at hl
    cases h1 : stOK u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
        (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mkRep t.xts.length t.mts.length)
        (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
        (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) s hs with
    | none => rw [h1] at hl; cases hl
    | some hs' =>
      rw [h1] at hl; dsimp only at hl
      rcases List.mem_cons.mp hst with rfl | hst
      · exact stStep hB ht hn h1
      · exact levelLoop_ok hB ht hn ss hs' hl st hst
def cfgChk (t : Tabs) (n0 n1 blkM M N pow2N repM allM : Nat) (PM QM : List Nat) : Bool :=
  Nat.beq n0 t.cuts.length && Nat.beq n1 (Nat.add t.cuts.length t.kws.length) &&
  Nat.beq M t.mts.length && Nat.beq N t.xts.length &&
  Nat.beq pow2N (Nat.pow 2 t.xts.length) &&
  Nat.beq blkM (Nat.sub (Nat.pow 2 t.xts.length) 1) &&
  Nat.beq repM (mkRep t.xts.length t.mts.length) &&
  Nat.beq allM (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) &&
  (PM == t.mts.map (Nat.pow 2)) && (QM == t.xts.map (Nat.pow 2))
def DagCfg (u : Bool) (R : List Nat) (T : Nat) (E : List (Nat × Nat × Nat)) (t : Tabs)
    (n0 n1 blkM M N pow2N repM allM : Nat) (PM QM : List Nat) (cuts : List (List CutV)) (kwms : List (List KwM)) : Prop :=
  baseOK T R E = true ∧ TabsP u R T t ∧
  n0 = t.cuts.length ∧ n1 = t.cuts.length + t.kws.length ∧
  M = t.mts.length ∧ N = t.xts.length ∧
  pow2N = Nat.pow 2 t.xts.length ∧
  blkM = Nat.sub (Nat.pow 2 t.xts.length) 1 ∧
  repM = mkRep t.xts.length t.mts.length ∧
  allM = Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1 ∧
  PM = t.mts.map (Nat.pow 2) ∧ QM = t.xts.map (Nat.pow 2) ∧
  cuts = toC16 t.cuts ∧ kwms = toC16 (t.kws.map mkKwM)
theorem mkDagCfg {u R T E t n0 n1 blkM M N pow2N repM allM PM QM} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hc : cfgChk t n0 n1 blkM M N pow2N repM allM PM QM = true) :
    DagCfg u R T E t n0 n1 blkM M N pow2N repM allM PM QM (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) := by
  simp only [cfgChk, Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, hM⟩, hN⟩, hpow⟩, hblk⟩, hrep⟩, hall⟩, hPM⟩, hQM⟩ := hc
  exact ⟨hB, ht, Nat.eq_of_beq_eq_true h0, Nat.eq_of_beq_eq_true h1,
    Nat.eq_of_beq_eq_true hM, Nat.eq_of_beq_eq_true hN, Nat.eq_of_beq_eq_true hpow,
    Nat.eq_of_beq_eq_true hblk, Nat.eq_of_beq_eq_true hrep, Nat.eq_of_beq_eq_true hall,
    hPM, hQM, rfl, rfl⟩
theorem levelStep_fast {u R T E t k next Wpart n0 n1 nl blkM M N pow2N repM allM PM QM cuts kwms nx}
    (hs : List Nat) (hC : DagCfg u R T E t n0 n1 blkM M N pow2N repM allM PM QM cuts kwms)
    (hI : LevelN u T k next) (hnl : nl = next.length) (hnx : nx = toC16 next)
    (h : levelLoop u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms t.perms nx Wpart hs = true) :
    LevelN u T (k + 1) Wpart := by
  obtain ⟨hB, ht, e0, e1, _eM, _eN, epow, eblk, erep, eall, ePM, eQM, ecuts, ekwms⟩ := hC
  subst e0 e1 epow eblk erep eall ePM eQM ecuts ekwms hnl hnx
  exact levelLoop_ok hB ht hI Wpart hs h
def fOf (T : Nat) (x : Fin 6 → Bool) : Bool := T.testBit (PEqualNP.MetaComplexity.tableIndex x)
def plainOf (T : Nat) : Nat := if T.testBit 0 then T ^^^ full else T
def theInputs : List Sig := rootsW [0, 1, 2, 3, 4, 5]
def sample (r : Row) (i : Fin 6) : Bool := bit r (theInputs.getD i.val zero)
theorem theList : List.ofFn (fun i : Fin 6 => theInputs.getD i.val zero) = theInputs := rfl
theorem sampled (r : Row) : List.ofFn (sample r) = theInputs.map (bit r) := by rw [← theList, List.map_ofFn]; rfl
theorem ti_row : ∀ p : Fin 64, PEqualNP.MetaComplexity.tableIndex (fun i : Fin 6 => (p : Nat).testBit i) = p := by
  intro p
  unfold PEqualNP.MetaComplexity.tableIndex
  rw [Fin.sum_univ_six]
  change (if p.val.testBit 0 = true then 2 ^ 0 else 0) + (if p.val.testBit 1 = true then 2 ^ 1 else 0) +
    (if p.val.testBit 2 = true then 2 ^ 2 else 0) + (if p.val.testBit 3 = true then 2 ^ 3 else 0) +
    (if p.val.testBit 4 = true then 2 ^ 4 else 0) + (if p.val.testBit 5 = true then 2 ^ 5 else 0) = p.val
  have hp := p.isLt
  have hb : ∀ (k : Nat), (if p.val.testBit k = true then 2 ^ k else 0) = (p.val / 2 ^ k % 2) * 2 ^ k := by
    intro k; rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
    rcases Nat.mod_two_eq_zero_or_one (p.val / 2 ^ k) with h | h <;> rw [h] <;> simp
  simp only [hb]
  omega
theorem sample_eq (r : Row) (i : Fin 6) : sample r i = r.val.testBit i.val := by
  match i with
  | ⟨0, _⟩ => exact (bit_W r (xN 0)).trans (xN_tb 0 r)
  | ⟨1, _⟩ => exact (bit_W r (xN 1)).trans (xN_tb 1 r)
  | ⟨2, _⟩ => exact (bit_W r (xN 2)).trans (xN_tb 2 r)
  | ⟨3, _⟩ => exact (bit_W r (xN 3)).trans (xN_tb 3 r)
  | ⟨4, _⟩ => exact (bit_W r (xN 4)).trans (xN_tb 4 r)
  | ⟨5, _⟩ => exact (bit_W r (xN 5)).trans (xN_tb 5 r)
theorem sample_ti (r : Row) : PEqualNP.MetaComplexity.tableIndex (sample r) = r.val := by
  have he : sample r = fun i : Fin 6 => r.val.testBit i.val := funext (sample_eq r)
  rw [he]; exact ti_row r
theorem theTable (T : Nat) : ∀ r : Row, bit r (W T) = fOf T (sample r) := by
  intro r; rw [bit_W]; simp only [fOf, sample_ti]
theorem theEval (C : Circuit) (h : PEqualNP.MetaComplexity.FanInTwo C) (i : Nat) (r : Row) :
    bit r ((execute C.gates theInputs).getD i zero) = (C.wires (List.ofFn (sample r))).getD i false := by
  rw [← b_read, execute_bits _ _ _ (fun g hg => (h g hg).1), sampled]; rfl
def pack6 (b0 b1 b2 b3 b4 b5 : Bool) : Row :=
  ⟨((bif b0 then 1 else 0) + (bif b1 then 2 else 0) + (bif b2 then 4 else 0) +
    (bif b3 then 8 else 0) + (bif b4 then 16 else 0) + (bif b5 then 32 else 0)) % 64, Nat.mod_lt _ (by decide)⟩
theorem sample_pack6 (b0 b1 b2 b3 b4 b5 : Bool) (i : Fin 6) :
    sample (pack6 b0 b1 b2 b3 b4 b5) i =
      (match i with | ⟨0, _⟩ => b0 | ⟨1, _⟩ => b1 | ⟨2, _⟩ => b2 | ⟨3, _⟩ => b3 | ⟨4, _⟩ => b4 | ⟨5, _⟩ => b5) := by
  rw [sample_eq]
  change (((bif b0 then 1 else 0) + (bif b1 then 2 else 0) + (bif b2 then 4 else 0) +
    (bif b3 then 8 else 0) + (bif b4 then 16 else 0) + (bif b5 then 32 else 0)) % 64).testBit i.val = _
  set a0 := bif b0 then 1 else 0
  set a1 := bif b1 then 1 else 0
  set a2 := bif b2 then 1 else 0
  set a3 := bif b3 then 1 else 0
  set a4 := bif b4 then 1 else 0
  set a5 := bif b5 then 1 else 0
  have h1 : (bif b1 then 2 else 0) = 2 * a1 := by cases b1 <;> rfl
  have h2 : (bif b2 then 4 else 0) = 4 * a2 := by cases b2 <;> rfl
  have h3 : (bif b3 then 8 else 0) = 8 * a3 := by cases b3 <;> rfl
  have h4 : (bif b4 then 16 else 0) = 16 * a4 := by cases b4 <;> rfl
  have h5 : (bif b5 then 32 else 0) = 32 * a5 := by cases b5 <;> rfl
  have c0 : a0 ≤ 1 := by cases b0 <;> decide
  have c1 : a1 ≤ 1 := by cases b1 <;> decide
  have c2 : a2 ≤ 1 := by cases b2 <;> decide
  have c3 : a3 ≤ 1 := by cases b3 <;> decide
  have c4 : a4 ≤ 1 := by cases b4 <;> decide
  have c5 : a5 ≤ 1 := by cases b5 <;> decide
  rw [h1, h2, h3, h4, h5, Nat.mod_eq_of_lt (by omega), Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
  match i with
  | ⟨0, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 1 % 2 != 0) = b0; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 1 % 2 = a0 by omega]; cases b0 <;> rfl
  | ⟨1, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 2 % 2 != 0) = b1; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 2 % 2 = a1 by omega]; cases b1 <;> rfl
  | ⟨2, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 4 % 2 != 0) = b2; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 4 % 2 = a2 by omega]; cases b2 <;> rfl
  | ⟨3, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 8 % 2 != 0) = b3; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 8 % 2 = a3 by omega]; cases b3 <;> rfl
  | ⟨4, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 16 % 2 != 0) = b4; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 16 % 2 = a4 by omega]; cases b4 <;> rfl
  | ⟨5, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 32 % 2 != 0) = b5; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 32 % 2 = a5 by omega]; cases b5 <;> rfl
theorem sample_surj (x : Fin 6 → Bool) :
    sample (pack6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) = x := by
  funext i; rw [sample_pack6]
  match i with
  | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl | ⟨4, _⟩ => rfl | ⟨5, _⟩ => rfl
theorem witOK_sound {C : Circuit} {T : Nat} (h : PEqualNP.MetaComplexity.FanInTwo C)
    (heq : ((execute C.gates theInputs).getD C.output zero == W T) = true) :
    ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = fOf T x := by
  have heq' : (execute C.gates theInputs).getD C.output zero = W T := eq_of_beq heq
  intro x
  rw [← sample_surj x]
  change (C.wires (List.ofFn (sample (pack6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))))).getD C.output false = _
  rw [← theEval C h C.output (pack6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)), heq', theTable]
theorem physical {T_raw : Nat} {E} (hB : baseOK (if T_raw.testBit 0 then T_raw ^^^ full else T_raw) [0, 1, 2, 3, 4, 5] E = true)
    (u : Bool) (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (mono : u = false → ∀ g ∈ C.gates, isNot g = false)
    (h0 : T_raw.testBit 0 = false ∨ u = true)
    (computes : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = fOf T_raw x) :
    ∃ k, k ≤ C.gates.countP (fun g => !isNot g) ∧ Live u (W (if T_raw.testBit 0 then T_raw ^^^ full else T_raw)) k theInputs.toFinset := by
  let Tp := if T_raw.testBit 0 then T_raw ^^^ full else T_raw
  have b := baseOK_ok hB
  have goalEq : (execute C.gates theInputs).getD C.output zero = W T_raw := by
    apply BitVec.eq_of_getLsbD_eq; intro j hj; let r : Row := ⟨j, hj⟩
    exact (theEval C legal C.output r).trans ((computes (sample r)).trans (theTable T_raw r).symm)
  have hnorm : nrm u (W T_raw) = W Tp := by
    cases hb0 : T_raw.testBit 0
    · have ht : Tp = T_raw := by simp only [Tp, hb0, Bool.false_eq_true, ite_false]
      have hbw : bit 0 (W T_raw) = false := (bit_W 0 T_raw).trans hb0
      rw [ht, nrm_id hbw]
    · have hu : u = true := h0.resolve_left (by rw [hb0]; exact (fun hh => Bool.noConfusion hh))
      subst hu
      have ht : Tp = T_raw ^^^ full := by simp only [Tp, hb0, ite_true]
      have hbw : bit 0 (W T_raw) = true := (bit_W 0 T_raw).trans hb0
      rw [ht]; unfold nrm; simp only [hbw, Bool.true_and, ite_true]
      apply bit_ext; intro r; rw [bit_neg, bit_W, bit_W]
      have hfr : full.testBit r.val = true := by have := r.isLt; revert r; decide +kernel
      rw [Nat.testBit_xor, hfr]; cases T_raw.testBit r.val <;> rfl
  have out := get_rep (u := u) (execute C.gates theInputs) C.output
  unfold Repr at out
  rw [goalEq, hnorm] at out
  obtain ⟨k, S, hk, run, sub⟩ := extract (u := u) C.gates theInputs legal mono b.2.2.2.2.2 (out.resolve_right (fun h => h b.2.2.2.2.2))
  unfold theInputs at sub
  rw [nrm_map b.2.2.2.1] at sub
  have eq : S = theInputs.toFinset := by
    ext a; constructor
    · exact fun h => List.mem_toFinset.mpr (sub a h)
    · intro ha; obtain ⟨r, s, hd, iso⟩ := b.2.2.2.2.1 a (List.mem_toFinset.mp ha); exact raw_required run theInputs a sub r s hd iso
  exact ⟨k, hk, eq ▸ run⟩
theorem excludes {u : Bool} {T L : Nat} {E} (hB : baseOK T [0, 1, 2, 3, 4, 5] E = true) (low : LowN u [0, 1, 2, 3, 4, 5] T L) :
    ∀ k, k < L → ¬Live u (W T) k theInputs.toFinset := by
  intro k small run
  have nd : theInputs.Nodup := (baseOK_ok hB).2.2.1
  have steps := list_run run theInputs nd rfl
  obtain ⟨q, bank, built, hit, _⟩ := contraction (observe_proper (baseOK_ok hB).2.2.2.2.2) steps (theInputs.map observe) Reach.start (fun _ h => Or.inl h)
  have bound := low q bank built hit
  omega
theorem gate_mono (g : Gate) (hg : g.op = GateOp.and ∨ g.op = GateOp.or) (a b : List Bool)
    (hle : ∀ i, a.getD i false = true → b.getD i false = true) :
    g.op.eval (g.inputs.map fun i => a.getD i false) = true →
    g.op.eval (g.inputs.map fun i => b.getD i false) = true := by
  rcases hg with h | h <;> rw [h]
  · simp only [GateOp.eval, List.all_eq_true, List.mem_map, id_eq]; rintro h1 _ ⟨i, hi, rfl⟩; exact hle i (h1 _ ⟨i, hi, rfl⟩)
  · simp only [GateOp.eval, List.any_eq_true, List.mem_map, id_eq]; rintro ⟨_, ⟨i, hi, rfl⟩, h1⟩; exact ⟨_, ⟨i, hi, rfl⟩, hle i h1⟩
theorem wires_mono (gs : List Gate) (hgs : ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or)
    (a b : List Bool) (hlen : a.length = b.length) (hle : ∀ i, a.getD i false = true → b.getD i false = true) :
    ∀ i, (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun j => w.getD j false)]) a).getD i false = true →
    (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun j => w.getD j false)]) b).getD i false = true := by
  induction gs generalizing a b with
  | nil => exact fun i hi => hle i hi
  | cons g gs ih =>
    intro i hi
    apply ih (fun g' hg' => hgs g' (List.mem_cons_of_mem g hg')) _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, hlen]) ?_ i hi
    intro j hj
    by_cases hlt : j < a.length
    · have hltb : j < b.length := hlen ▸ hlt
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega), List.getElem_append_left hlt] at hj
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega), List.getElem_append_left hltb, ← List.getD_eq_getElem _ _ hltb]
      rw [← List.getD_eq_getElem _ _ hlt] at hj
      exact hle j hj
    · have heq : j = a.length := by by_contra hne; rw [List.getD_eq_default _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)] at hj; exact Bool.false_ne_true hj
      subst heq
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, Nat.lt_add_one]), List.getElem_append_right (Nat.le_refl _)] at hj
      rw [hlen, List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, Nat.lt_add_one]), List.getElem_append_right (Nat.le_refl _)]
      simp only [Nat.sub_self, List.getElem_cons_zero] at hj ⊢
      exact gate_mono g (hgs g (List.mem_cons_self ..)) a b hle hj
private lemma mono_ops (gs : List Gate)
    (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (hno : ∀ g ∈ gs, isNot g = false) :
    ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or := by
  intro g hg
  rcases (legal g hg).1 with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · simp only [Set.mem_singleton_iff] at h
    have := hno g hg
    simp only [isNot, h, Bool.true_eq_false] at this
private lemma foldl_split_not (gs : List Gate) (h : gs.countP isNot = 1) :
    ∃ pre g post, gs = pre ++ g :: post ∧ isNot g = true ∧
      (∀ x ∈ pre, isNot x = false) ∧ (∀ x ∈ post, isNot x = false) := by
  induction gs with
  | nil => simp only [List.countP_nil] at h; exact absurd h (by decide)
  | cons g gs ih =>
    rw [List.countP_cons] at h
    cases hg : isNot g
    · simp only [hg, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨pre, g', post, eq, hg', hp, hq⟩ := ih h
      refine ⟨g :: pre, g', post, by rw [eq]; rfl, hg', ?_, hq⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hg
      · exact hp x hx
    · simp only [hg, ↓reduceIte] at h
      refine ⟨[], g, gs, rfl, hg, fun _ h' => False.elim (List.not_mem_nil h'), ?_⟩
      intro x hx
      have hz0 : gs.countP isNot = 0 := by omega
      rw [List.countP_eq_zero] at hz0
      cases hqx : isNot x
      · rfl
      · exact absurd hqx (hz0 x hx)
private lemma wires_len (gs : List Gate) (a : List Bool) :
    (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun j => w.getD j false)]) a).length = a.length + gs.length := by
  induction gs generalizing a with
  | nil => exact Nat.add_zero _
  | cons g gs ih => simp only [List.foldl_cons, ih, List.length_append, List.length_cons, List.length_nil]; omega
private lemma le_inputs (p q : Nat) (hle : p &&& q = p) :
    ∀ i, (List.ofFn fun j : Fin 6 => p.testBit j).getD i false = true →
      (List.ofFn fun j : Fin 6 => q.testBit j).getD i false = true := by
  intro i hi
  have hi6 : i < 6 := by
    by_contra hge
    rw [List.getD_eq_default _ _ (by simp only [List.length_ofFn]; omega)] at hi
    exact Bool.false_ne_true hi
  rw [List.getD_eq_getElem _ _ (by simp only [List.length_ofFn, hi6]), List.getElem_ofFn] at hi
  rw [List.getD_eq_getElem _ _ (by simp only [List.length_ofFn, hi6]), List.getElem_ofFn]
  have he : (p &&& q).testBit i = p.testBit i := congrArg (fun z => z.testBit i) hle
  rw [Nat.testBit_and, hi, Bool.true_and] at he
  exact he
private lemma le_step_eq {wa wb : List Bool} {va vb : Bool} (hlen : wa.length = wb.length)
    (hle : ∀ i, wa.getD i false = true → wb.getD i false = true) (hveq : va = vb) :
    ∀ i, (wa ++ [va]).getD i false = true → (wb ++ [vb]).getD i false = true := by
  intro i hi
  by_cases hlt : i < wa.length
  · have hltb : i < wb.length := hlen ▸ hlt
    rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega), List.getElem_append_left hlt] at hi
    rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega), List.getElem_append_left hltb, ← List.getD_eq_getElem _ _ hltb]
    exact hle i (by rwa [List.getD_eq_getElem _ _ hlt])
  · by_cases heq : i = wa.length
    · subst heq
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, Nat.lt_add_one]), List.getElem_append_right (Nat.le_refl _)] at hi
      rw [hlen, List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, Nat.lt_add_one]), List.getElem_append_right (Nat.le_refl _)]
      simp only [Nat.sub_self, List.getElem_cons_zero] at hi ⊢
      exact hveq ▸ hi
    · rw [List.getD_eq_default _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)] at hi
      exact Bool.noConfusion hi
private lemma not_eval_anti (g : Gate) (hg : g.op = GateOp.not) {wa wb : List Bool}
    (hle : ∀ i, wa.getD i false = true → wb.getD i false = true) :
    g.op.eval (g.inputs.map fun j => wb.getD j false) = true →
      g.op.eval (g.inputs.map fun j => wa.getD j false) = true := by
  intro hv
  rw [hg] at hv ⊢
  cases hin : g.inputs with
  | nil => simp only [List.map_nil, List.headD_nil, GateOp.eval]; decide
  | cons idx _ =>
    simp only [hin, List.map_cons, List.headD_cons, GateOp.eval, Bool.not_eq_true'] at hv ⊢
    by_contra hwt
    have hwa : wa.getD idx false = true := by cases hq : wa.getD idx false; exact absurd hq hwt; rfl
    rw [hle idx hwa] at hv
    exact Bool.noConfusion hv
private lemma countP_split (gs : List Gate) :
    gs.countP isNot + gs.countP (fun q => !isNot q) = gs.length := by
  induction gs with
  | nil => exact rfl
  | cons g gs ih =>
    rw [List.countP_cons, List.countP_cons]
    cases isNot g <;> simp only [Bool.false_eq_true, Bool.not_false, Bool.not_true, ite_true, ite_false, List.length_cons] <;> omega
def nm2OK (T p0 p1 p2 p3 : Nat) : Bool :=
  Nat.blt p0 64 && Nat.blt p1 64 && Nat.blt p2 64 && Nat.blt p3 64 &&
  Nat.beq (Nat.land p0 p1) p0 && Nat.beq (Nat.land p1 p2) p1 && Nat.beq (Nat.land p2 p3) p2 &&
  T.testBit p0 && !(T.testBit p1) && T.testBit p2 && !(T.testBit p3)
theorem tooSmall_two_not {T Tp V p0 p1 p2 p3 : Nat} {E} (hTp : Nat.beq (plainOf T) Tp = true)
    (hnm : nm2OK T p0 p1 p2 p3 = true)
    (hB : baseOK Tp [0, 1, 2, 3, 4, 5] E = true)
    (hf : LowN true [0, 1, 2, 3, 4, 5] Tp (V - 2))
    {t : Nat} (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T) t) (hlt : t < V) : False := by
  classical
  have hTpEq : (if T.testBit 0 then T ^^^ full else T) = Tp := Nat.eq_of_beq_eq_true hTp
  have hB' : baseOK (if T.testBit 0 then T ^^^ full else T) [0, 1, 2, 3, 4, 5] E = true := hTpEq.symm ▸ hB
  simp only [nm2OK, Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at hnm
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp0, hp1⟩, hp2⟩, hp3⟩, h01'⟩, h12'⟩, h23'⟩, ht0⟩, ht1⟩, ht2⟩, ht3⟩ := hnm
  have h01 : p0 &&& p1 = p0 := Nat.eq_of_beq_eq_true h01'
  have h12 : p1 &&& p2 = p1 := Nat.eq_of_beq_eq_true h12'
  have h23 : p2 &&& p3 = p2 := Nat.eq_of_beq_eq_true h23'
  obtain ⟨C, legal, hs, correct⟩ := h
  change C.gates.length ≤ t at hs
  have twoNots : 2 ≤ C.gates.countP isNot := by
    by_contra hlt2
    have hle1 : C.gates.countP isNot ≤ 1 := by omega
    let x := fun p : Nat => List.ofFn fun i : Fin 6 => p.testBit i
    have eval_bit : ∀ (p : Nat) (hp : p < 64), C.eval (x p) = T.testBit p := by
      intro p hp
      rw [correct]; unfold fOf; have := ti_row ⟨p, hp⟩; simp only at this; rw [this]
    rcases Nat.eq_zero_or_pos (C.gates.countP isNot) with h0 | hpos
    · have hno : ∀ g ∈ C.gates, isNot g = false := fun g hg => Bool.eq_false_iff.mpr (List.countP_eq_zero.mp h0 g hg)
      have hw : (C.wires (x p1)).getD C.output false = true :=
        wires_mono C.gates (mono_ops C.gates legal hno) _ _ (by simp only [List.length_ofFn]) (le_inputs p0 p1 h01) C.output
          ((eval_bit p0 hp0).trans ht0 ▸ rfl)
      have hq0 : C.eval (x p1) = false := (eval_bit p1 hp1).trans ht1
      simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
    · have h1 : C.gates.countP isNot = 1 := by omega
      obtain ⟨pre, g, post, eqg, hgnot, hpre, hpost⟩ := foldl_split_not C.gates h1
      have lgpre : ∀ q ∈ pre, q.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ q.inputs.length ≤ 2 :=
        fun q hq => legal q (eqg ▸ List.mem_append_left _ hq)
      have lgpost : ∀ q ∈ post, q.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ q.inputs.length ≤ 2 :=
        fun q hq => legal q (eqg ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hq))
      have hgop : g.op = GateOp.not := by cases hgo : g.op <;> simp only [isNot, hgo] at hgnot <;> first | exact False.elim (Bool.false_ne_true hgnot) | rfl
      let stepW := fun (w : List Bool) (q : Gate) => w ++ [q.op.eval (q.inputs.map fun j => w.getD j false)]
      let preW := fun p : Nat => pre.foldl stepW (x p)
      let gval := fun p : Nat => g.op.eval (g.inputs.map fun j => (preW p).getD j false)
      have wsplit : ∀ p : Nat, C.wires (x p) = post.foldl stepW (preW p ++ [gval p]) := by
        intro p; unfold Circuit.wires; rw [eqg, List.foldl_append, List.foldl_cons]
      have hpre01 : ∀ i, (preW p0).getD i false = true → (preW p1).getD i false = true :=
        wires_mono pre (mono_ops pre lgpre hpre) (x p0) (x p1) rfl (le_inputs p0 p1 h01)
      have hpre12 : ∀ i, (preW p1).getD i false = true → (preW p2).getD i false = true :=
        wires_mono pre (mono_ops pre lgpre hpre) (x p1) (x p2) rfl (le_inputs p1 p2 h12)
      have hpre23 : ∀ i, (preW p2).getD i false = true → (preW p3).getD i false = true :=
        wires_mono pre (mono_ops pre lgpre hpre) (x p2) (x p3) rfl (le_inputs p2 p3 h23)
      have l01 : (preW p0).length = (preW p1).length := by
        dsimp only [preW, stepW]; rw [wires_len, wires_len]; simp only [x, List.length_ofFn]
      have l23 : (preW p2).length = (preW p3).length := by
        dsimp only [preW, stepW]; rw [wires_len, wires_len]; simp only [x, List.length_ofFn]
      cases hv1 : gval p1
      · have hv2 : gval p2 = false := by
          by_contra hv2t
          have h2t : gval p2 = true := by cases hq : gval p2; exact absurd (by simp only [hq]) hv2t; rfl
          have := not_eval_anti g hgop hpre12 h2t
          change gval p1 = true at this
          rw [hv1] at this; exact Bool.noConfusion this
        have hv3 : gval p3 = false := by
          by_contra hv3t
          have h3t : gval p3 = true := by cases hq : gval p3; exact absurd (by simp only [hq]) hv3t; rfl
          have := not_eval_anti g hgop hpre23 h3t
          change gval p2 = true at this
          rw [hv2] at this; exact Bool.noConfusion this
        have hstep23 := le_step_eq l23 hpre23 (hv2.trans hv3.symm)
        have hw : (C.wires (x p3)).getD C.output false = true := by
          rw [wsplit p3]
          apply wires_mono post (mono_ops post lgpost hpost) (preW p2 ++ [gval p2]) (preW p3 ++ [gval p3]) (by simp only [List.length_append, List.length_cons, List.length_nil, l23]) hstep23 C.output
          rw [← wsplit p2]; exact (eval_bit p2 hp2).trans ht2
        have hq0 : C.eval (x p3) = false := (eval_bit p3 hp3).trans ht3
        simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
      · have hv0 : gval p0 = true := not_eval_anti g hgop hpre01 hv1
        have hstep01 := le_step_eq l01 hpre01 (hv0.trans hv1.symm)
        have hw : (C.wires (x p1)).getD C.output false = true := by
          rw [wsplit p1]
          apply wires_mono post (mono_ops post lgpost hpost) (preW p0 ++ [gval p0]) (preW p1 ++ [gval p1]) (by simp only [List.length_append, List.length_cons, List.length_nil, l01]) hstep01 C.output
          rw [← wsplit p0]; exact (eval_bit p0 hp0).trans ht0
        have hq0 : C.eval (x p1) = false := (eval_bit p1 hp1).trans ht1
        simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
  have hsum := countP_split C.gates
  have lt : C.gates.countP (fun q => !isNot q) < V - 2 := by omega
  obtain ⟨k, hk, run⟩ := physical hB' true C legal (fun h => Bool.noConfusion h) (Or.inr rfl) correct
  exact excludes hB hf k (by omega) (hTpEq ▸ run)

def hintWord (base : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, w => Nat.mod w base :: hintWord base n (Nat.div w base)

def hintWords (base width : Nat) (words : List Nat) : List Nat :=
  words.flatMap (hintWord base width)

def w0 : Nat := 0x54545454

def w1 : Nat := 0x55770000

def w2 : Nat := 0x55ff0000

def w3 : Nat := 0xaaaaaaaa

def w4 : Nat := 0xf0f0f0f0

def w5 : Nat := 0xfc54fc54

def w6 : Nat := 0xfcfcfcfc

def w7 : Nat := 0xff00ff00

def w8 : Nat := 0xffaaffaa

def w9 : Nat := 0xffff0000

def w10 : Nat := 0xffffaa88

def w11 : Nat := 0xffffaaaa

def w12 : Nat := 0xf0f00000f0f0

def w13 : Nat := 0xfc540000fc54

def w14 : Nat := 0xfcfc0000fcfc

def w15 : Nat := 0xfcfc5474fcfc

def w16 : Nat := 0xfcfcfcfcfcfc

def w17 : Nat := 0xff000000ff00

def w18 : Nat := 0xffff00000000

def w19 : Nat := 0xffff0000aa00

def w20 : Nat := 0xffff0000aa88

def w21 : Nat := 0xffff0000aaaa

def w22 : Nat := 0x33003300000000

def w23 : Nat := 0x54005400540054

def w24 : Nat := 0x55000000550000

def w25 : Nat := 0x55005500000000

def w26 : Nat := 0x88cccc0088cccc

def w27 : Nat := 0xa800a800a800a8

def w28 : Nat := 0xa800a854fc54fc

def w29 : Nat := 0xa8fcfc00a8fcfc

def w30 : Nat := 0xaa000000aa0000

def w31 : Nat := 0xaa00aa00aa00aa

def w32 : Nat := 0xaaaaaa00aaaaaa

def w33 : Nat := 0xab000000ab0000

def w34 : Nat := 0xcc00cc00cc00cc

def w35 : Nat := 0xcccccc00cccccc

def w36 : Nat := 0xee00ee00ee00ee

def w37 : Nat := 0xfc00fc00fc00fc

def w38 : Nat := 0xfc00fcfcfcfcfc

def w39 : Nat := 0xfcfcfc00fcfcfc

def w40 : Nat := 0xfcfcfc54fcfcfc

def w41 : Nat := 0xff000000880000

def w42 : Nat := 0xff000000ff0000

def w43 : Nat := 0xff00ff00000000

def w44 : Nat := 0xff00ff00880088

def w45 : Nat := 0x2aa02aa02aa02aa

def w46 : Nat := 0x377037700000000

def w47 : Nat := 0x388038803880388

def w48 : Nat := 0x3ab000003ab0000

def w49 : Nat := 0x3ab03ab00000000

def w50 : Nat := 0x3ff000000000000

def w51 : Nat := 0x3ff000003ff0000

def w52 : Nat := 0x3ff03ff00000000

def w53 : Nat := 0x505000005050000

def w54 : Nat := 0xa0a0a0a0a0a0a0a

def w55 : Nat := 0xc0c0c0c0c0c0c0c

def w56 : Nat := 0x1133113300000000

def w57 : Nat := 0x11ff000000000000

def w58 : Nat := 0x11ff000011ff0000

def w59 : Nat := 0x11ff11ff00000000

def w60 : Nat := 0x1515000015150000

def w61 : Nat := 0x2222222222222222

def w62 : Nat := 0x3030303000000000

def w63 : Nat := 0x3030303030303030

def w64 : Nat := 0x3032303230323032

def w65 : Nat := 0x3133313330303030

def w66 : Nat := 0x3232323232323232

def w67 : Nat := 0x3300330033003300

def w68 : Nat := 0x3322332233223322

def w69 : Nat := 0x3333000033330000

def w70 : Nat := 0x3333333300000000

def w71 : Nat := 0x3377000000000000

def w72 : Nat := 0x3377000033770000

def w73 : Nat := 0x3377005500000000

def w74 : Nat := 0x3377337700000000

def w75 : Nat := 0x33aa33aa33aa33aa

def w76 : Nat := 0x33ff000033ff0000

def w77 : Nat := 0x33ff30f033ff30f0

def w78 : Nat := 0x3737000037370000

def w79 : Nat := 0x3f3f00003f3f0000

def w80 : Nat := 0x4040404040404040

def w81 : Nat := 0x4444000044440000

def w82 : Nat := 0x4444444444444444

def w83 : Nat := 0x4444cccc4444cccc

def w84 : Nat := 0x4488448844884488

def w85 : Nat := 0x44cc44cc44cc44cc

def w86 : Nat := 0x4c4c4c4c4c4c4c4c

def w87 : Nat := 0x5050000050500000

def w88 : Nat := 0x5050505050505050

def w89 : Nat := 0x5400540054005400

def w90 : Nat := 0x5454000054540000

def w91 : Nat := 0x5454545400000000

def w92 : Nat := 0x5454545454545454

def w93 : Nat := 0x54545454fcfcfcfc

def w94 : Nat := 0x5454fcfc5454fcfc

def w95 : Nat := 0x54fc000054fc0000

def w96 : Nat := 0x54fc54fc54fc54fc

def w97 : Nat := 0x54fcfcfc54fcfcfc

def w98 : Nat := 0x54fe54fe54fe54fe

def w99 : Nat := 0x54ff000054ff0000

def w100 : Nat := 0x5500550055005500

def w101 : Nat := 0x5500ff005500ff00

def w102 : Nat := 0x5544554455445544

def w103 : Nat := 0x5555000055550000

def w104 : Nat := 0x5555550055555500

def w105 : Nat := 0x5555555500000000

def w106 : Nat := 0x5555555555550000

def w107 : Nat := 0x5577000000000000

def w108 : Nat := 0x5577000055770000

def w109 : Nat := 0x5577003300000000

def w110 : Nat := 0x5577557700000000

def w111 : Nat := 0x5577557755770000

def w112 : Nat := 0x55aa000000000000

def w113 : Nat := 0x55aa000055aa0000

def w114 : Nat := 0x55aa55aa00000000

def w115 : Nat := 0x55aa55aa55aa55aa

def w116 : Nat := 0x55cc55cc55cc55cc

def w117 : Nat := 0x55fd000055fd0000

def w118 : Nat := 0x55fd55fd00000000

def w119 : Nat := 0x55ff000000000000

def w120 : Nat := 0x55ff000055ff0000

def w121 : Nat := 0x55ff50f055ff50f0

def w122 : Nat := 0x55ff55ff00000000

def w123 : Nat := 0x5700570057005700

def w124 : Nat := 0x5757000057570000

def w125 : Nat := 0x5757575700000000

def w126 : Nat := 0x57ff000057ff0000

def w127 : Nat := 0x57ff57ff00000000

def w128 : Nat := 0x5f5f00005f5f0000

def w129 : Nat := 0x7070707070707070

def w130 : Nat := 0x7777000000000000

def w131 : Nat := 0x7777000077770000

def w132 : Nat := 0x7777707077777070

def w133 : Nat := 0x7777777700000000

def w134 : Nat := 0x8844884488448844

def w135 : Nat := 0x8888888888888888

def w136 : Nat := 0x88888888fcfcfcfc

def w137 : Nat := 0x88888888ffff8888

def w138 : Nat := 0x8888cccc8888cccc

def w139 : Nat := 0x8888fcfc8888fcfc

def w140 : Nat := 0x88aa88aa88aa88aa

def w141 : Nat := 0x88cc88cc88cc88cc

def w142 : Nat := 0x8c8c8c8c8c8c8c8c

def w143 : Nat := 0xa0a0a0a0a0a0a0a0

def w144 : Nat := 0xa0a0f0f0a0a0f0f0

def w145 : Nat := 0xa5a5a0a0a5a5a0a0

def w146 : Nat := 0xa800a800a800a800

def w147 : Nat := 0xa800a800fcfcfcfc

def w148 : Nat := 0xa888a888fcfcfcfc

def w149 : Nat := 0xa888fcfcfcfcfcfc

def w150 : Nat := 0xa8a8a8a8a8a8a8a8

def w151 : Nat := 0xa8a8a8a8fcfcfcfc

def w152 : Nat := 0xa8a8fcfca8a8fcfc

def w153 : Nat := 0xa8fca8fca8fca8fc

def w154 : Nat := 0xaa000000aa000000

def w155 : Nat := 0xaa000000ffff0000

def w156 : Nat := 0xaa00aa00aa00aa00

def w157 : Nat := 0xaa00aa00ff00ff00

def w158 : Nat := 0xaa00aaaaaa00aaaa

def w159 : Nat := 0xaa00ff00aa00ff00

def w160 : Nat := 0xaa02aa02aa02aa02

def w161 : Nat := 0xaa550000aa000000

def w162 : Nat := 0xaa550000aa550000

def w163 : Nat := 0xaa55aa5500000000

def w164 : Nat := 0xaa55aa55aa00aa00

def w165 : Nat := 0xaa880000aa880000

def w166 : Nat := 0xaa880000ffff0000

def w167 : Nat := 0xaa88aa88aa88aa88

def w168 : Nat := 0xaa88aa88ffccffcc

def w169 : Nat := 0xaa88aa88ffffaa88

def w170 : Nat := 0xaa88ffccaa88ffcc

def w171 : Nat := 0xaa88ffffaa880000

def w172 : Nat := 0xaa88ffffaa88aa88

def w173 : Nat := 0xaaaa0000aaaa0000

def w174 : Nat := 0xaaaaaaaa00000000

def w175 : Nat := 0xaaaaaaaaaaaaaaaa

def w176 : Nat := 0xaaaafefeaaaafefe

def w177 : Nat := 0xaabb0000aabb0000

def w178 : Nat := 0xaabbaabb00000000

def w179 : Nat := 0xaafeaafeaafeaafe

def w180 : Nat := 0xaaff0000aaff0000

def w181 : Nat := 0xaaffaaaaaaffaaaa

def w182 : Nat := 0xaaffaaffaaaaaaaa

def w183 : Nat := 0xab000000ab000000

def w184 : Nat := 0xab00ab00ab00ab00

def w185 : Nat := 0xab030000ab030000

def w186 : Nat := 0xab770000a8000000

def w187 : Nat := 0xab770000aa000000

def w188 : Nat := 0xab77ab77a800a800

def w189 : Nat := 0xab77ab77aa00aa00

def w190 : Nat := 0xabab0000abab0000

def w191 : Nat := 0xabababab00000000

def w192 : Nat := 0xabff0000abff0000

def w193 : Nat := 0xabffabff00000000

def w194 : Nat := 0xaeaeaeaeaeaeaeae

def w195 : Nat := 0xb0b0b0b0b0b0b0b0

def w196 : Nat := 0xbb33bb33aa00aa00

def w197 : Nat := 0xbb770000aa000000

def w198 : Nat := 0xbb77aa55aa00aa00

def w199 : Nat := 0xbbaa0000bbaa0000

def w200 : Nat := 0xbbaabbaa00000000

def w201 : Nat := 0xbbaabbaabbaabbaa

def w202 : Nat := 0xbbbb0000bbbb0000

def w203 : Nat := 0xbbbbb0b0bbbbb0b0

def w204 : Nat := 0xbf00aa00bf00aa00

def w205 : Nat := 0xbf00bf00bf00bf00

def w206 : Nat := 0xbfbf0000bfbf0000

def w207 : Nat := 0xbfbfaaaabfbfaaaa

def w208 : Nat := 0xc0c0c0c0c0c0c0c0

def w209 : Nat := 0xc4c4c4c4c4c4c4c4

def w210 : Nat := 0xc8c8c8c8c8c8c8c8

def w211 : Nat := 0xcc00cc00cc00cc00

def w212 : Nat := 0xcc00cccccc00cccc

def w213 : Nat := 0xcc88cc88cc88cc88

def w214 : Nat := 0xcc88cc88ffaaffaa

def w215 : Nat := 0xcc88ffaacc88ffaa

def w216 : Nat := 0xcccc0000cccc0000

def w217 : Nat := 0xcccc0000ffff0000

def w218 : Nat := 0xcccccccc00000000

def w219 : Nat := 0xcccccccccccccccc

def w220 : Nat := 0xccccccccfcfcfcfc

def w221 : Nat := 0xccccfcfcccccfcfc

def w222 : Nat := 0xccccffff00000000

def w223 : Nat := 0xcceecceecceeccee

def w224 : Nat := 0xd500c000d500c000

def w225 : Nat := 0xd5d5c0c0d5d5c0c0

def w226 : Nat := 0xdd00dd00dd00dd00

def w227 : Nat := 0xddccddccddccddcc

def w228 : Nat := 0xddddccccddddcccc

def w229 : Nat := 0xddffddffcccccccc

def w230 : Nat := 0xeaeaeaeaeaeaeaea

def w231 : Nat := 0xee000000ffff0000

def w232 : Nat := 0xee00ee00ee00ee00

def w233 : Nat := 0xeecc0000eecc0000

def w234 : Nat := 0xeecceecc00000000

def w235 : Nat := 0xeecceecceecceecc

def w236 : Nat := 0xeeeeeeeeeeeeeeee

def w237 : Nat := 0xf0f00000f0f00000

def w238 : Nat := 0xf0f0f0f0f0f0f0f0

def w239 : Nat := 0xf0faf0faf0faf0fa

def w240 : Nat := 0xf0fcfcfcf0fcfcfc

def w241 : Nat := 0xf0fef0fef0fef0fe

def w242 : Nat := 0xf0fff0f0f0fff0f0

def w243 : Nat := 0xf1f3f1f3f0f0f0f0

def w244 : Nat := 0xf1fff1fff0f0f0f0

def w245 : Nat := 0xf2f2f2f2f2f2f2f2

def w246 : Nat := 0xf400f400f400f400

def w247 : Nat := 0xf4f40000f4f40000

def w248 : Nat := 0xf4f4f4f4f4f4f4f4

def w249 : Nat := 0xf5000000f5000000

def w250 : Nat := 0xf500f000f500f000

def w251 : Nat := 0xf500f500f500f500

def w252 : Nat := 0xf5f50000f5f50000

def w253 : Nat := 0xf5f5f0f0f5f5f0f0

def w254 : Nat := 0xf5f7f5f7f0f0f0f0

def w255 : Nat := 0xf5fff0f0f5fff0f0

def w256 : Nat := 0xf5fff5fff0f0f0f0

def w257 : Nat := 0xf8f8f8f8f8f8f8f8

def w258 : Nat := 0xf8f8fcfcf8f8fcfc

def w259 : Nat := 0xfafaf0f0fafaf0f0

def w260 : Nat := 0xfafafafafafafafa

def w261 : Nat := 0xfc000000fc000000

def w262 : Nat := 0xfc000000ffff0000

def w263 : Nat := 0xfc00fc00fc00fc00

def w264 : Nat := 0xfc00fcfcfc00fcfc

def w265 : Nat := 0xfc540000fc540000

def w266 : Nat := 0xfc54fc5400000000

def w267 : Nat := 0xfc54fc54a800a800

def w268 : Nat := 0xfc54fc54fc54fc54

def w269 : Nat := 0xfc77fc77fc54fc54

def w270 : Nat := 0xfc88fc88fc88fc88

def w271 : Nat := 0xfca8fca8fca8fca8

def w272 : Nat := 0xfcdcfcdcfcdcfcdc

def w273 : Nat := 0xfcfc0000fcfc0000

def w274 : Nat := 0xfcfc0000fcfcfcfc

def w275 : Nat := 0xfcfcfcfc00000000

def w276 : Nat := 0xfcfcfcfca8a8a8a8

def w277 : Nat := 0xfcfcfcfcfcfcfcfc

def w278 : Nat := 0xfcfefcfefcfefcfe

def w279 : Nat := 0xfd550000fd550000

def w280 : Nat := 0xfd55fd55a800a800

def w281 : Nat := 0xfdfffdfffcfcfcfc

def w282 : Nat := 0xfe54fe54aa00aa00

def w283 : Nat := 0xfe54fe54fe54fe54

def w284 : Nat := 0xfeaafeaafeaafeaa

def w285 : Nat := 0xfefefefeaaaaaaaa

def w286 : Nat := 0xff000000aa000000

def w287 : Nat := 0xff000000ff000000

def w288 : Nat := 0xff000000ff00ff00

def w289 : Nat := 0xff00aa00ff00aa00

def w290 : Nat := 0xff00f0f0ff00f0f0

def w291 : Nat := 0xff00ff0000000000

def w292 : Nat := 0xff00ff00aa00aa00

def w293 : Nat := 0xff00ff00ff000000

def w294 : Nat := 0xff00ff00ff00ff00

def w295 : Nat := 0xff220000ff220000

def w296 : Nat := 0xff22ff2200000000

def w297 : Nat := 0xff22ff22ff22ff22

def w298 : Nat := 0xff330000ff330000

def w299 : Nat := 0xff33f030ff33f030

def w300 : Nat := 0xff33ff33ff00ff00

def w301 : Nat := 0xff540000ff540000

def w302 : Nat := 0xff54ff54aa00aa00

def w303 : Nat := 0xff54ff54ab00ab00

def w304 : Nat := 0xff54ff54ff54ff54

def w305 : Nat := 0xff550000ff550000

def w306 : Nat := 0xff55ff00ff55ff00

def w307 : Nat := 0xff55ff5500000000

def w308 : Nat := 0xff55ff55aa00aa00

def w309 : Nat := 0xff570000ff570000

def w310 : Nat := 0xff57ff57a800a800

def w311 : Nat := 0xff57ff57aa00aa00

def w312 : Nat := 0xff57ff57aa02aa02

def w313 : Nat := 0xff770000fc000000

def w314 : Nat := 0xff770000ff000000

def w315 : Nat := 0xff77aa33aa00aa00

def w316 : Nat := 0xff77fc54ff77fc54

def w317 : Nat := 0xff77ff00aa00ff00

def w318 : Nat := 0xff77ff00ff00ff00

def w319 : Nat := 0xff77ff00ff77ff00

def w320 : Nat := 0xff77ff77aa00ff00

def w321 : Nat := 0xff77ff77fc00fc00

def w322 : Nat := 0xff77ff77fc54fc54

def w323 : Nat := 0xff77ff77ff00ff00

def w324 : Nat := 0xff77ff77ff54ff54

def w325 : Nat := 0xff88ff88ff88ff88

def w326 : Nat := 0xffa8ffa8ffa8ffa8

def w327 : Nat := 0xffaa0000ffaa0000

def w328 : Nat := 0xffaaaaaaffaaaaaa

def w329 : Nat := 0xffaaff00ffaaff00

def w330 : Nat := 0xffaaffaa00000000

def w331 : Nat := 0xffaaffaaffaaffaa

def w332 : Nat := 0xffcc0000ffcc0000

def w333 : Nat := 0xffccccccffcccccc

def w334 : Nat := 0xffccffcc00000000

def w335 : Nat := 0xffccffccaa88aa88

def w336 : Nat := 0xffccffccffccffcc

def w337 : Nat := 0xfff0f0f0fff0f0f0

def w338 : Nat := 0xffff000000000000

def w339 : Nat := 0xffff0000a8000000

def w340 : Nat := 0xffff0000a8a80000

def w341 : Nat := 0xffff0000aa000000

def w342 : Nat := 0xffff0000aa880000

def w343 : Nat := 0xffff0000aaaa0000

def w344 : Nat := 0xffff0000abab0000

def w345 : Nat := 0xffff0000fc000000

def w346 : Nat := 0xffff0000ffff0000

def w347 : Nat := 0xffff00aa00000000

def w348 : Nat := 0xffff00aaffff00aa

def w349 : Nat := 0xffff00ff00000000

def w350 : Nat := 0xffff03ab00000000

def w351 : Nat := 0xffffaa00aa00aa00

def w352 : Nat := 0xffffaa8800000000

def w353 : Nat := 0xffffaa88aa88aa88

def w354 : Nat := 0xffffaa88ffffaa88

def w355 : Nat := 0xffffaaaa00000000

def w356 : Nat := 0xffffaaaaffffaaaa

def w357 : Nat := 0xfffff0f0fffff0f0

def w358 : Nat := 0xfffffc00fc00fc00

def w359 : Nat := 0xfffffc54fffffc54

def w360 : Nat := 0xffffff00ffffff00

def w361 : Nat := 0xffffffff00000000

def w362 : Nat := 0xffffffff0000fc54

def w363 : Nat := 0xffffffff0000fcfc

def w364 : Nat := 0xffffffff0000ff00

def w365 : Nat := 0xffffffff00aa00aa

def w366 : Nat := 0xffffffff54545454

def w367 : Nat := 0xffffffffa800a800

def w368 : Nat := 0xffffffffa8a8a8a8

def w369 : Nat := 0xffffffffaa00aa00

def w370 : Nat := 0xffffffffaa88aa88

def w371 : Nat := 0xffffffffaaaaaaaa

def w372 : Nat := 0xfffffffff0f0f0f0

def w373 : Nat := 0xfffffffffc00fc00

def w374 : Nat := 0xfffffffffc54fc54

def w375 : Nat := 0xffffffffff00ff00

def w376 : Nat := 0xffffffffffff0000

def n8_T : Nat := 0xcacacacacacacaca
def n8_R : List Nat := [0,1,2]
def n8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_B : baseOK n8_T n8_R n8_E = true := by decide +kernel
def n8_Z : List SliceD := []
theorem n8_Z_ok : ∀ s ∈ n8_Z, SliceProp true n8_R n8_T s := by simp [n8_Z]
def n8_C : List (Nat × List (Nat × Nat × Nat)) := []
def n8_t : Tabs := (n8_C.map (mkCut true n8_Z),[],[],[1,3,6,7],[0,2,4,5])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_tp : TabsP true n8_R n8_T n8_t :=
  mkTabsP (cutsGood n8_Z_ok (by decide +kernel)) (by decide +kernel)
def n8_PM : List Nat := [2,8,64,0x80]
def n8_QM : List Nat := [1,4,16,32]
def n8_C16 := toC16 n8_t.cuts
def n8_K16 := toC16 (n8_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_cfg : DagCfg true n8_R n8_T n8_E n8_t 0 0 15 4 4 16 0x1111 0xffff n8_PM n8_QM n8_C16 n8_K16 := mkDagCfg n8_B n8_tp (by decide +kernel)
def n8_d2_0 : List (List Nat) := [[w175,w219,w238]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_l2_0 : LevelN true n8_T 2 n8_d2_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n8_cfg (LevelN_nil true n8_T 1) rfl rfl (by decide +kernel)
def n8_d2 : List (List Nat) := n8_d2_0
theorem n8_l2 : LevelN true n8_T 2 n8_d2 := n8_l2_0
def n8_x2 := toC16 n8_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_len2 : 1 = n8_d2.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_L : LowN true n8_R n8_T 3 :=
  lowSearch n8_B n8_l2 (by decide +kernel)

def n9_T : Nat := 0xcaaacaaacaaacaaa
def n9_R : List Nat := [0,1,2,3]
def n9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,12,14),(2,9,13),(3,5,13)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_B : baseOK n9_T n9_R n9_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_s0 : SliceProp true n9_R n9_T (0xf0f0,3,[0,1,3],false) :=
  mkSlice (w := 4) n9_B n8_B n8_L (by decide +kernel)
def n9_Z : List SliceD := [(0xf0f0,3,[0,1,3],false)]
theorem n9_Z_ok : ∀ s ∈ n9_Z, SliceProp true n9_R n9_T s := by
  simp only [n9_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n9_s0
def n9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n9_t : Tabs := (n9_C.map (mkCut true n9_Z),[],[],[1,3,5,7,9,11,14,15],[0,2,4,6,8,10,12,13])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_tp : TabsP true n9_R n9_T n9_t :=
  mkTabsP (cutsGood n9_Z_ok (by decide +kernel)) (by decide +kernel)
def n9_PM : List Nat := [2,8,32,0x80,0x200,0x800,0x4000,0x8000]
def n9_QM : List Nat := [1,4,16,64,0x100,0x400,0x1000,0x2000]
def n9_C16 := toC16 n9_t.cuts
def n9_K16 := toC16 (n9_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_cfg : DagCfg true n9_R n9_T n9_E n9_t 1 1 255 8 8 256 0x101010101010101 0xffffffffffffffff n9_PM n9_QM n9_C16 n9_K16 := mkDagCfg n9_B n9_tp (by decide +kernel)
def n9_d3_0 : List (List Nat) := [[w175,w219,w238,w294]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_l3_0 : LevelN true n9_T 3 n9_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 [0]) n9_cfg (LevelN_nil true n9_T 2) rfl rfl (by decide +kernel)
def n9_d3 : List (List Nat) := n9_d3_0
theorem n9_l3 : LevelN true n9_T 3 n9_d3 := n9_l3_0
def n9_x3 := toC16 n9_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_len3 : 1 = n9_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_L : LowN true n9_R n9_T 4 :=
  lowSearch n9_B n9_l3 (by decide +kernel)

def n14_T : Nat := 0xf0eef0eef0eef0ee
def n14_R : List Nat := [0,1,2,3]
def n14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_B : baseOK n14_T n14_R n14_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_s0 : SliceProp true n14_R n14_T (0x5555,3,[1,2,3],false) :=
  mkSlice (w := 0) n14_B n8_B n8_L (by decide +kernel)
def n14_Z : List SliceD := [(0x5555,3,[1,2,3],false)]
theorem n14_Z_ok : ∀ s ∈ n14_Z, SliceProp true n14_R n14_T s := by
  simp only [n14_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n14_s0
def n14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n14_t : Tabs := (n14_C.map (mkCut true n14_Z),[],[],[1,2,3,5,6,7,12,13,14,15],[0,4,8,9,10,11])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_tp : TabsP true n14_R n14_T n14_t :=
  mkTabsP (cutsGood n14_Z_ok (by decide +kernel)) (by decide +kernel)
def n14_PM : List Nat := [2,4,8,32,64,0x80,0x1000,0x2000,0x4000,0x8000]
def n14_QM : List Nat := [1,16,0x100,0x200,0x400,0x800]
def n14_C16 := toC16 n14_t.cuts
def n14_K16 := toC16 (n14_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_cfg : DagCfg true n14_R n14_T n14_E n14_t 1 1 63 10 6 64 0x41041041041041 0xfffffffffffffff n14_PM n14_QM n14_C16 n14_K16 := mkDagCfg n14_B n14_tp (by decide +kernel)
def n14_d3_0 : List (List Nat) := [[w175,w219,w238,w294]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_l3_0 : LevelN true n14_T 3 n14_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 [0]) n14_cfg (LevelN_nil true n14_T 2) rfl rfl (by decide +kernel)
def n14_d3 : List (List Nat) := n14_d3_0
theorem n14_l3 : LevelN true n14_T 3 n14_d3 := n14_l3_0
def n14_x3 := toC16 n14_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_len3 : 1 = n14_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_L : LowN true n14_R n14_T 4 :=
  lowSearch n14_B n14_l3 (by decide +kernel)

def n15_T : Nat := 0xf0eeeeeef0eeeeee
def n15_R : List Nat := [0,1,2,3,4]
def n15_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,24,28),(3,17,25),(4,9,25)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_B : baseOK n15_T n15_R n15_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_s0 : SliceProp true n15_R n15_T (0x55555555,4,[1,2,3,4],false) :=
  mkSlice (w := 0) n15_B n9_B n9_L (by decide +kernel)
def n15_Z : List SliceD := [(0x55555555,4,[1,2,3,4],false)]
theorem n15_Z_ok : ∀ s ∈ n15_Z, SliceProp true n15_R n15_T s := by
  simp only [n15_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n15_s0
def n15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,2,3)])]
def n15_t : Tabs := (n15_C.map (mkCut true n15_Z),[],[],[1,2,5,6,9,10,11,13,14,17,18,19,21,22,28,29],[0,4,8,12,16,20,24,25,26,27])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_tp : TabsP true n15_R n15_T n15_t :=
  mkTabsP (cutsGood n15_Z_ok (by decide +kernel)) (by decide +kernel)
def n15_PM : List Nat := [2,4,32,64,0x200,0x400,0x800,0x2000,0x4000,0x20000,0x40000,0x80000,0x200000,0x400000,0x10000000,0x20000000]
def n15_QM : List Nat := [1,16,0x100,0x1000,0x10000,0x100000,0x1000000,0x2000000,0x4000000,0x8000000]
def n15_C16 := toC16 n15_t.cuts
def n15_K16 := toC16 (n15_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_cfg : DagCfg true n15_R n15_T n15_E n15_t 2 2 1023 16 10 1024 0x40100401004010040100401004010040100401 0xffffffffffffffffffffffffffffffffffffffff n15_PM n15_QM n15_C16 n15_K16 := mkDagCfg n15_B n15_tp (by decide +kernel)
def n15_d4_0 : List (List Nat) := [[w175,w219,w238,w294,w346]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_l4_0 : LevelN true n15_T 4 n15_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 [2]) n15_cfg (LevelN_nil true n15_T 3) rfl rfl (by decide +kernel)
def n15_d4 : List (List Nat) := n15_d4_0
theorem n15_l4 : LevelN true n15_T 4 n15_d4 := n15_l4_0
def n15_x4 := toC16 n15_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_len4 : 1 = n15_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_L : LowN true n15_R n15_T 5 :=
  lowSearch n15_B n15_l4 (by decide +kernel)

def n25_T : Nat := 0xaee0aee0aee0aee
def n25_R : List Nat := [0,1,2,3]
def n25_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,9,13),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_B : baseOK n25_T n25_R n25_E = true := by decide +kernel
def n25_Z : List SliceD := []
theorem n25_Z_ok : ∀ s ∈ n25_Z, SliceProp true n25_R n25_T s := by simp [n25_Z]
def n25_C : List (Nat × List (Nat × Nat × Nat)) := []
def n25_t : Tabs := (n25_C.map (mkCut true n25_Z),[],[],[1,2,3,5,6,7,9,11],[0,4,8,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_tp : TabsP true n25_R n25_T n25_t :=
  mkTabsP (cutsGood n25_Z_ok (by decide +kernel)) (by decide +kernel)
def n25_PM : List Nat := [2,4,8,32,64,0x80,0x200,0x800]
def n25_QM : List Nat := [1,16,0x100,0x400,0x1000,0x2000,0x4000,0x8000]
def n25_C16 := toC16 n25_t.cuts
def n25_K16 := toC16 (n25_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_cfg : DagCfg true n25_R n25_T n25_E n25_t 0 0 255 8 8 256 0x101010101010101 0xffffffffffffffff n25_PM n25_QM n25_C16 n25_K16 := mkDagCfg n25_B n25_tp (by decide +kernel)
def n25_d3_0 : List (List Nat) := [[w175,w219,w238,w294]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_l3_0 : LevelN true n25_T 3 n25_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n25_cfg (LevelN_nil true n25_T 2) rfl rfl (by decide +kernel)
def n25_d3 : List (List Nat) := n25_d3_0
theorem n25_l3 : LevelN true n25_T 3 n25_d3 := n25_l3_0
def n25_x3 := toC16 n25_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_len3 : 1 = n25_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_L : LowN true n25_R n25_T 4 :=
  lowSearch n25_B n25_l3 (by decide +kernel)

def n26_T : Nat := 0xaee0eee0aee0eee
def n26_R : List Nat := [0,1,2,3,4]
def n26_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,9,13),(3,5,13),(4,10,26)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_B : baseOK n26_T n26_R n26_E = true := by decide +kernel
def n26_Z : List SliceD := []
theorem n26_Z_ok : ∀ s ∈ n26_Z, SliceProp true n26_R n26_T s := by simp [n26_Z]
def n26_C : List (Nat × List (Nat × Nat × Nat)) := []
def n26_t : Tabs := (n26_C.map (mkCut true n26_Z),[],[],[1,2,3,5,6,7,9,10,11,17,18,21,22,23,25,27],[0,4,8,12,13,14,15,16,20,24,26,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_tp : TabsP true n26_R n26_T n26_t :=
  mkTabsP (cutsGood n26_Z_ok (by decide +kernel)) (by decide +kernel)
def n26_PM : List Nat := [2,4,8,32,64,0x80,0x200,0x400,0x800,0x20000,0x40000,0x200000,0x400000,0x800000,0x2000000,0x8000000]
def n26_QM : List Nat := [1,16,0x100,0x1000,0x2000,0x4000,0x8000,0x10000,0x100000,0x1000000,0x4000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n26_C16 := toC16 n26_t.cuts
def n26_K16 := toC16 (n26_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_cfg : DagCfg true n26_R n26_T n26_E n26_t 0 0 32767 16 15 32768 0x200040008001000200040008001000200040008001000200040008001 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n26_PM n26_QM n26_C16 n26_K16 := mkDagCfg n26_B n26_tp (by decide +kernel)
def n26_d4_0 : List (List Nat) := [[w175,w219,w238,w294,w346]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_l4_0 : LevelN true n26_T 4 n26_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n26_cfg (LevelN_nil true n26_T 3) rfl rfl (by decide +kernel)
def n26_d4 : List (List Nat) := n26_d4_0
theorem n26_l4 : LevelN true n26_T 4 n26_d4 := n26_l4_0
def n26_x4 := toC16 n26_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_len4 : 1 = n26_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_L : LowN true n26_R n26_T 5 :=
  lowSearch n26_B n26_l4 (by decide +kernel)

def n27_T : Nat := 0x4000400040004000
def n27_R : List Nat := [0,1,2,3]
def n27_E : List (Nat × Nat × Nat) := [(0,14,15),(1,12,14),(2,10,14),(3,6,14)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_B : baseOK n27_T n27_R n27_E = true := by decide +kernel
theorem n27_L : LowN true n27_R n27_T 3 := lowCount n27_B (by decide)

def n28_T : Nat := 0xb8b8b8b8b8b8b8b8
def n28_R : List Nat := [0,1,2]
def n28_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_B : baseOK n28_T n28_R n28_E = true := by decide +kernel
def n28_Z : List SliceD := []
theorem n28_Z_ok : ∀ s ∈ n28_Z, SliceProp true n28_R n28_T s := by simp [n28_Z]
def n28_C : List (Nat × List (Nat × Nat × Nat)) := []
def n28_t : Tabs := (n28_C.map (mkCut true n28_Z),[],[],[3,4,5,7],[0,1,2,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_tp : TabsP true n28_R n28_T n28_t :=
  mkTabsP (cutsGood n28_Z_ok (by decide +kernel)) (by decide +kernel)
def n28_PM : List Nat := [8,16,32,0x80]
def n28_QM : List Nat := [1,2,4,64]
def n28_C16 := toC16 n28_t.cuts
def n28_K16 := toC16 (n28_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_cfg : DagCfg true n28_R n28_T n28_E n28_t 0 0 15 4 4 16 0x1111 0xffff n28_PM n28_QM n28_C16 n28_K16 := mkDagCfg n28_B n28_tp (by decide +kernel)
def n28_d2_0 : List (List Nat) := [[w175,w219,w238]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_l2_0 : LevelN true n28_T 2 n28_d2_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n28_cfg (LevelN_nil true n28_T 1) rfl rfl (by decide +kernel)
def n28_d2 : List (List Nat) := n28_d2_0
theorem n28_l2 : LevelN true n28_T 2 n28_d2 := n28_l2_0
def n28_x2 := toC16 n28_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_len2 : 1 = n28_d2.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_L : LowN true n28_R n28_T 3 :=
  lowSearch n28_B n28_l2 (by decide +kernel)

def n30_T : Nat := 0xb080b080b080b080
def n30_R : List Nat := [0,1,2,3]
def n30_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,4,12)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_B : baseOK n30_T n30_R n30_E = true := by decide +kernel
def n30_Z : List SliceD := []
theorem n30_Z_ok : ∀ s ∈ n30_Z, SliceProp true n30_R n30_T s := by simp [n30_Z]
def n30_C : List (Nat × List (Nat × Nat × Nat)) := []
def n30_t : Tabs := (n30_C.map (mkCut true n30_Z),[],[],[7,12,13,15],[0,1,2,3,4,5,6,8,9,10,11,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_tp : TabsP true n30_R n30_T n30_t :=
  mkTabsP (cutsGood n30_Z_ok (by decide +kernel)) (by decide +kernel)
def n30_PM : List Nat := [0x80,0x1000,0x2000,0x8000]
def n30_QM : List Nat := [1,2,4,8,16,32,64,0x100,0x200,0x400,0x800,0x4000]
def n30_C16 := toC16 n30_t.cuts
def n30_K16 := toC16 (n30_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_cfg : DagCfg true n30_R n30_T n30_E n30_t 0 0 4095 4 12 4096 0x1001001001 0xffffffffffff n30_PM n30_QM n30_C16 n30_K16 := mkDagCfg n30_B n30_tp (by decide +kernel)
def n30_d3_0 : List (List Nat) := [[w175,w219,w238,w294]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_l3_0 : LevelN true n30_T 3 n30_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n30_cfg (LevelN_nil true n30_T 2) rfl rfl (by decide +kernel)
def n30_d3 : List (List Nat) := n30_d3_0
theorem n30_l3 : LevelN true n30_T 3 n30_d3 := n30_l3_0
def n30_x3 := toC16 n30_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_len3 : 1 = n30_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_L : LowN true n30_R n30_T 4 :=
  lowSearch n30_B n30_l3 (by decide +kernel)

def n33_T : Nat := 0x5c5c5c5c5c5c5c5c
def n33_R : List Nat := [0,1,2]
def n33_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_B : baseOK n33_T n33_R n33_E = true := by decide +kernel
def n33_Z : List SliceD := []
theorem n33_Z_ok : ∀ s ∈ n33_Z, SliceProp true n33_R n33_T s := by simp [n33_Z]
def n33_C : List (Nat × List (Nat × Nat × Nat)) := []
def n33_t : Tabs := (n33_C.map (mkCut true n33_Z),[],[],[2,3,4,6],[0,1,5,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_tp : TabsP true n33_R n33_T n33_t :=
  mkTabsP (cutsGood n33_Z_ok (by decide +kernel)) (by decide +kernel)
def n33_PM : List Nat := [4,8,16,64]
def n33_QM : List Nat := [1,2,32,0x80]
def n33_C16 := toC16 n33_t.cuts
def n33_K16 := toC16 (n33_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_cfg : DagCfg true n33_R n33_T n33_E n33_t 0 0 15 4 4 16 0x1111 0xffff n33_PM n33_QM n33_C16 n33_K16 := mkDagCfg n33_B n33_tp (by decide +kernel)
def n33_d2_0 : List (List Nat) := [[w175,w219,w238]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_l2_0 : LevelN true n33_T 2 n33_d2_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n33_cfg (LevelN_nil true n33_T 1) rfl rfl (by decide +kernel)
def n33_d2 : List (List Nat) := n33_d2_0
theorem n33_l2 : LevelN true n33_T 2 n33_d2 := n33_l2_0
def n33_x2 := toC16 n33_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_len2 : 1 = n33_d2.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_L : LowN true n33_R n33_T 3 :=
  lowSearch n33_B n33_l2 (by decide +kernel)

def n34_T : Nat := 0x5c4c5c4c5c4c5c4c
def n34_R : List Nat := [0,1,2,3]
def n34_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,3,7),(3,4,12)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_B : baseOK n34_T n34_R n34_E = true := by decide +kernel
def n34_Z : List SliceD := []
theorem n34_Z_ok : ∀ s ∈ n34_Z, SliceProp true n34_R n34_T s := by simp [n34_Z]
def n34_C : List (Nat × List (Nat × Nat × Nat)) := []
def n34_t : Tabs := (n34_C.map (mkCut true n34_Z),[],[],[2,3,6,10,11,12,14],[0,1,4,5,7,8,9,13,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_tp : TabsP true n34_R n34_T n34_t :=
  mkTabsP (cutsGood n34_Z_ok (by decide +kernel)) (by decide +kernel)
def n34_PM : List Nat := [4,8,64,0x400,0x800,0x1000,0x4000]
def n34_QM : List Nat := [1,2,16,32,0x80,0x100,0x200,0x2000,0x8000]
def n34_C16 := toC16 n34_t.cuts
def n34_K16 := toC16 (n34_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_cfg : DagCfg true n34_R n34_T n34_E n34_t 0 0 511 7 9 512 0x40201008040201 0x7fffffffffffffff n34_PM n34_QM n34_C16 n34_K16 := mkDagCfg n34_B n34_tp (by decide +kernel)
def n34_d3_0 : List (List Nat) := [[w175,w219,w238,w294]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_l3_0 : LevelN true n34_T 3 n34_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n34_cfg (LevelN_nil true n34_T 2) rfl rfl (by decide +kernel)
def n34_d3 : List (List Nat) := n34_d3_0
theorem n34_l3 : LevelN true n34_T 3 n34_d3 := n34_l3_0
def n34_x3 := toC16 n34_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_len3 : 1 = n34_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_L : LowN true n34_R n34_T 4 :=
  lowSearch n34_B n34_l3 (by decide +kernel)

def n35_T : Nat := 0x504c504c504c504c
def n35_R : List Nat := [0,1,2,3]
def n35_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,3,7),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_B : baseOK n35_T n35_R n35_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_s0 : SliceProp true n35_R n35_T (0x5555,3,[1,2,3],false) :=
  mkSlice (w := 0) n35_B n8_B n8_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_s1 : SliceProp true n35_R n35_T (0xcccc,3,[0,2,3],true) :=
  mkSlice (w := 2) n35_B n28_B n28_L (by decide +kernel)
def n35_Z : List SliceD := [(0x5555,3,[1,2,3],false),(0xcccc,3,[0,2,3],true)]
theorem n35_Z_ok : ∀ s ∈ n35_Z, SliceProp true n35_R n35_T s := by
  simp only [n35_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n35_s0
  · exact n35_s1
def n35_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def n35_t : Tabs := (n35_C.map (mkCut true n35_Z),[],[[]],[2,3,6,12,14],[0,1,4,5,7,8,9,10,11,13,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_tp : TabsP true n35_R n35_T n35_t :=
  mkTabsP (cutsGood n35_Z_ok (by decide +kernel)) (by decide +kernel)
def n35_PM : List Nat := [4,8,64,0x1000,0x4000]
def n35_QM : List Nat := [1,2,16,32,0x80,0x100,0x200,0x400,0x800,0x2000,0x8000]
def n35_C16 := toC16 n35_t.cuts
def n35_K16 := toC16 (n35_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_cfg : DagCfg true n35_R n35_T n35_E n35_t 2 2 2047 5 11 2048 0x100200400801 0x7fffffffffffff n35_PM n35_QM n35_C16 n35_K16 := mkDagCfg n35_B n35_tp (by decide +kernel)
def n35_d3_0 : List (List Nat) := [[w88,w219,w238,w294],[w34,w175,w238,w294]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_l3_0 : LevelN true n35_T 3 n35_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n35_cfg (LevelN_nil true n35_T 2) rfl rfl (by decide +kernel)
def n35_d3 : List (List Nat) := n35_d3_0
theorem n35_l3 : LevelN true n35_T 3 n35_d3 := n35_l3_0
def n35_x3 := toC16 n35_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_len3 : 2 = n35_d3.length := by decide +kernel
def n35_d4_0 : List (List Nat) := [[w175,w219,w238,w294]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_l4_0 : LevelN true n35_T 4 n35_d4_0 :=
  levelStep_fast (nl := 2) (nx := n35_x3) (hintWords 4 32 [0xd8]) n35_cfg n35_l3 n35_len3 rfl (by decide +kernel)
def n35_d4 : List (List Nat) := n35_d4_0
theorem n35_l4 : LevelN true n35_T 4 n35_d4 := n35_l4_0
def n35_x4 := toC16 n35_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_len4 : 1 = n35_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_L : LowN true n35_R n35_T 5 :=
  lowSearch n35_B n35_l4 (by decide +kernel)

def n37_T : Nat := 0x50cc50cc50cc50cc
def n37_R : List Nat := [0,1,2,3]
def n37_E : List (Nat × Nat × Nat) := [(0,12,13),(1,0,2),(2,8,12),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_B : baseOK n37_T n37_R n37_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_s0 : SliceProp true n37_R n37_T (0x5555,3,[1,2,3],false) :=
  mkSlice (w := 0) n37_B n8_B n8_L (by decide +kernel)
def n37_Z : List SliceD := [(0x5555,3,[1,2,3],false)]
theorem n37_Z_ok : ∀ s ∈ n37_Z, SliceProp true n37_R n37_T s := by
  simp only [n37_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n37_s0
def n37_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n37_t : Tabs := (n37_C.map (mkCut true n37_Z),[],[],[2,3,6,7,12,14],[0,1,4,5,8,9,10,11,13,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_tp : TabsP true n37_R n37_T n37_t :=
  mkTabsP (cutsGood n37_Z_ok (by decide +kernel)) (by decide +kernel)
def n37_PM : List Nat := [4,8,64,0x80,0x1000,0x4000]
def n37_QM : List Nat := [1,2,16,32,0x100,0x200,0x400,0x800,0x2000,0x8000]
def n37_C16 := toC16 n37_t.cuts
def n37_K16 := toC16 (n37_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_cfg : DagCfg true n37_R n37_T n37_E n37_t 1 1 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n37_PM n37_QM n37_C16 n37_K16 := mkDagCfg n37_B n37_tp (by decide +kernel)
def n37_d3_0 : List (List Nat) := [[w175,w219,w238,w294]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l3_0 : LevelN true n37_T 3 n37_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 [0]) n37_cfg (LevelN_nil true n37_T 2) rfl rfl (by decide +kernel)
def n37_d3 : List (List Nat) := n37_d3_0
theorem n37_l3 : LevelN true n37_T 3 n37_d3 := n37_l3_0
def n37_x3 := toC16 n37_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_len3 : 1 = n37_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_L : LowN true n37_R n37_T 4 :=
  lowSearch n37_B n37_l3 (by decide +kernel)

def n38_T : Nat := 0x50cc4ccc50cc4ccc
def n38_R : List Nat := [0,1,2,3,4]
def n38_E : List (Nat × Nat × Nat) := [(0,14,15),(1,0,2),(2,11,15),(3,7,15),(4,10,26)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_B : baseOK n38_T n38_R n38_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_s0 : SliceProp true n38_R n38_T (0x55555555,4,[1,2,3,4],false) :=
  mkSlice (w := 0) n38_B n9_B n9_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_s1 : SliceProp true n38_R n38_T (0x33333333,3,[0,2,3,4],false) :=
  mkSlice (w := 0) n38_B n27_B n27_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_s2 : SliceProp true n38_R n38_T (0xcccccccc,4,[0,2,3,4],true) :=
  mkSlice (w := 2) n38_B n30_B n30_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_s3 : SliceProp true n38_R n38_T (0xf0f0f0f0,4,[0,1,3,4],false) :=
  mkSlice (w := 4) n38_B n34_B n34_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_s4 : SliceProp true n38_R n38_T (0xff00ff00,5,[0,1,2,4],false) :=
  mkSlice (w := 8) n38_B n35_B n35_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_s5 : SliceProp true n38_R n38_T (0xffff0000,4,[0,1,2,3],false) :=
  mkSlice (w := 16) n38_B n37_B n37_L (by decide +kernel)
def n38_Z : List SliceD := [(0x55555555,4,[1,2,3,4],false),(0x33333333,3,[0,2,3,4],false),(0xcccccccc,4,[0,2,3,4],true),(0xf0f0f0f0,4,[0,1,3,4],false),(0xff00ff00,5,[0,1,2,4],false),(0xffff0000,4,[0,1,2,3],false)]
theorem n38_Z_ok : ∀ s ∈ n38_Z, SliceProp true n38_R n38_T s := by
  simp only [n38_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact n38_s0
  · exact n38_s1
  · exact n38_s2
  · exact n38_s3
  · exact n38_s4
  · exact n38_s5
def n38_C : List (Nat × List (Nat × Nat × Nat)) := [(4,[(0,0,1)]),(4,[(3,0,1)]),(4,[(0,0,2)]),(4,[(3,0,2)]),(4,[]),(0,[]),(2,[]),(1,[]),(3,[]),(5,[(3,0,2)]),(5,[])]
def n38_t : Tabs := (n38_C.map (mkCut true n38_Z),[],[[]],[2,3,6,7,10,11,14,18,19,22,23,28,30],[0,1,4,5,8,9,12,15,16,17,20,21,24,26,27,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_tp : TabsP true n38_R n38_T n38_t :=
  mkTabsP (cutsGood n38_Z_ok (by decide +kernel)) (by decide +kernel)
def n38_PM : List Nat := [4,8,64,0x80,0x400,0x800,0x4000,0x40000,0x80000,0x400000,0x800000,0x10000000,0x40000000]
def n38_QM : List Nat := [1,2,16,32,0x100,0x200,0x1000,0x8000,0x10000,0x20000,0x100000,0x200000,0x1000000,0x4000000,0x8000000,0x80000000]
def n38_C16 := toC16 n38_t.cuts
def n38_K16 := toC16 (n38_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_cfg : DagCfg true n38_R n38_T n38_E n38_t 11 11 65535 13 16 65536 0x1000100010001000100010001000100010001000100010001 0xffffffffffffffffffffffffffffffffffffffffffffffffffff n38_PM n38_QM n38_C16 n38_K16 := mkDagCfg n38_B n38_tp (by decide +kernel)
def n38_d4_0 : List (List Nat) := [[w129,w219,w238,w294,w346],[w195,w219,w238,w294,w346],[w143,w219,w237,w294,w346],[w88,w208,w219,w294,w346],[w79,w175,w219,w238,w294]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_l4_0 : LevelN true n38_T 4 n38_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 16 [9]) n38_cfg (LevelN_nil true n38_T 3) rfl rfl (by decide +kernel)
def n38_d4 : List (List Nat) := n38_d4_0
theorem n38_l4 : LevelN true n38_T 4 n38_d4 := n38_l4_0
def n38_x4 := toC16 n38_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_len4 : 5 = n38_d4.length := by decide +kernel
def n38_d5_0 : List (List Nat) := [[w135,w219,w238,w294,w346],[w82,w175,w219,w238,w294,w346],[w82,w219,w238,w294,w346],[w143,w219,w238,w294,w346],[w88,w175,w219,w238,w294,w346],[w88,w219,w238,w294,w346],[w103,w175,w219,w238,w294,w346],[w175,w208,w219,w238,w294,w346],[w175,w216,w219,w238,w294,w346],[w175,w219,w237,w238,w294,w346]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_l5_0 : LevelN true n38_T 5 n38_d5_0 :=
  levelStep_fast (nl := 5) (nx := n38_x4) (hintWords 16 16 [0x1c7055000000b515,0xd225522357511111,0x98338e3325775228,0xdfae7533]) n38_cfg n38_l4 n38_len4 rfl (by decide +kernel)
def n38_d5 : List (List Nat) := n38_d5_0
theorem n38_l5 : LevelN true n38_T 5 n38_d5 := n38_l5_0
def n38_x5 := toC16 n38_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_len5 : 10 = n38_d5.length := by decide +kernel
def n38_d6_0 : List (List Nat) := [[w175,w219,w238,w294,w346]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_l6_0 : LevelN true n38_T 6 n38_d6_0 :=
  levelStep_fast (nl := 10) (nx := n38_x5) (hintWords 32 12 [0x83ca8715ac29965,0x34a255148421084,0x210ca34c84210c8,0x210844291421084,0x84]) n38_cfg n38_l5 n38_len5 rfl (by decide +kernel)
def n38_d6 : List (List Nat) := n38_d6_0
theorem n38_l6 : LevelN true n38_T 6 n38_d6 := n38_l6_0
def n38_x6 := toC16 n38_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_len6 : 1 = n38_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_L : LowN true n38_R n38_T 7 :=
  lowSearch n38_B n38_l6 (by decide +kernel)

def n40_T : Nat := 0x9898989898989898
def n40_R : List Nat := [0,1,2]
def n40_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_B : baseOK n40_T n40_R n40_E = true := by decide +kernel
def n40_Z : List SliceD := []
theorem n40_Z_ok : ∀ s ∈ n40_Z, SliceProp true n40_R n40_T s := by simp [n40_Z]
def n40_C : List (Nat × List (Nat × Nat × Nat)) := []
def n40_t : Tabs := (n40_C.map (mkCut true n40_Z),[],[[],[0]],[3,4,7],[0,1,2,5,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_tp : TabsP true n40_R n40_T n40_t :=
  mkTabsP (cutsGood n40_Z_ok (by decide +kernel)) (by decide +kernel)
def n40_PM : List Nat := [8,16,0x80]
def n40_QM : List Nat := [1,2,4,32,64]
def n40_C16 := toC16 n40_t.cuts
def n40_K16 := toC16 (n40_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_cfg : DagCfg true n40_R n40_T n40_E n40_t 0 0 31 3 5 32 0x421 0x7fff n40_PM n40_QM n40_C16 n40_K16 := mkDagCfg n40_B n40_tp (by decide +kernel)
def n40_d1_0 : List (List Nat) := [[w66,w175]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l1_0 : LevelN true n40_T 1 n40_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n40_cfg (LevelN_nil true n40_T 0) rfl rfl (by decide +kernel)
def n40_d1 : List (List Nat) := n40_d1_0
theorem n40_l1 : LevelN true n40_T 1 n40_d1 := n40_l1_0
def n40_x1 := toC16 n40_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_len1 : 1 = n40_d1.length := by decide +kernel
def n40_d2_0 : List (List Nat) := [[w175,w219,w260],[w63,w175,w219]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l2_0 : LevelN true n40_T 2 n40_d2_0 :=
  levelStep_fast (nl := 1) (nx := n40_x1) (hintWords 2 64 [0]) n40_cfg n40_l1 n40_len1 rfl (by decide +kernel)
def n40_d2 : List (List Nat) := n40_d2_0
theorem n40_l2 : LevelN true n40_T 2 n40_d2 := n40_l2_0
def n40_x2 := toC16 n40_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_len2 : 2 = n40_d2.length := by decide +kernel
def n40_d3_0 : List (List Nat) := [[w175,w219,w238]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l3_0 : LevelN true n40_T 3 n40_d3_0 :=
  levelStep_fast (nl := 2) (nx := n40_x2) (hintWords 4 32 [0x6c]) n40_cfg n40_l2 n40_len2 rfl (by decide +kernel)
def n40_d3 : List (List Nat) := n40_d3_0
theorem n40_l3 : LevelN true n40_T 3 n40_d3 := n40_l3_0
def n40_x3 := toC16 n40_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_len3 : 1 = n40_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_L : LowN true n40_R n40_T 4 :=
  lowSearch n40_B n40_l3 (by decide +kernel)

def n41_T : Nat := 0x9090909090909090
def n41_R : List Nat := [0,1,2]
def n41_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_B : baseOK n41_T n41_R n41_E = true := by decide +kernel
def n41_Z : List SliceD := []
theorem n41_Z_ok : ∀ s ∈ n41_Z, SliceProp true n41_R n41_T s := by simp [n41_Z]
def n41_C : List (Nat × List (Nat × Nat × Nat)) := []
def n41_t : Tabs := (n41_C.map (mkCut true n41_Z),[],[[],[0]],[4,7],[0,1,2,3,5,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_tp : TabsP true n41_R n41_T n41_t :=
  mkTabsP (cutsGood n41_Z_ok (by decide +kernel)) (by decide +kernel)
def n41_PM : List Nat := [16,0x80]
def n41_QM : List Nat := [1,2,4,8,32,64]
def n41_C16 := toC16 n41_t.cuts
def n41_K16 := toC16 (n41_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_cfg : DagCfg true n41_R n41_T n41_E n41_t 0 0 63 2 6 64 65 0xfff n41_PM n41_QM n41_C16 n41_K16 := mkDagCfg n41_B n41_tp (by decide +kernel)
def n41_d1_0 : List (List Nat) := [[w63,w143]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l1_0 : LevelN true n41_T 1 n41_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n41_cfg (LevelN_nil true n41_T 0) rfl rfl (by decide +kernel)
def n41_d1 : List (List Nat) := n41_d1_0
theorem n41_l1 : LevelN true n41_T 1 n41_d1 := n41_l1_0
def n41_x1 := toC16 n41_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_len1 : 1 = n41_d1.length := by decide +kernel
def n41_d2_0 : List (List Nat) := [[w143,w219,w238],[w63,w175,w238]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l2_0 : LevelN true n41_T 2 n41_d2_0 :=
  levelStep_fast (nl := 1) (nx := n41_x1) (hintWords 2 64 [0]) n41_cfg n41_l1 n41_len1 rfl (by decide +kernel)
def n41_d2 : List (List Nat) := n41_d2_0
theorem n41_l2 : LevelN true n41_T 2 n41_d2 := n41_l2_0
def n41_x2 := toC16 n41_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_len2 : 2 = n41_d2.length := by decide +kernel
def n41_d3_0 : List (List Nat) := [[w175,w219,w238]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l3_0 : LevelN true n41_T 3 n41_d3_0 :=
  levelStep_fast (nl := 2) (nx := n41_x2) (hintWords 4 32 [0x6c]) n41_cfg n41_l2 n41_len2 rfl (by decide +kernel)
def n41_d3 : List (List Nat) := n41_d3_0
theorem n41_l3 : LevelN true n41_T 3 n41_d3 := n41_l3_0
def n41_x3 := toC16 n41_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_len3 : 1 = n41_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_L : LowN true n41_R n41_T 4 :=
  lowSearch n41_B n41_l3 (by decide +kernel)

def n42_T : Nat := 0x9080908090809080
def n42_R : List Nat := [0,1,2,3]
def n42_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,4,12)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_B : baseOK n42_T n42_R n42_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_s0 : SliceProp true n42_R n42_T (0xf0f0,4,[0,1,3],false) :=
  mkSlice (w := 4) n42_B n40_B n40_L (by decide +kernel)
def n42_Z : List SliceD := [(0xf0f0,4,[0,1,3],false)]
theorem n42_Z_ok : ∀ s ∈ n42_Z, SliceProp true n42_R n42_T s := by
  simp only [n42_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n42_s0
def n42_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,2)]),(0,[(3,0,2)]),(0,[(1,1,2)]),(0,[(3,1,2)])]
def n42_t : Tabs := (n42_C.map (mkCut true n42_Z),[],[],[7,12,15],[0,1,2,3,4,5,6,8,9,10,11,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_tp : TabsP true n42_R n42_T n42_t :=
  mkTabsP (cutsGood n42_Z_ok (by decide +kernel)) (by decide +kernel)
def n42_PM : List Nat := [0x80,0x1000,0x8000]
def n42_QM : List Nat := [1,2,4,8,16,32,64,0x100,0x200,0x400,0x800,0x2000,0x4000]
def n42_C16 := toC16 n42_t.cuts
def n42_K16 := toC16 (n42_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_cfg : DagCfg true n42_R n42_T n42_E n42_t 5 5 8191 3 13 8192 0x4002001 0x7fffffffff n42_PM n42_QM n42_C16 n42_K16 := mkDagCfg n42_B n42_tp (by decide +kernel)
def n42_d4_0 : List (List Nat) := [[w175,w219,w238,w294]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_l4_0 : LevelN true n42_T 4 n42_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x8c0440]) n42_cfg (LevelN_nil true n42_T 3) rfl rfl (by decide +kernel)
def n42_d4 : List (List Nat) := n42_d4_0
theorem n42_l4 : LevelN true n42_T 4 n42_d4 := n42_l4_0
def n42_x4 := toC16 n42_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_len4 : 1 = n42_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_L : LowN true n42_R n42_T 5 :=
  lowSearch n42_B n42_l4 (by decide +kernel)

def n45_T : Nat := 0x5858585858585858
def n45_R : List Nat := [0,1,2]
def n45_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_B : baseOK n45_T n45_R n45_E = true := by decide +kernel
def n45_Z : List SliceD := []
theorem n45_Z_ok : ∀ s ∈ n45_Z, SliceProp true n45_R n45_T s := by simp [n45_Z]
def n45_C : List (Nat × List (Nat × Nat × Nat)) := []
def n45_t : Tabs := (n45_C.map (mkCut true n45_Z),[],[[]],[3,4,6],[0,1,2,5,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_tp : TabsP true n45_R n45_T n45_t :=
  mkTabsP (cutsGood n45_Z_ok (by decide +kernel)) (by decide +kernel)
def n45_PM : List Nat := [8,16,64]
def n45_QM : List Nat := [1,2,4,32,0x80]
def n45_C16 := toC16 n45_t.cuts
def n45_K16 := toC16 (n45_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_cfg : DagCfg true n45_R n45_T n45_E n45_t 0 0 31 3 5 32 0x421 0x7fff n45_PM n45_QM n45_C16 n45_K16 := mkDagCfg n45_B n45_tp (by decide +kernel)
def n45_d1_0 : List (List Nat) := [[w175,w245],[w150,w238]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_l1_0 : LevelN true n45_T 1 n45_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n45_cfg (LevelN_nil true n45_T 0) rfl rfl (by decide +kernel)
def n45_d1 : List (List Nat) := n45_d1_0
theorem n45_l1 : LevelN true n45_T 1 n45_d1 := n45_l1_0
def n45_x1 := toC16 n45_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_len1 : 2 = n45_d1.length := by decide +kernel
def n45_d2_0 : List (List Nat) := [[w135,w175,w238],[w61,w175,w238],[w175,w238,w277],[w55,w175,w238]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_l2_0 : LevelN true n45_T 2 n45_d2_0 :=
  levelStep_fast (nl := 2) (nx := n45_x1) (hintWords 2 64 [2]) n45_cfg n45_l1 n45_len1 rfl (by decide +kernel)
def n45_d2 : List (List Nat) := n45_d2_0
theorem n45_l2 : LevelN true n45_T 2 n45_d2 := n45_l2_0
def n45_x2 := toC16 n45_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_len2 : 4 = n45_d2.length := by decide +kernel
def n45_d3_0 : List (List Nat) := [[w175,w219,w238]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_l3_0 : LevelN true n45_T 3 n45_d3_0 :=
  levelStep_fast (nl := 4) (nx := n45_x2) (hintWords 4 32 [0xe4]) n45_cfg n45_l2 n45_len2 rfl (by decide +kernel)
def n45_d3 : List (List Nat) := n45_d3_0
theorem n45_l3 : LevelN true n45_T 3 n45_d3 := n45_l3_0
def n45_x3 := toC16 n45_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_len3 : 1 = n45_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_L : LowN true n45_R n45_T 4 :=
  lowSearch n45_B n45_l3 (by decide +kernel)

def n46_T : Nat := 0x584c584c584c584c
def n46_R : List Nat := [0,1,2,3]
def n46_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,3,7),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_B : baseOK n46_T n46_R n46_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_s0 : SliceProp true n46_R n46_T (0x5555,3,[1,2,3],false) :=
  mkSlice (w := 0) n46_B n8_B n8_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_s1 : SliceProp true n46_R n46_T (0xcccc,4,[0,2,3],true) :=
  mkSlice (w := 2) n46_B n40_B n40_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_s2 : SliceProp true n46_R n46_T (0xff00,4,[0,1,2],false) :=
  mkSlice (w := 8) n46_B n45_B n45_L (by decide +kernel)
def n46_Z : List SliceD := [(0x5555,3,[1,2,3],false),(0xcccc,4,[0,2,3],true),(0xff00,4,[0,1,2],false)]
theorem n46_Z_ok : ∀ s ∈ n46_Z, SliceProp true n46_R n46_T s := by
  simp only [n46_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl
  · exact n46_s0
  · exact n46_s1
  · exact n46_s2
def n46_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[(1,0,2)]),(1,[(3,0,2)]),(1,[]),(0,[]),(2,[])]
def n46_t : Tabs := (n46_C.map (mkCut true n46_Z),[],[[]],[2,3,6,11,12,14],[0,1,4,5,7,8,9,10,13,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_tp : TabsP true n46_R n46_T n46_t :=
  mkTabsP (cutsGood n46_Z_ok (by decide +kernel)) (by decide +kernel)
def n46_PM : List Nat := [4,8,64,0x800,0x1000,0x4000]
def n46_QM : List Nat := [1,2,16,32,0x80,0x100,0x200,0x400,0x2000,0x8000]
def n46_C16 := toC16 n46_t.cuts
def n46_K16 := toC16 (n46_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_cfg : DagCfg true n46_R n46_T n46_E n46_t 5 5 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n46_PM n46_QM n46_C16 n46_K16 := mkDagCfg n46_B n46_tp (by decide +kernel)
def n46_d3_0 : List (List Nat) := [[w88,w100,w219,w238],[w100,w141,w175,w238]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_l3_0 : LevelN true n46_T 3 n46_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n46_cfg (LevelN_nil true n46_T 2) rfl rfl (by decide +kernel)
def n46_d3 : List (List Nat) := n46_d3_0
theorem n46_l3 : LevelN true n46_T 3 n46_d3 := n46_l3_0
def n46_x3 := toC16 n46_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_len3 : 2 = n46_d3.length := by decide +kernel
def n46_d4_0 : List (List Nat) := [[w175,w219,w238,w260,w294],[w88,w175,w219,w238,w294],[w100,w175,w219,w238]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_l4_0 : LevelN true n46_T 4 n46_d4_0 :=
  levelStep_fast (nl := 2) (nx := n46_x3) (hintWords 8 21 [0x564e225]) n46_cfg n46_l3 n46_len3 rfl (by decide +kernel)
def n46_d4 : List (List Nat) := n46_d4_0
theorem n46_l4 : LevelN true n46_T 4 n46_d4 := n46_l4_0
def n46_x4 := toC16 n46_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_len4 : 3 = n46_d4.length := by decide +kernel
def n46_d5_0 : List (List Nat) := [[w175,w219,w238,w294]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_l5_0 : LevelN true n46_T 5 n46_d5_0 :=
  levelStep_fast (nl := 3) (nx := n46_x4) (hintWords 8 21 [0x24924bc924ceb492,0x4922]) n46_cfg n46_l4 n46_len4 rfl (by decide +kernel)
def n46_d5 : List (List Nat) := n46_d5_0
theorem n46_l5 : LevelN true n46_T 5 n46_d5 := n46_l5_0
def n46_x5 := toC16 n46_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_len5 : 1 = n46_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_L : LowN true n46_R n46_T 6 :=
  lowSearch n46_B n46_l5 (by decide +kernel)

def n47_T : Nat := 0x58cc58cc58cc58cc
def n47_R : List Nat := [0,1,2,3]
def n47_E : List (Nat × Nat × Nat) := [(0,10,11),(1,0,2),(2,8,12),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_B : baseOK n47_T n47_R n47_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_s0 : SliceProp true n47_R n47_T (0x5555,3,[1,2,3],false) :=
  mkSlice (w := 0) n47_B n8_B n8_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_s1 : SliceProp true n47_R n47_T (0xcccc,4,[0,2,3],true) :=
  mkSlice (w := 2) n47_B n41_B n41_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_s2 : SliceProp true n47_R n47_T (0xf0f0,3,[0,1,3],false) :=
  mkSlice (w := 4) n47_B n33_B n33_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_s3 : SliceProp true n47_R n47_T (0xff00,4,[0,1,2],false) :=
  mkSlice (w := 8) n47_B n45_B n45_L (by decide +kernel)
def n47_Z : List SliceD := [(0x5555,3,[1,2,3],false),(0xcccc,4,[0,2,3],true),(0xf0f0,3,[0,1,3],false),(0xff00,4,[0,1,2],false)]
theorem n47_Z_ok : ∀ s ∈ n47_Z, SliceProp true n47_R n47_T s := by
  simp only [n47_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n47_s0
  · exact n47_s1
  · exact n47_s2
  · exact n47_s3
def n47_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(2,[]),(3,[])]
def n47_t : Tabs := (n47_C.map (mkCut true n47_Z),[],[[]],[2,3,6,7,11,12,14],[0,1,4,5,8,9,10,13,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_tp : TabsP true n47_R n47_T n47_t :=
  mkTabsP (cutsGood n47_Z_ok (by decide +kernel)) (by decide +kernel)
def n47_PM : List Nat := [4,8,64,0x80,0x800,0x1000,0x4000]
def n47_QM : List Nat := [1,2,16,32,0x100,0x200,0x400,0x2000,0x8000]
def n47_C16 := toC16 n47_t.cuts
def n47_K16 := toC16 (n47_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_cfg : DagCfg true n47_R n47_T n47_E n47_t 4 4 511 7 9 512 0x40201008040201 0x7fffffffffffffff n47_PM n47_QM n47_C16 n47_K16 := mkDagCfg n47_B n47_tp (by decide +kernel)
def n47_d4_0 : List (List Nat) := [[w88,w175,w219,w238,w294]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_l4_0 : LevelN true n47_T 4 n47_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 [1]) n47_cfg (LevelN_nil true n47_T 3) rfl rfl (by decide +kernel)
def n47_d4 : List (List Nat) := n47_d4_0
theorem n47_l4 : LevelN true n47_T 4 n47_d4 := n47_l4_0
def n47_x4 := toC16 n47_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_len4 : 1 = n47_d4.length := by decide +kernel
def n47_d5_0 : List (List Nat) := [[w175,w219,w238,w294]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_l5_0 : LevelN true n47_T 5 n47_d5_0 :=
  levelStep_fast (nl := 1) (nx := n47_x4) (hintWords 8 21 [0x1b6db851000,0xdb6d8]) n47_cfg n47_l4 n47_len4 rfl (by decide +kernel)
def n47_d5 : List (List Nat) := n47_d5_0
theorem n47_l5 : LevelN true n47_T 5 n47_d5 := n47_l5_0
def n47_x5 := toC16 n47_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_len5 : 1 = n47_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_L : LowN true n47_R n47_T 6 :=
  lowSearch n47_B n47_l5 (by decide +kernel)

def n48_T : Nat := 0x58cc4ccc58cc4ccc
def n48_R : List Nat := [0,1,2,3,4]
def n48_E : List (Nat × Nat × Nat) := [(0,14,15),(1,0,2),(2,11,15),(3,7,15),(4,10,26)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_B : baseOK n48_T n48_R n48_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_s0 : SliceProp true n48_R n48_T (0x55555555,4,[1,2,3,4],false) :=
  mkSlice (w := 0) n48_B n9_B n9_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_s1 : SliceProp true n48_R n48_T (0x33333333,3,[0,2,3,4],false) :=
  mkSlice (w := 0) n48_B n27_B n27_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_s2 : SliceProp true n48_R n48_T (0xcccccccc,5,[0,2,3,4],true) :=
  mkSlice (w := 2) n48_B n42_B n42_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_s3 : SliceProp true n48_R n48_T (0xf0f0f0f0,4,[0,1,3,4],false) :=
  mkSlice (w := 4) n48_B n34_B n34_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_s4 : SliceProp true n48_R n48_T (0xff00ff00,6,[0,1,2,4],false) :=
  mkSlice (w := 8) n48_B n46_B n46_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_s5 : SliceProp true n48_R n48_T (0xffff0000,6,[0,1,2,3],false) :=
  mkSlice (w := 16) n48_B n47_B n47_L (by decide +kernel)
def n48_Z : List SliceD := [(0x55555555,4,[1,2,3,4],false),(0x33333333,3,[0,2,3,4],false),(0xcccccccc,5,[0,2,3,4],true),(0xf0f0f0f0,4,[0,1,3,4],false),(0xff00ff00,6,[0,1,2,4],false),(0xffff0000,6,[0,1,2,3],false)]
theorem n48_Z_ok : ∀ s ∈ n48_Z, SliceProp true n48_R n48_T s := by
  simp only [n48_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact n48_s0
  · exact n48_s1
  · exact n48_s2
  · exact n48_s3
  · exact n48_s4
  · exact n48_s5
def n48_C : List (Nat × List (Nat × Nat × Nat)) := [(4,[(0,0,1)]),(4,[(3,0,1)]),(4,[]),(4,[(1,0,3)]),(4,[(3,0,3)]),(4,[(1,0,1)]),(4,[(2,0,1)]),(4,[(0,0,2)]),(4,[(1,0,2)]),(4,[(2,0,2)]),(4,[(3,0,2)]),(4,[(0,1,2)]),(4,[(1,1,2)]),(4,[(2,1,2)]),(4,[(3,1,2)]),(2,[]),(0,[]),(3,[]),(4,[(3,1,2),(2,0,4)]),(5,[(0,0,1)]),(5,[]),(4,[(0,0,1),(2,3,4)]),(2,[(3,0,3)]),(5,[(3,0,1),(0,0,1)]),(4,[(3,0,1),(0,0,1)]),(5,[(2,0,1)]),(2,[(1,0,3)]),(4,[(0,0,1),(3,0,3)]),(4,[(3,0,3),(3,0,1)]),(4,[(3,0,3),(0,0,1)]),(4,[(0,0,1),(1,3,4)]),(4,[(3,1,2),(1,0,4)]),(5,[(3,0,1)]),(1,[]),(4,[(1,1,2),(3,0,4)]),(4,[(3,0,1),(1,0,3)]),(4,[(3,0,1),(3,0,3)]),(5,[(0,0,2)]),(4,[(0,0,2),(2,3,4)]),(5,[(2,0,2)]),(5,[(3,0,2),(2,0,2)]),(4,[(0,0,2),(3,0,3)]),(4,[(3,0,3),(3,0,2)]),(4,[(3,0,3),(0,0,2)]),(5,[(1,0,2)]),(5,[(2,0,2),(2,3,4)]),(0,[(0,2,3)]),(4,[(2,0,2),(2,3,4)]),(5,[(3,0,2)]),(4,[(3,0,2),(3,0,3)]),(4,[(2,0,1),(2,2,4)]),(5,[(1,0,1)]),(5,[(0,1,2)]),(4,[(0,1,2),(1,3,4)]),(4,[(0,1,2),(2,3,4)]),(2,[(3,1,3)]),(5,[(2,1,2)])]
def n48_t : Tabs := (n48_C.map (mkCut true n48_Z),[],[[]],[2,3,6,7,10,11,14,18,19,22,23,27,28,30],[0,1,4,5,8,9,12,15,16,17,20,21,24,25,26,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_tp : TabsP true n48_R n48_T n48_t :=
  mkTabsP (cutsGood n48_Z_ok (by decide +kernel)) (by decide +kernel)
def n48_PM : List Nat := [4,8,64,0x80,0x400,0x800,0x4000,0x40000,0x80000,0x400000,0x800000,0x8000000,0x10000000,0x40000000]
def n48_QM : List Nat := [1,2,16,32,0x100,0x200,0x1000,0x8000,0x10000,0x20000,0x100000,0x200000,0x1000000,0x2000000,0x4000000,0x80000000]
def n48_C16 := toC16 n48_t.cuts
def n48_K16 := toC16 (n48_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_cfg : DagCfg true n48_R n48_T n48_E n48_t 57 57 65535 14 16 65536 0x10001000100010001000100010001000100010001000100010001 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffff n48_PM n48_QM n48_C16 n48_K16 := mkDagCfg n48_B n48_tp (by decide +kernel)
def n48_d2_0 : List (List Nat) := [[w88,w219,w224]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_l2_0 : LevelN true n48_T 2 n48_d2_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n48_cfg (LevelN_nil true n48_T 1) rfl rfl (by decide +kernel)
def n48_d2 : List (List Nat) := n48_d2_0
theorem n48_l2 : LevelN true n48_T 2 n48_d2 := n48_l2_0
def n48_x2 := toC16 n48_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_len2 : 1 = n48_d2.length := by decide +kernel
def n48_d3_0 : List (List Nat) := [[w103,w205,w219,w238],[w103,w145,w219,w294],[w88,w103,w219,w250],[w88,w219,w225,w294],[w175,w219,w224,w238],[w175,w204,w219,w238]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_l3_0 : LevelN true n48_T 3 n48_d3_0 :=
  levelStep_fast (nl := 1) (nx := n48_x2) (hintWords 64 10 [0xe79]) n48_cfg n48_l2 n48_len2 rfl (by decide +kernel)
def n48_d3 : List (List Nat) := n48_d3_0
theorem n48_l3 : LevelN true n48_T 3 n48_d3 := n48_l3_0
def n48_x3 := toC16 n48_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_len3 : 6 = n48_d3.length := by decide +kernel
def n48_d4_0 : List (List Nat) := [[w103,w129,w219,w238,w294],[w88,w131,w219,w238,w294],[w129,w131,w219,w238,w294],[w175,w205,w219,w238,w346],[w175,w206,w219,w238,w294],[w80,w103,w219,w238,w294],[w195,w219,w260,w294,w346],[w103,w195,w219,w238,w294],[w82,w128,w219,w238,w294],[w82,w219,w238,w251,w346],[w82,w219,w238,w252,w294],[w82,w103,w138,w238,w294]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_l4_0 : LevelN true n48_T 4 n48_d4_0 :=
  levelStep_fast (nl := 6) (nx := n48_x3) (hintWords 64 10 [0x39539]) n48_cfg n48_l3 n48_len3 rfl (by decide +kernel)
def n48_d4_1 : List (List Nat) := [[w82,w219,w238,w246,w346],[w82,w219,w238,w247,w294],[w86,w103,w219,w238,w294],[w87,w103,w143,w219,w294],[w53,w103,w143,w219,w294],[w78,w175,w219,w238,w294],[w175,w219,w238,w249,w251],[w103,w142,w219,w238,w294],[w88,w103,w219,w253,w294],[w88,w103,w144,w219,w294],[w88,w103,w208,w219,w294],[w55,w88,w103,w219,w294]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_l4_1 : LevelN true n48_T 4 n48_d4_1 :=
  levelStep_fast (nl := 6) (nx := n48_x3) (hintWords 64 10 [0xf3beafbbaa14]) n48_cfg n48_l3 n48_len3 rfl (by decide +kernel)
def n48_d4_2 : List (List Nat) := [[w103,w175,w219,w238,w250],[w175,w219,w225,w238,w294],[w60,w175,w219,w238,w294],[w103,w194,w219,w238,w294],[w175,w207,w219,w238,w294]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_l4_2 : LevelN true n48_T 4 n48_d4_2 :=
  levelStep_fast (nl := 6) (nx := n48_x3) (hintWords 64 10 [0x3ef7c53b]) n48_cfg n48_l3 n48_len3 rfl (by decide +kernel)
def n48_d4 : List (List Nat) := (n48_d4_0 ++ (n48_d4_1 ++ n48_d4_2))
theorem n48_l4 : LevelN true n48_T 4 n48_d4 := (LevelN_append n48_l4_0 (LevelN_append n48_l4_1 n48_l4_2))
def n48_x4 := toC16 n48_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_len4 : 29 = n48_d4.length := by decide +kernel
def n48_d5_0 : List (List Nat) := [[w129,w175,w219,w238,w294,w346],[w131,w175,w219,w238,w294],[w82,w135,w238,w294,w346],[w135,w219,w238,w260,w294,w346],[w88,w135,w219,w238,w294,w346],[w103,w135,w219,w238,w294],[w135,w219,w238,w257,w294,w346],[w129,w135,w219,w238,w294,w346],[w131,w135,w219,w238,w294],[w80,w175,w219,w238,w294,w346],[w175,w195,w219,w238,w294,w346],[w82,w143,w219,w238,w294,w346]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_l5_0 : LevelN true n48_T 5 n48_d5_0 :=
  levelStep_fast (nl := 29) (nx := n48_x4) (hintWords 128 9 [0x152a54984064dc92,0x254a952ae8816,0x1a32e8c183060817,0x1d3a75c903840d9b,0x162054a9e26ec81d,0x147808a952a55d90,0x1050407e7df3d]) n48_cfg n48_l4 n48_len4 rfl (by decide +kernel)
def n48_d5_1 : List (List Nat) := [[w82,w219,w238,w260,w294,w346],[w54,w82,w219,w238,w294,w346],[w82,w88,w219,w238,w294,w346],[w82,w103,w175,w219,w238,w294],[w82,w103,w219,w238,w294],[w82,w219,w238,w248,w294,w346],[w82,w195,w219,w238,w294,w346],[w86,w175,w219,w238,w294,w346],[w128,w175,w219,w238,w294],[w103,w143,w219,w238,w294],[w103,w175,w219,w238,w260,w294],[w175,w208,w219,w260,w294,w346]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_l5_1 : LevelN true n48_T 5 n48_d5_1 :=
  levelStep_fast (nl := 29) (nx := n48_x4) (hintWords 128 9 [0x21450d0420284fbf,0x1c80f8e902850823,0x18a912244910b1c,0x26080e3900285046,0x104e993264d04826,0x2b544239052a64c8,0x2a20ad5ab]) n48_cfg n48_l4 n48_len4 rfl (by decide +kernel)
def n48_d5_2 : List (List Nat) := [[w175,w210,w219,w238,w294,w346],[w175,w209,w219,w238,w294,w346],[w175,w219,w238,w251,w346],[w175,w219,w238,w252,w294],[w142,w175,w219,w238,w294,w346],[w88,w103,w175,w219,w238,w294],[w88,w103,w219,w238,w294],[w88,w175,w208,w219,w294,w346],[w55,w88,w175,w219,w294,w346],[w81,w103,w175,w219,w238,w294],[w103,w138,w175,w219,w238,w294],[w87,w103,w175,w219,w238,w294]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_l5_2 : LevelN true n48_T 5 n48_d5_2 :=
  levelStep_fast (nl := 29) (nx := n48_x4) (hintWords 128 9 [0x1084408019451080,0x1112416892044810,0x322421905b2d6ad,0x2100bd7af5ebd784,0x2a564263e285084c,0x3163427b1633a6aa,0x4428749a067427b2,0x242c]) n48_cfg n48_l4 n48_len4 rfl (by decide +kernel)
def n48_d5_3 : List (List Nat) := [[w103,w175,w219,w238,w253,w294],[w53,w103,w175,w219,w238,w294],[w103,w144,w175,w219,w238,w294],[w103,w175,w208,w219,w238,w294],[w55,w103,w175,w219,w238,w294],[w175,w219,w230,w238,w294,w346],[w79,w175,w208,w219,w238,w294],[w79,w175,w219,w238,w294],[w175,w194,w219,w238,w294,w346]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_l5_3 : LevelN true n48_T 5 n48_d5_3 :=
  levelStep_fast (nl := 29) (nx := n48_x4) (hintWords 128 9 [0x145725804a2515cd,0x5021527be214e94e,0x376ed9b53aad6994,0x546cd9b36]) n48_cfg n48_l4 n48_len4 rfl (by decide +kernel)
def n48_d5 : List (List Nat) := ((n48_d5_0 ++ n48_d5_1) ++ (n48_d5_2 ++ n48_d5_3))
theorem n48_l5 : LevelN true n48_T 5 n48_d5 := (LevelN_append (LevelN_append n48_l5_0 n48_l5_1) (LevelN_append n48_l5_2 n48_l5_3))
def n48_x5 := toC16 n48_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_len5 : 45 = n48_d5.length := by decide +kernel
def n48_d6_0 : List (List Nat) := [[w135,w175,w219,w238,w294,w346],[w135,w219,w238,w294,w346],[w82,w175,w219,w238,w294,w346],[w82,w219,w238,w294,w346],[w143,w175,w219,w238,w294,w346],[w175,w219,w238,w260,w294,w346],[w54,w175,w219,w238,w294,w346],[w88,w175,w219,w238,w294,w346],[w103,w175,w219,w238,w294],[w175,w208,w219,w238,w294,w346],[w55,w175,w219,w238,w294,w346]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_l6_0 : LevelN true n48_T 6 n48_d6_0 :=
  levelStep_fast (nl := 45) (nx := n48_x5) (hintWords 128 9 [0x7240890024030f,0x102850a132600102,0x10763c80f1e3dd13,0x13260000000f483c,0x1f13204c993,0x8041f9002ec780,0x13264c9800000000,0x78f1e3e093,0x13264c980,0x993264c000,0x1184008051e00000,0x1428800820406191,0x45883c78f763c820,0x20408008102063c6,0x102040c94121020,0x1032d0ca4201d8f,0xf40810200204081,0x204004081023c78f,0x2002040810205020,0x102040810281020,0x7144260f1e40490,0x102850a254a1c102,0x7204089088426a5,0x250e1e7252095287,0x112044845781c3a5,0x5123427ac102088a,0x21020410123c88f,0x10102161428b0402,0x912208521e3c807,0x144e9e9892008102,0x1021188544e40a14,0x2712248271224890,0x551e3e10822244a7,0x1428c05020428390,0xa1444811211deb0,0xa1566c576159830,0x5b2c5ad03285050a,0x40810204bf7aedc,0x4e21264162cf8804,0x40810204af5884f,0x40810216c25b004,0x10c4402040810204,0x60682c5d8a03c7c2,0x34160810b1c3c691,0xf1f91a632850a34,0x10162da34162c791,0x21a3078b22408e5,0x111e3dc1428e0682,0xf1e3c8e170346d9,0x68d70e068d]) n48_cfg n48_l5 n48_len5 rfl (by decide +kernel)
def n48_d6 : List (List Nat) := n48_d6_0
theorem n48_l6 : LevelN true n48_T 6 n48_d6 := n48_l6_0
def n48_x6 := toC16 n48_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_len6 : 11 = n48_d6.length := by decide +kernel
def n48_d7_0 : List (List Nat) := [[w175,w219,w238,w294,w346]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_l7_0 : LevelN true n48_T 7 n48_d7_0 :=
  levelStep_fast (nl := 11) (nx := n48_x6) (hintWords 128 9 [0x3f7cf5e3b1e3dd39,0x1428081020408140,0x21f0c7c28250a14,0x20450a142808102,0x22850a140408102,0x20408102]) n48_cfg n48_l6 n48_len6 rfl (by decide +kernel)
def n48_d7 : List (List Nat) := n48_d7_0
theorem n48_l7 : LevelN true n48_T 7 n48_d7 := n48_l7_0
def n48_x7 := toC16 n48_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_len7 : 1 = n48_d7.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_L : LowN true n48_R n48_T 8 :=
  lowSearch n48_B n48_l7 (by decide +kernel)

def n51_T : Nat := 0xa7a0a7a0a7a0a7a0
def n51_R : List Nat := [0,1,2,3]
def n51_E : List (Nat × Nat × Nat) := [(0,4,5),(1,9,11),(2,1,5),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_B : baseOK n51_T n51_R n51_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_s0 : SliceProp true n51_R n51_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n51_B n40_B n40_L (by decide +kernel)
def n51_Z : List SliceD := [(0xcccc,4,[0,2,3],false)]
theorem n51_Z_ok : ∀ s ∈ n51_Z, SliceProp true n51_R n51_T s := by
  simp only [n51_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n51_s0
def n51_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,1,2)]),(0,[(3,1,2)])]
def n51_t : Tabs := (n51_C.map (mkCut true n51_Z),[],[],[5,7,8,9,10,13,15],[0,1,2,3,4,6,11,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_tp : TabsP true n51_R n51_T n51_t :=
  mkTabsP (cutsGood n51_Z_ok (by decide +kernel)) (by decide +kernel)
def n51_PM : List Nat := [32,0x80,0x100,0x200,0x400,0x2000,0x8000]
def n51_QM : List Nat := [1,2,4,8,16,64,0x800,0x1000,0x4000]
def n51_C16 := toC16 n51_t.cuts
def n51_K16 := toC16 (n51_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_cfg : DagCfg true n51_R n51_T n51_E n51_t 3 3 511 7 9 512 0x40201008040201 0x7fffffffffffffff n51_PM n51_QM n51_C16 n51_K16 := mkDagCfg n51_B n51_tp (by decide +kernel)
def n51_d4_0 : List (List Nat) := [[w175,w219,w238,w294]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_l4_0 : LevelN true n51_T 4 n51_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 32 [0x9000]) n51_cfg (LevelN_nil true n51_T 3) rfl rfl (by decide +kernel)
def n51_d4 : List (List Nat) := n51_d4_0
theorem n51_l4 : LevelN true n51_T 4 n51_d4 := n51_l4_0
def n51_x4 := toC16 n51_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_len4 : 1 = n51_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_L : LowN true n51_R n51_T 5 :=
  lowSearch n51_B n51_l4 (by decide +kernel)

def n52_T : Nat := 0xa700a700a700a700
def n52_R : List Nat := [0,1,2,3]
def n52_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,8,12),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_B : baseOK n52_T n52_R n52_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_s0 : SliceProp true n52_R n52_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n52_B n41_B n41_L (by decide +kernel)
def n52_Z : List SliceD := [(0xcccc,4,[0,2,3],false)]
theorem n52_Z_ok : ∀ s ∈ n52_Z, SliceProp true n52_R n52_T s := by
  simp only [n52_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n52_s0
def n52_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,0,2)]),(0,[(3,0,2)]),(0,[(0,1,2)]),(0,[(3,1,2)])]
def n52_t : Tabs := (n52_C.map (mkCut true n52_Z),[],[],[8,9,10,13,15],[0,1,2,3,4,5,6,7,11,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_tp : TabsP true n52_R n52_T n52_t :=
  mkTabsP (cutsGood n52_Z_ok (by decide +kernel)) (by decide +kernel)
def n52_PM : List Nat := [0x100,0x200,0x400,0x2000,0x8000]
def n52_QM : List Nat := [1,2,4,8,16,32,64,0x80,0x800,0x1000,0x4000]
def n52_C16 := toC16 n52_t.cuts
def n52_K16 := toC16 (n52_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_cfg : DagCfg true n52_R n52_T n52_E n52_t 5 5 2047 5 11 2048 0x100200400801 0x7fffffffffffff n52_PM n52_QM n52_C16 n52_K16 := mkDagCfg n52_B n52_tp (by decide +kernel)
def n52_d4_0 : List (List Nat) := [[w175,w219,w238,w294]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_l4_0 : LevelN true n52_T 4 n52_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x23000440]) n52_cfg (LevelN_nil true n52_T 3) rfl rfl (by decide +kernel)
def n52_d4 : List (List Nat) := n52_d4_0
theorem n52_l4 : LevelN true n52_T 4 n52_d4 := n52_l4_0
def n52_x4 := toC16 n52_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_len4 : 1 = n52_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_L : LowN true n52_R n52_T 5 :=
  lowSearch n52_B n52_l4 (by decide +kernel)

def n53_T : Nat := 0xa700a000a700a000
def n53_R : List Nat := [0,1,2,3,4]
def n53_E : List (Nat × Nat × Nat) := [(0,12,13),(1,25,27),(2,9,13),(3,5,13),(4,8,24)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_B : baseOK n53_T n53_R n53_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_s0 : SliceProp true n53_R n53_T (0xcccccccc,5,[0,2,3,4],false) :=
  mkSlice (w := 2) n53_B n42_B n42_L (by decide +kernel)
def n53_Z : List SliceD := [(0xcccccccc,5,[0,2,3,4],false)]
theorem n53_Z_ok : ∀ s ∈ n53_Z, SliceProp true n53_R n53_T s := by
  simp only [n53_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n53_s0
def n53_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,0,2)]),(0,[(3,0,2)]),(0,[(0,1,2)]),(0,[(3,1,2)]),(0,[(1,1,3)]),(0,[(3,1,3)]),(0,[(0,2,3)]),(0,[(2,2,3)])]
def n53_t : Tabs := (n53_C.map (mkCut true n53_Z),[],[],[13,15,24,25,26,29,31],[5,7,8,9,10,11,12,14,16,17,18,21,23,27,28,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_tp : TabsP true n53_R n53_T n53_t :=
  mkTabsP (cutsGood n53_Z_ok (by decide +kernel)) (by decide +kernel)
def n53_PM : List Nat := [0x2000,0x8000,0x1000000,0x2000000,0x4000000,0x20000000,0x80000000]
def n53_QM : List Nat := [32,0x80,0x100,0x200,0x400,0x800,0x1000,0x4000,0x10000,0x20000,0x40000,0x200000,0x800000,0x8000000,0x10000000,0x40000000]
def n53_C16 := toC16 n53_t.cuts
def n53_K16 := toC16 (n53_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_cfg : DagCfg true n53_R n53_T n53_E n53_t 9 9 65535 7 16 65536 0x1000100010001000100010001 0xffffffffffffffffffffffffffff n53_PM n53_QM n53_C16 n53_K16 := mkDagCfg n53_B n53_tp (by decide +kernel)
def n53_d5_0 : List (List Nat) := [[w175,w219,w238,w294,w346]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_l5_0 : LevelN true n53_T 5 n53_d5_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 16 [0x8765430000002100]) n53_cfg (LevelN_nil true n53_T 4) rfl rfl (by decide +kernel)
def n53_d5 : List (List Nat) := n53_d5_0
theorem n53_l5 : LevelN true n53_T 5 n53_d5 := n53_l5_0
def n53_x5 := toC16 n53_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_len5 : 1 = n53_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_L : LowN true n53_R n53_T 6 :=
  lowSearch n53_B n53_l5 (by decide +kernel)

def n54_T : Nat := 0x88fc88fc88fc88fc
def n54_R : List Nat := [0,1,2,3]
def n54_E : List (Nat × Nat × Nat) := [(0,10,11),(1,0,2),(2,0,4),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_B : baseOK n54_T n54_R n54_E = true := by decide +kernel
def n54_Z : List SliceD := []
theorem n54_Z_ok : ∀ s ∈ n54_Z, SliceProp true n54_R n54_T s := by simp [n54_Z]
def n54_C : List (Nat × List (Nat × Nat × Nat)) := []
def n54_t : Tabs := (n54_C.map (mkCut true n54_Z),[],[],[2,3,4,5,6,7,11,15],[0,1,8,9,10,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_tp : TabsP true n54_R n54_T n54_t :=
  mkTabsP (cutsGood n54_Z_ok (by decide +kernel)) (by decide +kernel)
def n54_PM : List Nat := [4,8,16,32,64,0x80,0x800,0x8000]
def n54_QM : List Nat := [1,2,0x100,0x200,0x400,0x1000,0x2000,0x4000]
def n54_C16 := toC16 n54_t.cuts
def n54_K16 := toC16 (n54_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_cfg : DagCfg true n54_R n54_T n54_E n54_t 0 0 255 8 8 256 0x101010101010101 0xffffffffffffffff n54_PM n54_QM n54_C16 n54_K16 := mkDagCfg n54_B n54_tp (by decide +kernel)
def n54_d3_0 : List (List Nat) := [[w175,w219,w238,w294]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l3_0 : LevelN true n54_T 3 n54_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n54_cfg (LevelN_nil true n54_T 2) rfl rfl (by decide +kernel)
def n54_d3 : List (List Nat) := n54_d3_0
theorem n54_l3 : LevelN true n54_T 3 n54_d3 := n54_l3_0
def n54_x3 := toC16 n54_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_len3 : 1 = n54_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_L : LowN true n54_R n54_T 4 :=
  lowSearch n54_B n54_l3 (by decide +kernel)

def n55_T : Nat := 0x88fcfcfc88fcfcfc
def n55_R : List Nat := [0,1,2,3,4]
def n55_E : List (Nat × Nat × Nat) := [(0,26,27),(1,0,2),(2,0,4),(3,18,26),(4,10,26)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_B : baseOK n55_T n55_R n55_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_s0 : SliceProp true n55_R n55_T (0xff00ff00,4,[0,1,2,4],false) :=
  mkSlice (w := 8) n55_B n54_B n54_L (by decide +kernel)
def n55_Z : List SliceD := [(0xff00ff00,4,[0,1,2,4],false)]
theorem n55_Z_ok : ∀ s ∈ n55_Z, SliceProp true n55_R n55_T s := by
  simp only [n55_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n55_s0
def n55_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n55_t : Tabs := (n55_C.map (mkCut true n55_Z),[],[],[2,3,4,5,10,11,12,13,14,18,19,20,21,22,27,31],[0,1,8,9,16,17,24,25,26,28,29,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_tp : TabsP true n55_R n55_T n55_t :=
  mkTabsP (cutsGood n55_Z_ok (by decide +kernel)) (by decide +kernel)
def n55_PM : List Nat := [4,8,16,32,0x400,0x800,0x1000,0x2000,0x4000,0x40000,0x80000,0x100000,0x200000,0x400000,0x8000000,0x80000000]
def n55_QM : List Nat := [1,2,0x100,0x200,0x10000,0x20000,0x1000000,0x2000000,0x4000000,0x10000000,0x20000000,0x40000000]
def n55_C16 := toC16 n55_t.cuts
def n55_K16 := toC16 (n55_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_cfg : DagCfg true n55_R n55_T n55_E n55_t 1 1 4095 16 12 4096 0x1001001001001001001001001001001001001001001001 0xffffffffffffffffffffffffffffffffffffffffffffffff n55_PM n55_QM n55_C16 n55_K16 := mkDagCfg n55_B n55_tp (by decide +kernel)
def n55_d4_0 : List (List Nat) := [[w175,w219,w238,w294,w346]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_l4_0 : LevelN true n55_T 4 n55_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 [0]) n55_cfg (LevelN_nil true n55_T 3) rfl rfl (by decide +kernel)
def n55_d4 : List (List Nat) := n55_d4_0
theorem n55_l4 : LevelN true n55_T 4 n55_d4 := n55_l4_0
def n55_x4 := toC16 n55_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_len4 : 1 = n55_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_L : LowN true n55_R n55_T 5 :=
  lowSearch n55_B n55_l4 (by decide +kernel)

def n58_T : Nat := 0x55fc55fc55fc55fc
def n58_R : List Nat := [0,1,2,3]
def n58_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_B : baseOK n58_T n58_R n58_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_s0 : SliceProp true n58_R n58_T (0x3333,3,[0,2,3],false) :=
  mkSlice (w := 0) n58_B n33_B n33_L (by decide +kernel)
def n58_Z : List SliceD := [(0x3333,3,[0,2,3],false)]
theorem n58_Z_ok : ∀ s ∈ n58_Z, SliceProp true n58_R n58_T s := by
  simp only [n58_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n58_s0
def n58_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n58_t : Tabs := (n58_C.map (mkCut true n58_Z),[],[],[2,3,4,5,6,7,8,10,12,14],[0,1,9,11,13,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_tp : TabsP true n58_R n58_T n58_t :=
  mkTabsP (cutsGood n58_Z_ok (by decide +kernel)) (by decide +kernel)
def n58_PM : List Nat := [4,8,16,32,64,0x80,0x100,0x400,0x1000,0x4000]
def n58_QM : List Nat := [1,2,0x200,0x800,0x2000,0x8000]
def n58_C16 := toC16 n58_t.cuts
def n58_K16 := toC16 (n58_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_cfg : DagCfg true n58_R n58_T n58_E n58_t 1 1 63 10 6 64 0x41041041041041 0xfffffffffffffff n58_PM n58_QM n58_C16 n58_K16 := mkDagCfg n58_B n58_tp (by decide +kernel)
def n58_d3_0 : List (List Nat) := [[w175,w219,w238,w294]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_l3_0 : LevelN true n58_T 3 n58_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 [0]) n58_cfg (LevelN_nil true n58_T 2) rfl rfl (by decide +kernel)
def n58_d3 : List (List Nat) := n58_d3_0
theorem n58_l3 : LevelN true n58_T 3 n58_d3 := n58_l3_0
def n58_x3 := toC16 n58_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_len3 : 1 = n58_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_L : LowN true n58_R n58_T 4 :=
  lowSearch n58_B n58_l3 (by decide +kernel)

def n59_T : Nat := 0x55fc54fc55fc54fc
def n59_R : List Nat := [0,1,2,3,4]
def n59_E : List (Nat × Nat × Nat) := [(0,10,11),(1,0,2),(2,0,4),(3,3,11),(4,8,24)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_B : baseOK n59_T n59_R n59_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_s0 : SliceProp true n59_R n59_T (0x33333333,4,[0,2,3,4],false) :=
  mkSlice (w := 0) n59_B n34_B n34_L (by decide +kernel)
def n59_Z : List SliceD := [(0x33333333,4,[0,2,3,4],false)]
theorem n59_Z_ok : ∀ s ∈ n59_Z, SliceProp true n59_R n59_T s := by
  simp only [n59_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n59_s0
def n59_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n59_t : Tabs := (n59_C.map (mkCut true n59_Z),[],[],[2,3,4,5,7,10,12,14,18,19,20,21,23,24,26,28],[0,1,8,9,11,13,15,16,17,25,27,29,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_tp : TabsP true n59_R n59_T n59_t :=
  mkTabsP (cutsGood n59_Z_ok (by decide +kernel)) (by decide +kernel)
def n59_PM : List Nat := [4,8,16,32,0x80,0x400,0x1000,0x4000,0x40000,0x80000,0x100000,0x200000,0x800000,0x1000000,0x4000000,0x10000000]
def n59_QM : List Nat := [1,2,0x100,0x200,0x800,0x2000,0x8000,0x10000,0x20000,0x2000000,0x8000000,0x20000000,0x80000000]
def n59_C16 := toC16 n59_t.cuts
def n59_K16 := toC16 (n59_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_cfg : DagCfg true n59_R n59_T n59_E n59_t 1 1 8191 16 13 8192 0x8004002001000800400200100080040020010008004002001 0xffffffffffffffffffffffffffffffffffffffffffffffffffff n59_PM n59_QM n59_C16 n59_K16 := mkDagCfg n59_B n59_tp (by decide +kernel)
def n59_d4_0 : List (List Nat) := [[w175,w219,w238,w294,w346]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_l4_0 : LevelN true n59_T 4 n59_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 [0]) n59_cfg (LevelN_nil true n59_T 3) rfl rfl (by decide +kernel)
def n59_d4 : List (List Nat) := n59_d4_0
theorem n59_l4 : LevelN true n59_T 4 n59_d4 := n59_l4_0
def n59_x4 := toC16 n59_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_len4 : 1 = n59_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_L : LowN true n59_R n59_T 5 :=
  lowSearch n59_B n59_l4 (by decide +kernel)

def n60_T : Nat := 0x558854fc558854fc
def n60_R : List Nat := [0,1,2,3,4]
def n60_E : List (Nat × Nat × Nat) := [(0,10,11),(1,0,2),(2,0,4),(3,3,11),(4,2,18)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_B : baseOK n60_T n60_R n60_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_s0 : SliceProp true n60_R n60_T (0x55555555,4,[1,2,3,4],false) :=
  mkSlice (w := 0) n60_B n14_B n14_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_s1 : SliceProp true n60_R n60_T (0x33333333,5,[0,2,3,4],false) :=
  mkSlice (w := 0) n60_B n35_B n35_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_s2 : SliceProp true n60_R n60_T (0xc0c0c0c,4,[0,3,4],true) :=
  mkSlice (w := 2) n60_B n40_B n40_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_s3 : SliceProp true n60_R n60_T (0xf0f0f0f,6,[0,1,3,4],false) :=
  mkSlice (w := 0) n60_B n46_B n46_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_s4 : SliceProp true n60_R n60_T (0xf0f0f0f0,5,[0,1,3,4],true) :=
  mkSlice (w := 4) n60_B n51_B n51_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_s5 : SliceProp true n60_R n60_T (0xff00ff,4,[0,1,2,4],false) :=
  mkSlice (w := 0) n60_B n54_B n54_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_s6 : SliceProp true n60_R n60_T (0xf0f0000,4,[0,1,3],false) :=
  mkSlice (w := 16) n60_B n45_B n45_L (by decide +kernel)
def n60_Z : List SliceD := [(0x55555555,4,[1,2,3,4],false),(0x33333333,5,[0,2,3,4],false),(0xc0c0c0c,4,[0,3,4],true),(0xf0f0f0f,6,[0,1,3,4],false),(0xf0f0f0f0,5,[0,1,3,4],true),(0xff00ff,4,[0,1,2,4],false),(0xf0f0000,4,[0,1,3],false)]
theorem n60_Z_ok : ∀ s ∈ n60_Z, SliceProp true n60_R n60_T s := by
  simp only [n60_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact n60_s0
  · exact n60_s1
  · exact n60_s2
  · exact n60_s3
  · exact n60_s4
  · exact n60_s5
  · exact n60_s6
def n60_C : List (Nat × List (Nat × Nat × Nat)) := [(3,[]),(3,[(0,0,2)]),(3,[(1,0,2)]),(3,[(2,0,2)]),(3,[(3,0,2)]),(3,[(0,0,3)]),(3,[(1,0,3)]),(3,[(2,0,3)]),(3,[(3,0,3)]),(3,[(0,2,3)]),(3,[(1,2,3)]),(3,[(2,2,3)]),(3,[(3,2,3)]),(1,[]),(2,[]),(0,[]),(4,[]),(6,[]),(3,[(0,0,2),(2,3,4)]),(1,[(0,0,2)]),(5,[]),(3,[(3,0,3),(0,0,2)]),(1,[(1,1,3)]),(3,[(2,0,2),(2,3,4)]),(0,[(1,0,1)]),(3,[(1,0,3),(3,2,4)]),(1,[(3,0,2)]),(3,[(1,2,3),(3,0,4)]),(3,[(3,0,2),(3,0,3)]),(3,[(1,2,3),(0,0,4)]),(3,[(3,0,3),(2,1,4)]),(3,[(3,0,3),(1,1,4)]),(2,[(3,0,2)]),(2,[(3,1,2)]),(4,[(3,2,3)]),(3,[(1,0,3),(0,2,4)])]
def n60_t : Tabs := (n60_C.map (mkCut true n60_Z),[],[[]],[2,3,4,5,6,7,10,12,14,19,23,24,26,28,30],[0,1,8,11,13,15,16,17,18,20,21,22,25,27,29,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_tp : TabsP true n60_R n60_T n60_t :=
  mkTabsP (cutsGood n60_Z_ok (by decide +kernel)) (by decide +kernel)
def n60_PM : List Nat := [4,8,16,32,64,0x80,0x400,0x1000,0x4000,0x80000,0x800000,0x1000000,0x4000000,0x10000000,0x40000000]
def n60_QM : List Nat := [1,2,0x100,0x800,0x2000,0x8000,0x10000,0x20000,0x40000,0x100000,0x200000,0x400000,0x2000000,0x8000000,0x20000000,0x80000000]
def n60_C16 := toC16 n60_t.cuts
def n60_K16 := toC16 (n60_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_cfg : DagCfg true n60_R n60_T n60_E n60_t 36 36 65535 15 16 65536 0x100010001000100010001000100010001000100010001000100010001 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n60_PM n60_QM n60_C16 n60_K16 := mkDagCfg n60_B n60_tp (by decide +kernel)
def n60_d4_0 : List (List Nat) := [[w120,w175,w219,w294,w357],[w120,w175,w219,w255,w294],[w120,w175,w219,w277,w294],[w42,w103,w156,w219,w238],[w96,w175,w219,w294,w346],[w121,w175,w219,w294,w346],[w42,w156,w175,w219,w357],[w31,w42,w175,w219,w357],[w31,w181,w219,w238,w346],[w175,w180,w219,w294,w357],[w100,w219,w238,w306,w346],[w94,w175,w219,w294,w346]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_l4_0 : LevelN true n60_T 4 n60_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 [0]) n60_cfg (LevelN_nil true n60_T 3) rfl rfl (by decide +kernel)
def n60_d4_1 : List (List Nat) := [[w175,w228,w253,w294,w346],[w138,w175,w253,w294,w346],[w152,w175,w219,w294,w346],[w39,w175,w219,w294,w346],[w175,w219,w264,w294,w346],[w42,w175,w219,w290,w294]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_l4_1 : LevelN true n60_T 4 n60_d4_1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 64 10 [0x840]) n60_cfg (LevelN_nil true n60_T 3) rfl rfl (by decide +kernel)
def n60_d4 : List (List Nat) := (n60_d4_0 ++ n60_d4_1)
theorem n60_l4 : LevelN true n60_T 4 n60_d4 := (LevelN_append n60_l4_0 n60_l4_1)
def n60_x4 := toC16 n60_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_len4 : 18 = n60_d4.length := by decide +kernel
def n60_d5_0 : List (List Nat) := [[w120,w175,w219,w238,w294,w346],[w120,w175,w219,w238,w294],[w103,w156,w219,w238,w294,w346],[w156,w175,w219,w277,w294,w346],[w156,w175,w219,w294,w346,w357],[w42,w156,w175,w219,w238,w346],[w175,w219,w277,w294,w331,w346],[w175,w219,w294,w331,w346,w357],[w175,w219,w238,w294,w327,w346],[w24,w175,w219,w238,w294,w346],[w175,w219,w238,w294,w305,w346],[w31,w175,w219,w277,w294,w346]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_l5_0 : LevelN true n60_T 5 n60_d5_0 :=
  levelStep_fast (nl := 18) (nx := n60_x4) (hintWords 64 10 [0x4534a64a54a4010,0x393991a1034e9d5,0x36a9d1aa9424456,0x40d38040d38040e,0x60d5c0]) n60_cfg n60_l4 n60_len4 rfl (by decide +kernel)
def n60_d5_1 : List (List Nat) := [[w31,w175,w219,w294,w346,w357],[w31,w175,w219,w238,w287,w346],[w31,w42,w175,w219,w238,w346],[w175,w180,w219,w238,w294,w346],[w100,w173,w219,w238,w294,w346],[w100,w103,w219,w238,w294,w346],[w100,w175,w219,w277,w294,w346],[w100,w175,w219,w294,w346,w357],[w175,w219,w238,w294,w329,w346],[w173,w175,w219,w277,w294,w346],[w103,w175,w228,w238,w294,w346],[w103,w138,w175,w238,w294,w346]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_l5_1 : LevelN true n60_T 5 n60_d5_1 :=
  levelStep_fast (nl := 18) (nx := n60_x4) (hintWords 64 10 [0xb9a6ed010aec66b,0x41835db5168d39c,0x1e7b17df7f07af]) n60_cfg n60_l4 n60_len4 rfl (by decide +kernel)
def n60_d5_2 : List (List Nat) := [[w103,w175,w219,w253,w294,w346],[w175,w219,w238,w294,w306,w346],[w103,w175,w219,w277,w294,w346],[w42,w103,w175,w219,w238,w294],[w175,w219,w277,w287,w294,w346],[w42,w175,w219,w277,w294,w346],[w42,w175,w219,w294,w357],[w175,w219,w238,w294,w328,w346],[w175,w181,w219,w238,w294,w346],[w42,w175,w219,w242,w294,w346]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_l5_2 : LevelN true n60_T 5 n60_d5_2 :=
  levelStep_fast (nl := 18) (nx := n60_x4) (hintWords 64 10 [0xc9034e6ee200c70,0x40d3a78a1212460,0x2918a1d1038d473,0x19b23862aea275,12]) n60_cfg n60_l4 n60_len4 rfl (by decide +kernel)
def n60_d5 : List (List Nat) := (n60_d5_0 ++ (n60_d5_1 ++ n60_d5_2))
theorem n60_l5 : LevelN true n60_T 5 n60_d5 := (LevelN_append n60_l5_0 (LevelN_append n60_l5_1 n60_l5_2))
def n60_x5 := toC16 n60_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_len5 : 34 = n60_d5.length := by decide +kernel
def n60_d6_0 : List (List Nat) := [[w156,w175,w219,w238,w294,w346],[w175,w219,w238,w294,w331,w346],[w31,w175,w219,w238,w294,w346],[w100,w175,w219,w238,w294,w346],[w173,w175,w219,w238,w294,w346],[w103,w175,w219,w238,w294,w346],[w175,w219,w277,w294,w346],[w175,w219,w294,w346,w357],[w175,w219,w238,w287,w294,w346],[w42,w175,w219,w238,w294,w346]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_l6_0 : LevelN true n60_T 6 n60_d6_0 :=
  levelStep_fast (nl := 34) (nx := n60_x5) (hintWords 128 9 [0xd1e3c70e1e3418f,0x4090023c00d,0x241e3c8911e3c20f,0x261e3c7941e4c9a5,0xf283d49402a00a7,0xe1a386825450214,0x2c1e0c12b0400100,0xd1e386811eb4891,0xf223c10f000c180,0x3600d7941e3c7ae,0x1a3870d0451931,0x332844a011e00204,0x366ad0a0f283cd1a,0xd1e386871e11b84,0xf00002852014780,0x111ed07881e507b8,0xd0c442910ae478f,0x3c00346bb1c3873a,0x2d7a500001020808,0x111e447b54c14794,0x81020888408043e,0x101a3868d1a35f91,0x1172d97aa4e40810,0xd1c346800001f11,0x101c3468d1a3468d,0x1022408102040810,0x282c3871682448c0,0x10204489122dd82b,0x161c587161c58810,0x1122388162040b0e,0x20408108444891,0x406250a0f863c000,0xe1a5068e2838689,0x1112004802050480,0x142844a0c282ca09,0x1a3870d1eb620f,0xa220000c1840645,0x211905f9164a4494,0x14225060c8444621,17]) n60_cfg n60_l5 n60_len5 rfl (by decide +kernel)
def n60_d6 : List (List Nat) := n60_d6_0
theorem n60_l6 : LevelN true n60_T 6 n60_d6 := n60_l6_0
def n60_x6 := toC16 n60_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_len6 : 10 = n60_d6.length := by decide +kernel
def n60_d7_0 : List (List Nat) := [[w175,w219,w238,w294,w346]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_l7_0 : LevelN true n60_T 7 n60_d7_0 :=
  levelStep_fast (nl := 10) (nx := n60_x6) (hintWords 64 10 [0x96400000034e38d,0x2a000a514689e6,0x38d38d38d38d000,0x2b000000000,0xb5146c]) n60_cfg n60_l6 n60_len6 rfl (by decide +kernel)
def n60_d7 : List (List Nat) := n60_d7_0
theorem n60_l7 : LevelN true n60_T 7 n60_d7 := n60_l7_0
def n60_x7 := toC16 n60_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_len7 : 1 = n60_d7.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_L : LowN true n60_R n60_T 8 :=
  lowSearch n60_B n60_l7 (by decide +kernel)

def n62_T : Nat := 0x5588fcfc5588fcfc
def n62_R : List Nat := [0,1,2,3,4]
def n62_E : List (Nat × Nat × Nat) := [(0,18,19),(1,0,2),(2,0,4),(3,16,24),(4,2,18)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_B : baseOK n62_T n62_R n62_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_s0 : SliceProp true n62_R n62_T (0x55555555,4,[1,2,3,4],false) :=
  mkSlice (w := 0) n62_B n14_B n14_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_s1 : SliceProp true n62_R n62_T (0xaaaaaaaa,4,[1,2,3,4],false) :=
  mkSlice (w := 1) n62_B n25_B n25_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_s2 : SliceProp true n62_R n62_T (0x33333333,4,[0,2,3,4],false) :=
  mkSlice (w := 0) n62_B n37_B n37_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_s3 : SliceProp true n62_R n62_T (0xc0c0c0c,4,[0,3,4],true) :=
  mkSlice (w := 2) n62_B n41_B n41_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_s4 : SliceProp true n62_R n62_T (0xf0f0f0f,6,[0,1,3,4],false) :=
  mkSlice (w := 0) n62_B n47_B n47_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_s5 : SliceProp true n62_R n62_T (0xf0f0f0f0,5,[0,1,3,4],true) :=
  mkSlice (w := 4) n62_B n52_B n52_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_s6 : SliceProp true n62_R n62_T (0xff00ff,4,[0,1,2,4],false) :=
  mkSlice (w := 0) n62_B n54_B n54_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_s7 : SliceProp true n62_R n62_T (0xff00ff00,4,[0,1,2,4],false) :=
  mkSlice (w := 8) n62_B n58_B n58_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_s8 : SliceProp true n62_R n62_T (0xf0f0000,4,[0,1,3],false) :=
  mkSlice (w := 16) n62_B n45_B n45_L (by decide +kernel)
def n62_Z : List SliceD := [(0x55555555,4,[1,2,3,4],false),(0xaaaaaaaa,4,[1,2,3,4],false),(0x33333333,4,[0,2,3,4],false),(0xc0c0c0c,4,[0,3,4],true),(0xf0f0f0f,6,[0,1,3,4],false),(0xf0f0f0f0,5,[0,1,3,4],true),(0xff00ff,4,[0,1,2,4],false),(0xff00ff00,4,[0,1,2,4],false),(0xf0f0000,4,[0,1,3],false)]
theorem n62_Z_ok : ∀ s ∈ n62_Z, SliceProp true n62_R n62_T s := by
  simp only [n62_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact n62_s0
  · exact n62_s1
  · exact n62_s2
  · exact n62_s3
  · exact n62_s4
  · exact n62_s5
  · exact n62_s6
  · exact n62_s7
  · exact n62_s8
def n62_C : List (Nat × List (Nat × Nat × Nat)) := [(4,[(0,0,3)]),(4,[(3,0,3)]),(4,[]),(4,[(0,2,3)]),(4,[(3,2,3)]),(4,[(0,0,1)]),(4,[(1,0,1)]),(4,[(2,0,1)]),(4,[(3,0,1)]),(4,[(0,0,2)]),(4,[(1,0,2)]),(4,[(2,0,2)]),(4,[(3,0,2)]),(4,[(1,0,3)]),(4,[(2,0,3)]),(4,[(0,1,2)]),(4,[(1,1,2)]),(4,[(2,1,2)]),(4,[(3,1,2)]),(4,[(0,1,3)]),(4,[(2,1,3)]),(4,[(3,1,3)]),(4,[(1,2,3)]),(4,[(2,2,3)]),(0,[]),(5,[]),(7,[]),(6,[]),(8,[]),(4,[(3,0,3),(2,1,4)]),(0,[(1,0,1)]),(8,[(0,0,1)]),(2,[]),(3,[]),(5,[(3,0,3)]),(7,[(1,1,2)]),(5,[(0,0,1)]),(5,[(0,2,3)]),(5,[(3,2,3)]),(1,[]),(5,[(0,0,3)]),(2,[(3,0,2)]),(4,[(2,0,2),(2,3,4)]),(4,[(2,0,2),(3,0,2)]),(3,[(0,0,2)]),(4,[(0,0,3),(3,0,3)]),(4,[(3,0,3),(0,0,3)]),(3,[(3,0,2)]),(4,[(3,0,3),(1,1,4)]),(8,[(2,0,1)]),(4,[(3,0,3),(2,1,3)]),(8,[(2,1,2)]),(4,[(0,2,3),(2,1,4)]),(5,[(2,1,2)]),(5,[(0,1,3)]),(3,[(0,1,2)]),(4,[(0,2,3),(2,1,3)]),(3,[(3,1,2)]),(4,[(0,2,3),(3,2,3)]),(4,[(3,2,3),(0,2,3)]),(8,[(1,1,2)]),(4,[(0,2,3),(1,1,4)])]
def n62_t : Tabs := (n62_C.map (mkCut true n62_Z),[],[[]],[2,3,4,5,6,10,11,12,13,15,19,23,24,26,28,30],[0,1,8,9,16,17,18,20,21,22,25,27,29,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_tp : TabsP true n62_R n62_T n62_t :=
  mkTabsP (cutsGood n62_Z_ok (by decide +kernel)) (by decide +kernel)
def n62_PM : List Nat := [4,8,16,32,64,0x400,0x800,0x1000,0x2000,0x8000,0x80000,0x800000,0x1000000,0x4000000,0x10000000,0x40000000]
def n62_QM : List Nat := [1,2,0x100,0x200,0x10000,0x20000,0x40000,0x100000,0x200000,0x400000,0x2000000,0x8000000,0x20000000,0x80000000]
def n62_C16 := toC16 n62_t.cuts
def n62_K16 := toC16 (n62_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_cfg : DagCfg true n62_R n62_T n62_E n62_t 62 62 16383 16 14 16384 0x40010004001000400100040010004001000400100040010004001 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffff n62_PM n62_QM n62_C16 n62_K16 := mkDagCfg n62_B n62_tp (by decide +kernel)
def n62_d2_0 : List (List Nat) := [[w100,w221,w305]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_l2_0 : LevelN true n62_T 2 n62_d2_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n62_cfg (LevelN_nil true n62_T 1) rfl rfl (by decide +kernel)
def n62_d2 : List (List Nat) := n62_d2_0
theorem n62_l2 : LevelN true n62_T 2 n62_d2 := n62_l2_0
def n62_x2 := toC16 n62_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_len2 : 1 = n62_d2.length := by decide +kernel
def n62_d3_0 : List (List Nat) := [[w131,w175,w277,w287],[w180,w219,w238,w305],[w12,w100,w219,w305],[w31,w180,w219,w357],[w94,w103,w219,w294],[w103,w277,w294,w298],[w175,w219,w264,w287]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_l3_0 : LevelN true n62_T 3 n62_d3_0 :=
  levelStep_fast (nl := 1) (nx := n62_x2) (hintWords 64 10 [0x33f9f]) n62_cfg n62_l2 n62_len2 rfl (by decide +kernel)
def n62_d3 : List (List Nat) := n62_d3_0
theorem n62_l3 : LevelN true n62_T 3 n62_d3 := n62_l3_0
def n62_x3 := toC16 n62_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_len3 : 7 = n62_d3.length := by decide +kernel
def n62_d4_0 : List (List Nat) := [[w131,w175,w277,w294,w346],[w131,w175,w219,w238,w287],[w100,w135,w277,w294,w346],[w103,w135,w277,w294,w346],[w135,w175,w277,w287,w346],[w42,w135,w175,w277,w346],[w132,w175,w219,w294,w346],[w42,w175,w202,w219,w238],[w175,w203,w219,w294,w346],[w138,w156,w238,w294,w346],[w35,w175,w238,w331,w346],[w100,w219,w238,w305,w346]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_l4_0 : LevelN true n62_T 4 n62_d4_0 :=
  levelStep_fast (nl := 7) (nx := n62_x3) (hintWords 128 9 [0x3f3ef8f9e7cf8f1d,0x2029]) n62_cfg n62_l3 n62_len3 rfl (by decide +kernel)
def n62_d4_1 : List (List Nat) := [[w31,w180,w219,w238,w346],[w31,w100,w219,w277,w346],[w31,w100,w219,w346,w357],[w175,w180,w219,w294,w357],[w34,w100,w175,w277,w346],[w103,w173,w219,w277,w294],[w94,w175,w219,w294,w346],[w94,w173,w219,w294,w346],[w34,w173,w277,w294,w346],[w76,w173,w219,w238,w294],[w152,w175,w219,w294,w346],[w103,w138,w277,w294,w346]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_l4_1 : LevelN true n62_T 4 n62_d4_1 :=
  levelStep_fast (nl := 7) (nx := n62_x3) (hintWords 128 9 [0x420508f41827a0bf,0x3ebe100]) n62_cfg n62_l3 n62_len3 rfl (by decide +kernel)
def n62_d4_2 : List (List Nat) := [[w138,w159,w238,w294,w346],[w103,w138,w258,w294,w346],[w103,w152,w219,w294,w346],[w34,w103,w277,w294,w346],[w103,w219,w238,w294,w298],[w175,w277,w294,w298,w346],[w34,w175,w277,w287,w346],[w39,w175,w219,w294,w346],[w42,w175,w219,w277,w287],[w35,w175,w277,w287,w346],[w39,w175,w219,w287,w346],[w175,w219,w264,w294,w346]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_l4_2 : LevelN true n62_T 4 n62_d4_2 :=
  levelStep_fast (nl := 7) (nx := n62_x3) (hintWords 128 9 [0x23690e1b386c979f,0x8809bb86711bb3]) n62_cfg n62_l3 n62_len3 rfl (by decide +kernel)
def n62_d4_3 : List (List Nat) := [[w42,w175,w219,w264,w346],[w77,w175,w219,w294,w346],[w175,w219,w294,w299,w346],[w35,w175,w238,w328,w346],[w35,w175,w240,w287,w346]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_l4_3 : LevelN true n62_T 4 n62_d4_3 :=
  levelStep_fast (nl := 7) (nx := n62_x3) (hintWords 128 9 [0xcc244]) n62_cfg n62_l3 n62_len3 rfl (by decide +kernel)
def n62_d4 : List (List Nat) := ((n62_d4_0 ++ n62_d4_1) ++ (n62_d4_2 ++ n62_d4_3))
theorem n62_l4 : LevelN true n62_T 4 n62_d4 := (LevelN_append (LevelN_append n62_l4_0 n62_l4_1) (LevelN_append n62_l4_2 n62_l4_3))
def n62_x4 := toC16 n62_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_len4 : 41 = n62_d4.length := by decide +kernel
def n62_d5_0 : List (List Nat) := [[w131,w175,w219,w238,w294,w346],[w100,w135,w219,w238,w294,w346],[w103,w135,w219,w238,w294,w346],[w135,w175,w277,w294,w346],[w135,w175,w219,w294,w346,w357],[w135,w175,w219,w238,w287,w346],[w42,w135,w175,w219,w238,w346],[w175,w202,w219,w238,w294,w346],[w82,w156,w219,w238,w294,w346],[w82,w173,w219,w238,w294,w346],[w82,w175,w219,w294,w346,w357],[w82,w175,w219,w238,w287,w346]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_l5_0 : LevelN true n62_T 5 n62_d5_0 :=
  levelStep_fast (nl := 41) (nx := n62_x4) (hintWords 128 9 [0x4030fdf180464e81,0x23107839e8205121,0x1f4904f403cf8f1e,0x3f380d2a488661c2,0x4504653808611342,0x1a58c64028]) n62_cfg n62_l4 n62_len4 rfl (by decide +kernel)
def n62_d5_1 : List (List Nat) := [[w42,w82,w175,w219,w238,w346],[w120,w175,w219,w238,w294,w346],[w103,w156,w219,w238,w294,w346],[w156,w175,w219,w277,w294,w346],[w156,w175,w219,w294,w346,w357],[w42,w156,w175,w219,w238,w346],[w173,w219,w238,w294,w331,w346],[w175,w219,w277,w294,w331,w346],[w175,w211,w219,w238,w331,w346],[w175,w219,w294,w331,w346,w357],[w175,w219,w238,w287,w331,w346],[w175,w219,w238,w294,w327,w346]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_l5_1 : LevelN true n62_T 5 n62_d5_1 :=
  levelStep_fast (nl := 41) (nx := n62_x4) (hintWords 128 9 [0x180808c818a70226,0x48428119e408639b,0xd030465380]) n62_cfg n62_l4 n62_len4 rfl (by decide +kernel)
def n62_d5_2 : List (List Nat) := [[w175,w219,w238,w294,w305,w346],[w31,w100,w219,w238,w346],[w31,w103,w219,w238,w294,w346],[w31,w175,w219,w277,w294,w346],[w31,w175,w219,w294,w346,w357],[w31,w175,w219,w238,w287,w346],[w175,w180,w219,w238,w294,w346],[w100,w173,w219,w238,w294,w346],[w100,w175,w219,w277,w294,w346],[w34,w100,w175,w219,w238,w346],[w100,w175,w219,w294,w346,w357],[w42,w100,w175,w219,w238,w346]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_l5_2 : LevelN true n62_T 5 n62_d5_2 :=
  levelStep_fast (nl := 41) (nx := n62_x4) (hintWords 128 9 [0x35408ca042600c9,0x4a4f24c29309cc1a,0x4c9678f2757315cb,0x1b9a101194f28027,0x1c9c6274b8081098,0x6264d]) n62_cfg n62_l4 n62_len4 rfl (by decide +kernel)
def n62_d5_3 : List (List Nat) := [[w103,w173,w219,w238,w294],[w173,w175,w219,w277,w294,w346],[w83,w173,w219,w238,w294,w346],[w173,w219,w259,w294,w346],[w173,w219,w238,w294,w329,w346],[w101,w173,w219,w238,w294,w346],[w173,w219,w277,w294,w346],[w173,w211,w219,w238,w294,w346],[w34,w173,w219,w238,w294,w346],[w138,w175,w238,w294,w346],[w103,w175,w219,w277,w294,w346],[w103,w228,w238,w294,w346]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_l5_3 : LevelN true n62_T 5 n62_d5_3 :=
  levelStep_fast (nl := 41) (nx := n62_x4) (hintWords 128 9 [0x4f5c616a74e9c001,0x289e78f503278f2e,0xb14223000000,0x19f4541e3c60e1c,0x1c38a161ca4b0000,0x27a401453380141c,0x1d3e74fa78e75020,0x4f5f06a194084f9f,0x305eb13b04ebce9c,0x18b160c57af]) n62_cfg n62_l4 n62_len4 rfl (by decide +kernel)
def n62_d5_4 : List (List Nat) := [[w103,w138,w219,w238,w294,w346],[w103,w138,w238,w294,w346],[w103,w219,w253,w294,w346],[w103,w219,w238,w294,w306,w346],[w103,w159,w219,w238,w294,w346],[w103,w219,w277,w294,w346],[w103,w211,w219,w238,w294,w346],[w34,w103,w219,w238,w294,w346],[w34,w175,w277,w294,w346],[w175,w216,w277,w294,w346],[w175,w219,w277,w287,w294,w346],[w175,w219,w277,w287,w346]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_l5_4 : LevelN true n62_T 5 n62_d5_4 :=
  levelStep_fast (nl := 41) (nx := n62_x4) (hintWords 128 9 [0x1d4ebd81daa0512f,0x1f3a7ced73e9eb27,0x2f44a1381029d39f,0x22aabeb273870081,0x2f396578102027d8,0x14470e1c3889122,0xf4078f59b4700a2,0x35b34a723b680820,0x144070e1e3c8ee33,0x213870e362a81023,0x378578e5d3371ba0,0x256e72fb7060ce1c,0x978e1c4a952e0]) n62_cfg n62_l4 n62_len4 rfl (by decide +kernel)
def n62_d5_5 : List (List Nat) := [[w42,w175,w219,w277,w294,w346],[w42,w175,w219,w277,w346],[w76,w175,w219,w238,w294,w346],[w175,w211,w219,w294,w346,w357],[w42,w175,w211,w219,w238,w346],[w175,w219,w238,w294,w298,w346],[w34,w175,w219,w294,w346,w357],[w34,w175,w219,w238,w287,w346],[w35,w175,w238,w294,w346],[w42,w175,w219,w238,w287],[w175,w219,w238,w287,w328,w346],[w32,w175,w219,w238,w287,w346]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_l5_5 : LevelN true n62_T 5 n62_d5_5 :=
  levelStep_fast (nl := 41) (nx := n62_x4) (hintWords 128 9 [0x3947791b9c2650a0,0x43871cc3077b126,0x530808c9c4ce4e04,0x19696ed044d8cc9b,0x5c0695ae43268182,0x33666e42040d1021,0x5e0611d1a66d1a33,0x6f2bb366cdbb]) n62_cfg n62_l4 n62_len4 rfl (by decide +kernel)
def n62_d5_6 : List (List Nat) := [[w175,w238,w287,w333,w346],[w35,w175,w219,w238,w287,w346],[w35,w175,w238,w287,w346],[w175,w219,w287,w337,w346],[w42,w175,w181,w219,w238,w346],[w42,w158,w175,w219,w238,w346],[w42,w175,w212,w219,w238,w346],[w42,w175,w219,w242,w346]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_l5_6 : LevelN true n62_T 5 n62_d5_6 :=
  levelStep_fast (nl := 41) (nx := n62_x4) (hintWords 128 9 [0x3c7adde9b78f1bb7,0x34be0d2b936dda3d,0x33666f2bd6ed3337,0x1b387199b68cda1b,0x30698d8306dd29b,0x1c3894d04081131a,0x811ca6]) n62_cfg n62_l4 n62_len4 rfl (by decide +kernel)
def n62_d5 : List (List Nat) := ((n62_d5_0 ++ (n62_d5_1 ++ n62_d5_2)) ++ ((n62_d5_3 ++ n62_d5_4) ++ (n62_d5_5 ++ n62_d5_6)))
theorem n62_l5 : LevelN true n62_T 5 n62_d5 := (LevelN_append (LevelN_append n62_l5_0 (LevelN_append n62_l5_1 n62_l5_2)) (LevelN_append (LevelN_append n62_l5_3 n62_l5_4) (LevelN_append n62_l5_5 n62_l5_6)))
def n62_x5 := toC16 n62_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_len5 : 80 = n62_d5.length := by decide +kernel
def n62_d6_0 : List (List Nat) := [[w135,w175,w219,w238,w294,w346],[w82,w175,w219,w238,w294,w346],[w156,w175,w219,w238,w294,w346],[w175,w219,w238,w294,w331,w346],[w31,w175,w219,w238,w294,w346],[w100,w175,w219,w238,w294,w346],[w173,w175,w219,w238,w294,w346],[w173,w219,w238,w294,w346],[w103,w175,w219,w238,w294,w346],[w103,w219,w238,w294,w346],[w175,w219,w277,w294,w346],[w175,w211,w219,w238,w294,w346]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_l6_0 : LevelN true n62_T 6 n62_d6_0 :=
  levelStep_fast (nl := 80) (nx := n62_x5) (hintWords 128 9 [0x53214c021060398,0x1c306cc1a3008105,0x187e60c184061f18,0x4240842858215040,0x270414c064f12185,0x27349c1021020c88,0x20309cc454e7139b,0x4911204204f1d3c6,0x90480c21302cc4a,0x189660e181860109,0x99b30c18306cc46,0xc4e60d989e6c4ce,0x27406a90aa29e827,0xb154c50214090a7,0x9309ce27aa6aa18,0x18042c5824061098,0x1b3060c563070c0a,0x1ab62ed0bb360c57,0xc1809027429c527,0x277f7139c4e24c02,0xcbc9eed73661398,0x181c6309b1982f9b,0x640180480c21,0x180260d983460102,0x503000000011cc2c,0x63c470c183862e98,0x6430b0c1c3800e00,0x18cc600000194000,0x1a00000388e67,0x2c38b0e2cd4b3480,0x700000000000,0xd4e70e1c3870e00,0x2d6813a742853a7,0x1a4e0810102640a7,0x14ebd3c00060da7,0x1c309ec279804081,0x1c02700ec38613e2,0x103bf727dabd39c,0x1ce49f8a702040f0,0x7402040f30204062,0x102bce2f38bfaaf,0x1c020409c0204081,0x21430501c3870e1c,0x59a334c993265021,0x205cf61c39a31de,0x774087b204285002,0x193264c994285021,0x1c39e7c193864c99,0x6937493984e63dfa,0xf1e647a00445074,0x20f880e202480102,0x7e363fea0408500f]) n62_cfg n62_l5 n62_len5 rfl (by decide +kernel)
def n62_d6_1 : List (List Nat) := [[w34,w175,w219,w238,w294,w346],[w175,w216,w219,w238,w294,w346],[w175,w219,w294,w346,w357],[w175,w219,w238,w287,w294,w346],[w175,w219,w238,w287,w346],[w42,w175,w219,w238,w294,w346],[w42,w175,w219,w238,w346]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_l6_1 : LevelN true n62_T 6 n62_d6_1 :=
  levelStep_fast (nl := 80) (nx := n62_x5) (hintWords 256 8 [0x20020f2018272718,0x1020020211111911,0x756a5f1a7f201c20,0x2020201111761120,0x181a811180202121,0x214201c1c271827,0x2002021313191320,0x77132015201b201a,0x131c202021201313,0x534e482121421c1c,0x1c1c1c1c1c1c605a,0x217d191919191919,0x1919211c211c2180,0x1c1c1c1c21191919,0x1919191919191c1c,0x1b27182718020202,0x2003781c1c1b5b54,0x1b21821b20211b21,0x2191b0302378137,0x1c03030303030203,0x1b1c1b041b171b03,0x349373743831c1b,0x1c1b85841b030303,0x7903031c1c1c1c1c,0x888786371b030303,0x890303371c371c37,0x3031c0303030303,0x1827271804831c03,0x19041a0220212120,0x31b161a02020404,0x47a1c1c611a1a4f,0x4040404391a397e,0x1c1b1a831c1b041c,0x8c39391a8b1a8a1a,0x831c0404048d0404,0x404044a39394403,0x41c1c1c1c1c1c04,0x1c391c0404047b04,0x404041c040439]) n62_cfg n62_l5 n62_len5 rfl (by decide +kernel)
def n62_d6 : List (List Nat) := (n62_d6_0 ++ n62_d6_1)
theorem n62_l6 : LevelN true n62_T 6 n62_d6 := (LevelN_append n62_l6_0 n62_l6_1)
def n62_x6 := toC16 n62_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_len6 : 19 = n62_d6.length := by decide +kernel
def n62_d7_0 : List (List Nat) := [[w175,w219,w238,w294,w346]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_l7_0 : LevelN true n62_T 7 n62_d7_0 :=
  levelStep_fast (nl := 19) (nx := n62_x6) (hintWords 128 9 [0x4004081027e850be,0x478c70e45890e141,0x4a43241020520102,0x2040812138865a1,0x1c9d341020530102,0x14279c]) n62_cfg n62_l6 n62_len6 rfl (by decide +kernel)
def n62_d7 : List (List Nat) := n62_d7_0
theorem n62_l7 : LevelN true n62_T 7 n62_d7 := n62_l7_0
def n62_x7 := toC16 n62_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_len7 : 1 = n62_d7.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_L : LowN true n62_R n62_T 8 :=
  lowSearch n62_B n62_l7 (by decide +kernel)

def n63_T : Nat := 0x5588fcfc54fcfcfc
def n63_R : List Nat := [0,1,2,3,4,5]
def n63_E : List (Nat × Nat × Nat) := [(0,26,27),(1,0,2),(2,0,4),(3,19,27),(4,11,27),(5,18,50)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_B : baseOK n63_T n63_R n63_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_s0 : SliceProp true n63_R n63_T (0x5555555555555555,5,[1,2,3,4,5],false) :=
  mkSlice (w := 0) n63_B n15_B n15_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_s1 : SliceProp true n63_R n63_T (0xaaaaaaaaaaaaaaaa,5,[1,2,3,4,5],false) :=
  mkSlice (w := 1) n63_B n26_B n26_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_s2 : SliceProp true n63_R n63_T (0x3333333333333333,7,[0,2,3,4,5],false) :=
  mkSlice (w := 0) n63_B n38_B n38_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_s3 : SliceProp true n63_R n63_T (0xc0c0c0c0c0c0c0c,5,[0,3,4,5],true) :=
  mkSlice (w := 2) n63_B n42_B n42_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_s4 : SliceProp true n63_R n63_T (0xf0f0f0f0f0f0f0f,8,[0,1,3,4,5],false) :=
  mkSlice (w := 0) n63_B n48_B n48_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_s5 : SliceProp true n63_R n63_T (0xf0f0f0f0f0f0f0f0,6,[0,1,3,4,5],true) :=
  mkSlice (w := 4) n63_B n53_B n53_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_s6 : SliceProp true n63_R n63_T (0xff00ff00ff00ff,5,[0,1,2,4,5],false) :=
  mkSlice (w := 0) n63_B n55_B n55_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_s7 : SliceProp true n63_R n63_T (0xff00ff00ff00ff00,5,[0,1,2,4,5],false) :=
  mkSlice (w := 8) n63_B n59_B n59_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_s8 : SliceProp true n63_R n63_T (0xffff0000ffff0000,8,[0,1,2,3,5],false) :=
  mkSlice (w := 16) n63_B n60_B n60_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_s9 : SliceProp true n63_R n63_T (0xffffffff00000000,8,[0,1,2,3,4],false) :=
  mkSlice (w := 32) n63_B n62_B n62_L (by decide +kernel)
def n63_Z : List SliceD := [(0x5555555555555555,5,[1,2,3,4,5],false),(0xaaaaaaaaaaaaaaaa,5,[1,2,3,4,5],false),(0x3333333333333333,7,[0,2,3,4,5],false),(0xc0c0c0c0c0c0c0c,5,[0,3,4,5],true),(0xf0f0f0f0f0f0f0f,8,[0,1,3,4,5],false),(0xf0f0f0f0f0f0f0f0,6,[0,1,3,4,5],true),(0xff00ff00ff00ff,5,[0,1,2,4,5],false),(0xff00ff00ff00ff00,5,[0,1,2,4,5],false),(0xffff0000ffff0000,8,[0,1,2,3,5],false),(0xffffffff00000000,8,[0,1,2,3,4],false)]
theorem n63_Z_ok : ∀ s ∈ n63_Z, SliceProp true n63_R n63_T s := by
  simp only [n63_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact n63_s0
  · exact n63_s1
  · exact n63_s2
  · exact n63_s3
  · exact n63_s4
  · exact n63_s5
  · exact n63_s6
  · exact n63_s7
  · exact n63_s8
  · exact n63_s9
def n63_C : List (Nat × List (Nat × Nat × Nat)) := [(4,[(0,0,2)]),(4,[(2,0,2)]),(4,[(0,0,3)]),(4,[(3,0,3)]),(4,[]),(4,[(0,2,3)]),(4,[(3,2,3)]),(4,[(0,0,1)]),(4,[(1,0,1)]),(4,[(2,0,1)]),(4,[(3,0,1)]),(4,[(1,0,2)]),(4,[(3,0,2)]),(4,[(0,1,2)]),(4,[(1,1,2)]),(4,[(2,1,2)]),(4,[(3,1,2)]),(2,[]),(3,[]),(2,[(2,0,2)]),(9,[(1,0,1)]),(2,[(0,0,2),(2,4,5)]),(4,[(0,0,2),(3,0,1)]),(1,[]),(0,[]),(2,[(0,0,2)]),(4,[(0,0,2),(2,0,2)]),(5,[(0,0,2)]),(9,[(1,0,1),(3,3,5)]),(4,[(1,0,1),(2,0,2)]),(8,[(1,0,1),(0,0,3)]),(9,[(1,0,1),(0,0,3)]),(8,[(0,0,3),(1,0,1)]),(9,[(0,0,3),(1,0,1)]),(4,[(0,0,2),(2,0,1)]),(4,[(0,0,2),(1,0,1)]),(8,[(0,0,3)]),(9,[(0,0,3)]),(2,[(2,0,2),(1,1,5)]),(4,[(1,0,1),(0,2,5)]),(4,[(2,0,2),(0,0,2)]),(4,[(1,0,1),(0,0,2)]),(8,[(1,0,1),(2,0,3)]),(4,[(2,0,2),(3,0,1)]),(4,[(2,0,2),(1,0,1)]),(8,[(2,0,3),(1,0,1)]),(9,[(2,0,3),(1,0,1)]),(4,[(2,0,2),(2,0,1)]),(8,[(2,0,3)]),(9,[(2,0,3)]),(8,[(1,0,1)]),(4,[(0,1,2),(1,0,5)]),(4,[(3,0,2),(0,1,5)]),(8,[(1,0,1),(0,3,5)]),(4,[(0,0,2),(1,1,5)]),(4,[(0,0,2),(3,1,5)]),(4,[(3,0,2),(3,1,5)]),(8,[]),(9,[(1,0,1),(0,3,5)]),(9,[]),(6,[]),(3,[(3,1,3)]),(6,[(0,3,4)]),(4,[(2,1,2),(1,0,5)]),(4,[(1,0,2),(2,1,5)]),(4,[(2,0,2),(1,1,5)]),(4,[(2,0,2),(3,1,5)]),(7,[]),(4,[(1,0,1),(3,2,5)]),(5,[]),(4,[(1,0,2),(1,1,5)]),(8,[(1,0,1),(3,3,5)]),(4,[(2,1,2),(2,0,5)]),(4,[(2,0,2),(0,1,5)]),(8,[(2,0,1),(1,3,5)]),(2,[(1,0,2)]),(4,[(2,0,1),(1,2,5)]),(0,[(1,0,1)]),(9,[(2,0,1),(1,3,5)]),(7,[(1,1,2)]),(2,[(2,0,4)]),(4,[(0,2,4),(2,1,5)]),(2,[(0,0,4),(1,2,5)]),(4,[(1,0,2),(3,1,5)]),(2,[(3,0,2)]),(4,[(0,0,2),(0,1,5)]),(4,[(0,1,2),(2,0,5)]),(8,[(2,0,1),(2,3,5)]),(4,[(3,0,2),(1,1,5)]),(4,[(2,0,1),(2,2,5)]),(9,[(2,0,1),(2,3,5)]),(8,[(2,0,1)]),(9,[(2,0,1)]),(4,[(2,0,1),(2,0,2)]),(4,[(3,0,2),(0,0,1)]),(4,[(2,0,1),(0,0,2)]),(5,[(2,0,1)]),(8,[(1,1,2),(2,0,1)]),(9,[(1,1,2),(2,0,1)]),(8,[(2,0,1),(1,1,2)]),(9,[(2,0,1),(1,1,2)]),(4,[(0,0,2),(1,0,2)]),(8,[(0,0,3),(2,0,3)]),(9,[(0,0,3),(2,0,3)]),(4,[(2,0,2),(3,0,2)]),(8,[(2,0,3),(0,0,3)]),(9,[(2,0,3),(0,0,3)]),(9,[(2,0,3),(1,1,2)]),(2,[(2,0,2),(0,0,2)]),(4,[(0,0,2),(2,1,5)]),(9,[(0,0,3),(1,1,5)]),(2,[(0,0,2),(1,0,2)]),(2,[(0,0,2),(1,4,5)]),(9,[(1,1,2),(2,1,3)]),(0,[(1,0,1),(0,3,4)]),(4,[(0,0,2),(1,1,2)]),(4,[(0,0,2),(2,1,2)]),(3,[(0,0,1)]),(4,[(0,0,2),(3,0,2)]),(8,[(0,0,3),(3,0,3)]),(9,[(0,0,3),(3,0,3)]),(4,[(3,0,2),(2,0,2)]),(8,[(3,0,3),(0,0,3)]),(9,[(3,0,3),(0,0,3)]),(2,[(3,0,2),(0,0,2)]),(4,[(3,0,2),(0,0,2)]),(4,[(0,0,2),(1,4,5)]),(9,[(2,0,2),(0,3,5)]),(4,[(0,0,2),(2,4,5)]),(8,[(0,0,3),(2,4,5)]),(9,[(1,0,3),(0,0,3)]),(9,[(0,0,3),(1,0,3)]),(0,[(0,3,4)]),(9,[(0,0,3),(3,0,1)]),(9,[(0,0,3),(2,1,3)]),(9,[(1,1,2),(0,0,3)]),(9,[(1,0,3)]),(4,[(1,0,2),(2,0,2)]),(8,[(1,0,3),(0,0,3)]),(8,[(0,0,3),(1,0,3)]),(4,[(1,0,2),(3,0,2)]),(9,[(1,1,2),(1,0,3)]),(2,[(1,0,2),(0,0,2)]),(4,[(1,0,2),(0,0,2)]),(2,[(0,0,2),(0,1,5)]),(2,[(0,0,2),(2,1,5)]),(2,[(0,0,2),(0,3,5)]),(2,[(0,0,2),(2,3,5)]),(2,[(0,0,2),(0,3,4)]),(2,[(2,3,4),(0,0,2)]),(2,[(0,0,2),(2,0,2)]),(9,[(1,1,2),(2,0,3)]),(9,[(1,1,2)]),(4,[(0,0,1),(0,2,5)]),(4,[(3,0,1),(2,2,5)]),(8,[(1,1,2),(0,0,3)]),(8,[(1,1,2)]),(4,[(1,1,2),(0,0,5)]),(4,[(0,0,2),(0,0,1)]),(2,[(0,0,1)]),(9,[(1,1,2),(0,0,5)]),(2,[(0,0,1),(0,0,2)]),(2,[(3,0,1)]),(9,[(1,1,2),(3,0,5)]),(2,[(3,0,1),(0,0,2)]),(8,[(0,0,3),(1,1,2)]),(9,[(0,0,3),(1,1,2)]),(9,[(1,1,2),(1,1,3)]),(4,[(1,1,2),(2,0,2)]),(7,[(1,1,2),(1,0,4)]),(2,[(0,0,2),(0,4,5)]),(3,[(3,0,3),(0,0,1)]),(2,[(0,1,2)]),(9,[(1,1,2),(0,3,5)]),(2,[(0,0,2),(0,1,2)]),(2,[(2,1,2)]),(9,[(1,1,2),(3,3,5)]),(2,[(2,1,2),(0,0,2)]),(9,[(1,1,3)]),(9,[(1,1,3),(3,0,5)]),(2,[(0,0,2),(3,0,2)]),(9,[(0,0,1),(3,3,5)]),(8,[(1,1,3),(0,0,3)]),(9,[(1,1,3),(0,0,3)]),(9,[(3,0,1),(1,3,5)]),(8,[(0,0,3),(1,1,3)]),(9,[(0,0,3),(1,1,3)]),(4,[(0,0,2),(3,1,2)]),(8,[(0,0,3),(3,1,3)]),(9,[(0,0,3),(3,1,3)]),(4,[(3,1,2),(2,0,2)]),(8,[(3,1,3),(0,0,3)]),(9,[(3,1,3),(0,0,3)]),(4,[(3,1,2),(0,0,2)]),(8,[(0,0,3),(1,1,5)]),(9,[(0,0,3),(3,1,5)]),(9,[(0,0,3),(2,1,5)]),(3,[(0,0,1),(3,0,3)]),(0,[(0,3,4),(1,0,1)]),(0,[(2,3,4),(1,0,1)]),(4,[(0,0,1),(3,2,5)]),(4,[(0,0,1),(0,0,2)]),(5,[(2,0,2)]),(4,[(3,0,1),(2,0,2)]),(2,[(0,0,2),(3,0,1)]),(4,[(3,0,1),(0,0,2)]),(8,[(1,0,3),(2,0,3)]),(8,[(2,0,3),(1,0,3)]),(9,[(2,0,3),(1,0,3)]),(2,[(2,0,2),(2,1,5)]),(3,[(2,0,1)]),(4,[(2,0,2),(1,0,2)]),(8,[(1,0,3),(3,0,3)]),(4,[(3,0,2),(1,0,2)]),(9,[(3,0,3),(1,0,3)]),(8,[(3,0,3),(1,0,3)]),(8,[(1,0,3)]),(4,[(0,0,1),(2,0,2)]),(2,[(3,0,1),(2,2,5)]),(4,[(3,1,2),(1,0,5)]),(8,[(1,1,2),(1,0,3)]),(4,[(1,0,2),(0,1,5)]),(4,[(2,0,2),(2,1,5)]),(2,[(2,1,2),(2,0,5)]),(4,[(3,0,1),(1,2,5)]),(4,[(2,0,2),(0,1,2)]),(4,[(2,0,2),(3,1,2)]),(8,[(2,0,3),(1,2,5)]),(9,[(2,0,3),(1,2,5)]),(0,[(3,0,1)]),(8,[(3,0,3),(2,0,3)]),(8,[(2,0,3),(3,0,3)]),(9,[(2,0,3),(3,0,3)]),(9,[(3,0,3),(2,0,3)]),(4,[(2,1,2),(0,0,5)]),(3,[(2,0,1),(1,0,3)]),(8,[(1,1,2),(2,0,3)]),(4,[(3,1,2),(2,0,5)]),(2,[(2,0,2),(0,0,1)]),(2,[(2,0,2),(3,0,1)]),(8,[(2,0,3),(1,1,2)]),(4,[(1,1,2),(0,0,2)]),(3,[(2,0,1),(2,2,4)]),(4,[(2,0,2),(2,1,2)]),(8,[(1,1,3),(2,0,3)]),(8,[(2,0,3),(1,1,3)]),(9,[(2,0,3),(1,1,3)]),(4,[(2,0,2),(1,1,2)]),(8,[(3,1,3),(2,0,3)]),(8,[(2,0,3),(3,1,3)]),(9,[(2,0,3),(3,1,3)]),(8,[(2,0,3),(1,1,5)]),(9,[(2,0,3),(1,1,5)]),(2,[(2,0,2),(0,1,5)]),(4,[(2,0,2),(2,3,5)]),(4,[(2,0,2),(3,0,3)]),(4,[(2,0,2),(1,0,4)]),(2,[(0,0,1),(2,0,2)]),(4,[(2,0,2),(0,0,1)]),(2,[(3,0,1),(2,0,2)]),(4,[(3,0,2),(2,1,5)]),(8,[(3,0,3)]),(9,[(3,0,3)]),(2,[(3,0,2),(0,1,5)]),(2,[(3,0,2),(2,1,5)]),(8,[(1,1,2),(3,0,3)]),(9,[(1,1,2),(3,0,3)]),(4,[(1,1,2),(3,0,5)]),(8,[(3,0,3),(1,1,2)]),(9,[(3,0,3),(1,1,2)]),(2,[(3,0,2),(0,1,2)]),(2,[(2,1,2),(3,0,2)]),(4,[(3,0,1),(0,0,1)]),(4,[(0,0,1),(2,2,5)]),(8,[(1,1,2),(0,0,5)]),(4,[(0,0,1),(3,0,1)]),(2,[(3,0,1),(0,0,1)]),(4,[(0,0,1),(0,2,3)]),(3,[(0,1,2),(0,2,3)]),(4,[(3,2,3),(0,0,1)]),(4,[(0,0,1),(0,3,4)]),(4,[(2,3,4),(0,0,1)]),(2,[(0,0,1),(0,2,5)]),(4,[(0,0,1),(3,1,2)]),(2,[(0,0,1),(3,2,5)]),(4,[(0,0,1),(1,1,2)]),(2,[(3,0,1),(1,2,5)]),(8,[(1,1,2),(3,0,5)]),(2,[(3,0,1),(0,1,2)]),(4,[(0,1,2),(1,0,1)]),(4,[(0,1,2),(3,0,1)]),(2,[(0,1,2),(3,0,1)]),(4,[(3,0,1),(0,1,2)]),(4,[(0,1,2),(1,4,5)]),(4,[(0,1,2),(2,4,5)]),(4,[(3,0,1),(1,1,2)]),(3,[(1,0,3),(2,0,1)]),(5,[(1,1,2)]),(4,[(0,0,1),(1,2,5)]),(2,[(3,2,3),(2,0,5)]),(2,[(3,2,4),(2,0,5)]),(4,[(3,0,4),(2,1,5)]),(2,[(1,2,4)]),(2,[(1,0,4),(1,2,4)]),(9,[(1,1,3),(0,0,5)]),(3,[(3,0,3)]),(2,[(1,2,4),(1,0,4)]),(5,[(1,1,2),(0,0,5)]),(3,[(3,0,2)]),(4,[(0,0,3),(0,1,5)]),(4,[(0,0,3),(2,1,5)]),(3,[(0,0,2)]),(2,[(0,2,3),(0,0,5)]),(3,[(0,2,3),(0,0,2)]),(3,[(0,0,2),(0,2,3)]),(3,[(0,1,2),(3,0,2)]),(2,[(0,0,2),(3,2,3)]),(2,[(0,0,2),(1,2,3)]),(4,[(3,0,3),(0,1,5)]),(4,[(3,0,3),(2,1,5)]),(3,[(3,0,2),(0,1,2)]),(2,[(0,0,2),(3,2,4)]),(3,[(1,0,3)]),(3,[(1,0,3),(0,2,4)]),(0,[(3,3,4),(1,0,1)]),(2,[(0,0,2),(1,2,4)]),(4,[(0,2,3),(0,0,1)]),(4,[(0,2,3),(3,0,1)]),(2,[(0,0,2),(3,3,5)]),(3,[(0,1,2)]),(3,[(0,2,3),(0,1,2)]),(2,[(3,0,3),(2,2,5)]),(2,[(0,0,2),(0,2,3)]),(3,[(3,1,2)]),(4,[(3,2,3),(3,0,1)]),(2,[(1,0,4),(0,2,5)]),(2,[(0,0,2),(3,4,5)]),(4,[(0,3,4),(0,0,1)]),(4,[(0,3,4),(3,0,1)]),(2,[(0,3,4),(0,0,2)]),(3,[(0,2,3)]),(2,[(0,0,2),(2,3,4)]),(4,[(2,3,4),(3,0,1)]),(3,[(2,2,3)]),(8,[(1,1,2),(1,1,3)]),(8,[(1,1,3),(1,1,2)]),(9,[(1,1,3),(1,1,2)]),(2,[(0,1,2),(2,0,5)]),(8,[(1,1,2),(0,3,5)]),(4,[(2,1,2),(0,1,2)]),(2,[(0,1,2),(2,4,5)]),(5,[(3,2,4)]),(4,[(0,1,2),(2,1,2)]),(2,[(2,1,2),(0,1,2)]),(4,[(2,1,2),(0,0,3)]),(4,[(2,1,2),(3,0,3)]),(3,[(1,1,3)]),(7,[(1,1,2),(1,4,5)]),(3,[(1,1,3),(0,2,4)]),(4,[(2,1,2),(0,3,4)]),(4,[(2,3,4),(2,1,2)]),(2,[(0,1,2),(0,0,5)]),(4,[(0,1,2),(2,0,1)]),(2,[(0,1,2),(3,0,5)]),(2,[(2,1,2),(1,0,5)]),(8,[(1,1,2),(3,3,5)]),(4,[(2,1,2),(2,0,1)]),(4,[(2,1,2),(1,0,1)]),(8,[(1,1,3),(0,0,5)]),(7,[(1,0,4)]),(0,[(2,3,4)]),(8,[(1,1,3),(3,0,5)]),(8,[(1,1,3)]),(8,[(3,1,3),(1,0,5)]),(9,[(3,1,3),(1,0,5)]),(8,[(3,1,3),(2,0,5)]),(9,[(3,1,3),(2,0,5)]),(8,[(3,1,3)]),(9,[(3,1,3)])]
def n63_t : Tabs := (n63_C.map (mkCut true n63_Z),[],[[]],[2,4,11,13,18,19,20,21,26,28,34,36,37,51,55,56],[0,1,8,9,16,24,27,29,31,40,50,52,53,54,59,63])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_tp : TabsP true n63_R n63_T n63_t :=
  mkTabsP (cutsGood n63_Z_ok (by decide +kernel)) (by decide +kernel)
def n63_PM : List Nat := [4,16,0x800,0x2000,0x40000,0x80000,0x100000,0x200000,0x4000000,0x10000000,0x400000000,0x1000000000,0x2000000000,0x8000000000000,0x80000000000000,0x100000000000000]
def n63_QM : List Nat := [1,2,0x100,0x200,0x10000,0x1000000,0x8000000,0x20000000,0x80000000,0x10000000000,0x4000000000000,0x10000000000000,0x20000000000000,0x40000000000000,0x800000000000000,0x8000000000000000]
def n63_C16 := toC16 n63_t.cuts
def n63_K16 := toC16 (n63_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_cfg : DagCfg true n63_R n63_T n63_E n63_t 379 379 65535 16 16 65536 0x1000100010001000100010001000100010001000100010001000100010001 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n63_PM n63_QM n63_C16 n63_K16 := mkDagCfg n63_B n63_tp (by decide +kernel)
def n63_d1_0 : List (List Nat) := [[w197,w277],[w71,w97],[w187,w277],[w269,w343],[w153,w313],[w149,w286],[w40,w107],[w186,w277]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l1_0 : LevelN true n63_T 1 n63_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n63_cfg (LevelN_nil true n63_T 0) rfl rfl (by decide +kernel)
def n63_d1 : List (List Nat) := n63_d1_0
theorem n63_l1 : LevelN true n63_T 1 n63_d1 := n63_l1_0
def n63_x1 := toC16 n63_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_len1 : 8 = n63_d1.length := by decide +kernel
def n63_d2_0 : List (List Nat) := [[w84,w277,w341],[w197,w219,w238],[w72,w97,w361],[w74,w97,w346],[w97,w213,w338],[w71,w154,w277],[w198,w277,w346],[w26,w277,w341],[w277,w315,w346],[w189,w277,w346],[w130,w185,w277],[w14,w96,w130]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l2_0 : LevelN true n63_T 2 n63_d2_0 :=
  levelStep_fast (nl := 8) (nx := n63_x1) (hintWords 512 7 [0x5f2f77cbe5f2f77b,0x18cc6be9c8e57b]) n63_cfg n63_l1 n63_len1 rfl (by decide +kernel)
def n63_d2_1 : List (List Nat) := [[w22,w268,w343],[w62,w268,w343],[w277,w322,w343],[w153,w321,w346],[w277,w324,w343],[w130,w183,w277],[w277,w323,w343],[w277,w320,w346],[w277,w319,w342],[w277,w317,w346],[w277,w323,w342],[w149,w294,w342]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l2_1 : LevelN true n63_T 2 n63_d2_1 :=
  levelStep_fast (nl := 8) (nx := n63_x1) (hintWords 512 7 [0x1c98d7f393198d7e,0x600e472391c8e4c6]) n63_cfg n63_l1 n63_len1 rfl (by decide +kernel)
def n63_d2_2 : List (List Nat) := [[w277,w318,w342],[w107,w277,w286],[w40,w167,w342],[w188,w277,w346],[w192,w277,w321]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l2_2 : LevelN true n63_T 2 n63_d2_2 :=
  levelStep_fast (nl := 8) (nx := n63_x1) (hintWords 512 7 [0x60b0581c09cb0072]) n63_cfg n63_l1 n63_len1 rfl (by decide +kernel)
def n63_d2 : List (List Nat) := (n63_d2_0 ++ (n63_d2_1 ++ n63_d2_2))
theorem n63_l2 : LevelN true n63_T 2 n63_d2 := (LevelN_append n63_l2_0 (LevelN_append n63_l2_1 n63_l2_2))
def n63_x2 := toC16 n63_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_len2 : 29 = n63_d2.length := by decide +kernel
def n63_d3_0 : List (List Nat) := [[w114,w219,w238,w341],[w113,w219,w238,w341],[w162,w219,w238,w341],[w164,w219,w238,w341],[w115,w219,w277,w341],[w63,w115,w219,w341],[w84,w219,w238,w341],[w134,w219,w238,w341],[w112,w219,w238,w341],[w161,w219,w238,w341],[w97,w213,w346,w361],[w97,w219,w331,w338]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l3_0 : LevelN true n63_T 3 n63_d3_0 :=
  levelStep_fast (nl := 29) (nx := n63_x2) (hintWords 512 7 [0x5feff7ebedeef97b]) n63_cfg n63_l2 n63_len2 rfl (by decide +kernel)
def n63_d3_1 : List (List Nat) := [[w154,w213,w277,w338],[w85,w277,w331,w341],[w156,w213,w277,w341],[w73,w156,w277,w346],[w25,w196,w277,w346],[w70,w164,w277,w346],[w219,w268,w277,w341],[w69,w277,w305,w369],[w219,w277,w305,w341],[w196,w277,w307,w346],[w31,w69,w277,w341],[w96,w270,w346,w361]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l3_1 : LevelN true n63_T 3 n63_d3_1 :=
  levelStep_fast (nl := 29) (nx := n63_x2) (hintWords 512 7 [0x1c0e181bddef017f,0x7238608e072]) n63_cfg n63_l2 n63_len2 rfl (by decide +kernel)
def n63_d3_2 : List (List Nat) := [[w96,w133,w263,w346],[w219,w277,w304,w341],[w116,w175,w277,w341],[w97,w175,w336,w338],[w31,w277,w336,w341],[w109,w156,w277,w346],[w46,w156,w277,w346],[w56,w277,w308,w346],[w70,w277,w280,w346],[w95,w133,w277,w346],[w131,w185,w277,w361],[w133,w185,w277,w346]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l3_2 : LevelN true n63_T 3 n63_d3_2 :=
  levelStep_fast (nl := 29) (nx := n63_x2) (hintWords 512 7 [0x1c30983391c8e472,0x4dc29370a4d]) n63_cfg n63_l2 n63_len2 rfl (by decide +kernel)
def n63_d3_3 : List (List Nat) := [[w135,w185,w277,w338],[w94,w96,w219,w338],[w28,w70,w277,w346],[w96,w139,w346,w361],[w14,w96,w131,w361],[w14,w96,w133,w346],[w14,w96,w135,w338],[w96,w136,w346,w361],[w6,w96,w133,w346],[w96,w130,w277,w346],[w96,w137,w277,w346],[w70,w277,w311,w346]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l3_3 : LevelN true n63_T 3 n63_d3_3 :=
  levelStep_fast (nl := 29) (nx := n63_x2) (hintWords 512 7 [0x31b0c4dc31358d85,0x3861b0b86]) n63_cfg n63_l2 n63_len2 rfl (by decide +kernel)
def n63_d3_4 : List (List Nat) := [[w219,w277,w283,w341],[w70,w277,w282,w346],[w92,w97,w219,w338],[w85,w92,w277,w341],[w268,w336,w343,w361],[w70,w268,w294,w343],[w43,w219,w268,w343],[w70,w182,w268,w346],[w22,w31,w277,w343],[w31,w70,w278,w343],[w70,w277,w312,w346],[w27,w70,w277,w343]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l3_4 : LevelN true n63_T 3 n63_d3_4 :=
  levelStep_fast (nl := 29) (nx := n63_x2) (hintWords 512 7 [0x61f0f87391c8e072,0x72269cb0e72]) n63_cfg n63_l2 n63_len2 rfl (by decide +kernel)
def n63_d3_5 : List (List Nat) := [[w31,w70,w268,w343],[w219,w268,w277,w339],[w63,w173,w268,w338],[w63,w268,w343,w361],[w70,w267,w277,w346],[w219,w268,w275,w343],[w70,w268,w277,w343],[w70,w175,w268,w343],[w29,w92,w219,w338],[w133,w192,w277,w294],[w133,w153,w263,w346],[w70,w277,w310,w346]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l3_5 : LevelN true n63_T 3 n63_d3_5 :=
  levelStep_fast (nl := 29) (nx := n63_x2) (hintWords 512 7 [0x623138826e20e472,0x1371472]) n63_cfg n63_l2 n63_len2 rfl (by decide +kernel)
def n63_d3_6 : List (List Nat) := [[w27,w70,w277,w340],[w70,w277,w302,w346],[w70,w277,w304,w343],[w131,w183,w277,w361],[w133,w183,w277,w346],[w135,w183,w277,w338],[w99,w133,w277,w346],[w136,w184,w346,w361],[w130,w184,w277,w346],[w137,w184,w277,w346],[w70,w277,w303,w346],[w70,w277,w304,w344]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l3_6 : LevelN true n63_T 3 n63_d3_6 :=
  levelStep_fast (nl := 29) (nx := n63_x2) (hintWords 512 7 [0x137184dc662ce072,0x6318d8c]) n63_cfg n63_l2 n63_len2 rfl (by decide +kernel)
def n63_d3_7 : List (List Nat) := [[w107,w175,w277,w287],[w110,w277,w292,w346],[w110,w277,w294,w343],[w110,w175,w277,w314],[w110,w159,w277,w346],[w42,w165,w277,w338],[w165,w277,w287,w338],[w16,w165,w294,w338],[w171,w277,w294,w361],[w167,w277,w287,w352],[w107,w167,w277,w287],[w108,w277,w287,w370]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l3_7 : LevelN true n63_T 3 n63_d3_7 :=
  levelStep_fast (nl := 29) (nx := n63_x2) (hintWords 512 7 [0x1c18d8e54e34e0c6]) n63_cfg n63_l2 n63_len2 rfl (by decide +kernel)
def n63_d3_8 : List (List Nat) := [[w108,w277,w294,w342],[w108,w166,w277,w294],[w108,w110,w277,w287],[w1,w277,w319,w346],[w107,w159,w277,w346],[w107,w108,w277,w287],[w1,w108,w277,w287],[w108,w277,w287,w338],[w9,w108,w277,w287],[w108,w277,w293,w361],[w148,w294,w346,w370],[w110,w277,w294,w342]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l3_8 : LevelN true n63_T 3 n63_d3_8 :=
  levelStep_fast (nl := 29) (nx := n63_x2) (hintWords 512 7 [0x3198d9063e3f218f,0x322c7]) n63_cfg n63_l2 n63_len2 rfl (by decide +kernel)
def n63_d3_9 : List (List Nat) := [[w167,w277,w287,w342],[w42,w167,w277,w342],[w167,w277,w292,w342],[w44,w167,w277,w342],[w277,w294,w325,w342],[w107,w277,w294,w342],[w15,w167,w294,w342],[w167,w277,w286,w342],[w41,w167,w277,w342],[w110,w167,w277,w314],[w16,w167,w287,w361],[w167,w277,w287,w353]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l3_9 : LevelN true n63_T 3 n63_d3_9 :=
  levelStep_fast (nl := 29) (nx := n63_x2) (hintWords 512 7 [0x64f2472391c8e472,0x1c95272cae50e594]) n63_cfg n63_l2 n63_len2 rfl (by decide +kernel)
def n63_d3_10 : List (List Nat) := [[w16,w167,w287,w338],[w172,w277,w287,w361],[w167,w277,w293,w338],[w37,w173,w219,w358],[w46,w146,w277,w346],[w45,w70,w277,w343],[w133,w192,w263,w277]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l3_10 : LevelN true n63_T 3 n63_d3_10 :=
  levelStep_fast (nl := 29) (nx := n63_x2) (hintWords 512 7 [0x65ce596]) n63_cfg n63_l2 n63_len2 rfl (by decide +kernel)
def n63_d3 : List (List Nat) := (((n63_d3_0 ++ n63_d3_1) ++ (n63_d3_2 ++ (n63_d3_3 ++ n63_d3_4))) ++ ((n63_d3_5 ++ (n63_d3_6 ++ n63_d3_7)) ++ (n63_d3_8 ++ (n63_d3_9 ++ n63_d3_10))))
theorem n63_l3 : LevelN true n63_T 3 n63_d3 := (LevelN_append (LevelN_append (LevelN_append n63_l3_0 n63_l3_1) (LevelN_append n63_l3_2 (LevelN_append n63_l3_3 n63_l3_4))) (LevelN_append (LevelN_append n63_l3_5 (LevelN_append n63_l3_6 n63_l3_7)) (LevelN_append n63_l3_8 (LevelN_append n63_l3_9 n63_l3_10))))
def n63_x3 := toC16 n63_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_len3 : 127 = n63_d3.length := by decide +kernel
def n63_d4_0 : List (List Nat) := [[w57,w173,w219,w238,w294],[w57,w173,w219,w232,w238],[w58,w175,w219,w231,w238],[w58,w59,w173,w219,w238],[w173,w277,w294,w297,w338],[w103,w277,w294,w295,w361],[w175,w277,w287,w297,w338],[w175,w277,w294,w295,w338],[w175,w235,w277,w294,w341],[w114,w219,w238,w346,w369],[w119,w156,w219,w238,w327],[w120,w155,w219,w238,w331]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l4_0 : LevelN true n63_T 4 n63_d4_0 :=
  levelStep_fast (nl := 127) (nx := n63_x3) (hintWords 512 7 [0xbd9c4e472]) n63_cfg n63_l3 n63_len3 rfl (by decide +kernel)
def n63_d4_1 : List (List Nat) := [[w120,w122,w219,w238,w327],[w122,w175,w277,w300,w346],[w119,w173,w219,w277,w294],[w119,w175,w219,w277,w287],[w162,w175,w219,w238,w338],[w115,w175,w220,w346,w361],[w162,w219,w238,w294,w338],[w115,w220,w294,w346,w361],[w115,w219,w238,w331,w341],[w113,w219,w238,w346,w369],[w120,w162,w219,w238,w361],[w162,w219,w238,w346,w369]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l4_1 : LevelN true n63_T 4 n63_d4_1 :=
  levelStep_fast (nl := 127) (nx := n63_x3) (hintWords 512 7 [0x2fb7c]) n63_cfg n63_l3 n63_len3 rfl (by decide +kernel)
def n63_d4_2 : List (List Nat) := [[w156,w162,w219,w238,w338],[w2,w115,w219,w238,w346],[w115,w219,w238,w341,w361],[w164,w219,w238,w346,w369],[w115,w219,w277,w346,w369],[w63,w115,w219,w346,w369],[w115,w219,w238,w341,w346],[w115,w219,w238,w341,w369],[w115,w219,w238,w341],[w19,w115,w219,w238,w369],[w115,w219,w238,w346,w351],[w162,w219,w238,w327,w361]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l4_2 : LevelN true n63_T 4 n63_d4_2 :=
  levelStep_fast (nl := 127) (nx := n63_x3) (hintWords 512 7 [0x5f3017f385faf684,0x6130782c0dfaf77d,0x42213017f]) n63_cfg n63_l3 n63_len3 rfl (by decide +kernel)
def n63_d4_3 : List (List Nat) := [[w162,w219,w238,w331,w338],[w115,w219,w238,w327,w338],[w96,w219,w271,w346,w361],[w97,w219,w331,w346,w361],[w154,w219,w277,w331,w338],[w120,w219,w277,w327,w361],[w85,w277,w331,w346,w369],[w156,w219,w277,w331,w341],[w156,w215,w277,w346,w361],[w196,w277,w331,w346,w361],[w156,w214,w277,w346,w361],[w25,w70,w156,w277,w346]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l4_3 : LevelN true n63_T 4 n63_d4_3 :=
  levelStep_fast (nl := 127) (nx := n63_x3) (hintWords 512 7 [0x6231070c3e1b0d85,0x6303219c5e2b137f,0x18b]) n63_cfg n63_l3 n63_len3 rfl (by decide +kernel)
def n63_d4_4 : List (List Nat) := [[w156,w219,w277,w327,w338],[w164,w219,w277,w346,w361],[w96,w219,w268,w346,w361],[w219,w268,w277,w346,w369],[w120,w219,w277,w305,w361],[w219,w277,w305,w346,w369],[w69,w156,w277,w305,w361],[w156,w219,w277,w305,w338],[w70,w156,w277,w307,w346],[w31,w69,w277,w346,w369],[w31,w196,w277,w346,w361],[w31,w219,w277,w346,w351]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l4_4 : LevelN true n63_T 4 n63_d4_4 :=
  levelStep_fast (nl := 127) (nx := n63_x3) (hintWords 512 7 [0x671f8e38634e18c,0x6471c4d4b867218e,0x1ace590]) n63_cfg n63_l3 n63_len3 rfl (by decide +kernel)
def n63_d4_5 : List (List Nat) := [[w34,w96,w150,w346,w361],[w96,w135,w263,w346,w361],[w219,w277,w304,w346,w369],[w116,w175,w277,w346,w369],[w97,w175,w336,w346,w361],[w154,w175,w277,w336,w338],[w120,w173,w277,w336,w361],[w120,w175,w277,w332,w361],[w156,w175,w277,w336,w341],[w156,w173,w277,w336,w338],[w156,w170,w277,w346,w361],[w93,w156,w336,w346,w361]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l4_5 : LevelN true n63_T 4 n63_d4_5 :=
  levelStep_fast (nl := 127) (nx := n63_x3) (hintWords 512 7 [0x1372a70ca1c32792,0x6572e4d269cb2d96,0x660e472]) n63_cfg n63_l3 n63_len3 rfl (by decide +kernel)
def n63_d4_6 : List (List Nat) := [[w277,w308,w336,w346,w361],[w156,w168,w277,w346,w361],[w156,w175,w277,w332,w338],[w52,w135,w156,w277,w346],[w116,w175,w219,w238,w341],[w120,w177,w219,w238,w361],[w156,w177,w219,w238,w338],[w102,w154,w219,w238,w338],[w102,w156,w219,w238,w341],[w120,w199,w219,w238,w361],[w156,w199,w219,w238,w338],[w120,w175,w233,w277,w361]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l4_6 : LevelN true n63_T 4 n63_d4_6 :=
  levelStep_fast (nl := 127) (nx := n63_x3) (hintWords 512 7 [0x2e32ab5cc9c82aa9,77]) n63_cfg n63_l3 n63_len3 rfl (by decide +kernel)
def n63_d4_7 : List (List Nat) := [[w235,w277,w308,w346,w361],[w156,w175,w233,w277,w338],[w122,w175,w196,w277,w346],[w120,w155,w175,w219,w277],[w219,w277,w280,w346,w361],[w96,w175,w219,w277,w341],[w95,w135,w277,w346,w361],[w135,w185,w277,w346,w361],[w175,w185,w219,w277,w338],[w96,w150,w216,w346,w361],[w96,w150,w218,w346,w361],[w96,w150,w219,w338,w346]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l4_7 : LevelN true n63_T 4 n63_d4_7 :=
  levelStep_fast (nl := 127) (nx := n63_x3) (hintWords 512 7 [0x1c8e59b63b14e59a,0x67c9b9ecee70e472,0x18d9f]) n63_cfg n63_l3 n63_len3 rfl (by decide +kernel)
def n63_d4_8 : List (List Nat) := [[w9,w96,w150,w219,w346],[w94,w96,w219,w346,w361],[w96,w173,w219,w277,w338],[w96,w152,w219,w346,w361],[w14,w96,w103,w219,w361],[w93,w96,w219,w346,w361],[w28,w219,w277,w346,w361],[w96,w151,w219,w346,w361],[w6,w96,w105,w219,w346],[w96,w175,w219,w346,w363],[w14,w96,w135,w346,w361],[w14,w96,w175,w219,w338]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l4_8 : LevelN true n63_T 4 n63_d4_8 :=
  levelStep_fast (nl := 127) (nx := n63_x3) (hintWords 512 7 [0x6889ac562e8741a0,0x1a56369749a3]) n63_cfg n63_l3 n63_len3 rfl (by decide +kernel)
def n63_d4_9 : List (List Nat) := [[w6,w96,w135,w346,w361],[w96,w135,w277,w338,w346],[w9,w96,w135,w277,w346],[w219,w277,w311,w346,w361],[w219,w277,w283,w346,w369],[w120,w190,w219,w277,w361],[w156,w190,w219,w277,w338],[w219,w277,w282,w346,w361],[w92,w97,w219,w346,w361],[w92,w154,w219,w277,w338],[w85,w92,w277,w346,w369],[w92,w156,w219,w277,w341]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l4_9 : LevelN true n63_T 4 n63_d4_9 :=
  levelStep_fast (nl := 127) (nx := n63_x3) (hintWords 512 7 [0x6ab53a5d467f4fa6,0x6b4e5ad26eb35670,0x1ae396af5c70]) n63_cfg n63_l3 n63_len3 rfl (by decide +kernel)
def n63_d4_10 : List (List Nat) := [[w34,w150,w268,w346,w361],[w52,w175,w219,w268,w346],[w173,w268,w336,w346,w361],[w103,w268,w336,w346,w361],[w268,w336,w346,w361,w371],[w70,w268,w294,w346,w371],[w43,w219,w268,w346,w371],[w219,w268,w294,w343,w361],[w3,w268,w336,w346,w361],[w47,w175,w268,w346,w361],[w175,w268,w332,w346,w361],[w175,w268,w334,w346,w361]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l4_10 : LevelN true n63_T 4 n63_d4_10 :=
  levelStep_fast (nl := 127) (nx := n63_x3) (hintWords 512 7 [0x6bf62ebd83af5eeb,0x13763b0]) n63_cfg n63_l3 n63_len3 rfl (by decide +kernel)
def n63_d4_11 : List (List Nat) := [[w43,w70,w175,w268,w346],[w104,w219,w268,w346,w361],[w175,w219,w268,w346,w349],[w182,w219,w268,w346,w361],[w173,w277,w305,w336,w361],[w175,w277,w305,w336,w338],[w31,w173,w277,w336,w338],[w31,w170,w277,w346,w361],[w31,w277,w335,w346,w361],[w31,w277,w336,w343,w361],[w31,w175,w277,w332,w338],[w31,w219,w278,w343,w361]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l4_11 : LevelN true n63_T 4 n63_d4_11 :=
  levelStep_fast (nl := 127) (nx := n63_x3) (hintWords 512 7 [0x1cb67af391cb65b2,0x1b4]) n63_cfg n63_l3 n63_len3 rfl (by decide +kernel)
def n63_d4_12 : List (List Nat) := [[w31,w64,w219,w343,w361],[w175,w219,w277,w309,w338],[w219,w277,w312,w346,w361],[w27,w219,w277,w343,w361],[w98,w219,w268,w346,w361],[w175,w219,w268,w346,w347],[w70,w175,w268,w346,w365],[w70,w175,w268,w307,w346],[w31,w70,w268,w346,w371],[w31,w219,w268,w343,w361],[w219,w268,w277,w346,w367],[w150,w216,w268,w346,w361]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l4_12 : LevelN true n63_T 4 n63_d4_12 :=
  levelStep_fast (nl := 127) (nx := n63_x3) (hintWords 512 7 [0x1cb6e4d689cb6db5,0x1b826edd8c72]) n63_cfg n63_l3 n63_len3 rfl (by decide +kernel)
def n63_d4_13 : List (List Nat) := [[w150,w218,w268,w346,w361],[w150,w219,w268,w338,w346],[w9,w150,w219,w268,w346],[w63,w173,w268,w346,w361],[w173,w219,w268,w277,w338],[w152,w219,w268,w346,w361],[w63,w103,w268,w346,w361],[w63,w268,w346,w361,w371],[w219,w267,w277,w346,w361],[w219,w268,w275,w346,w371],[w219,w268,w276,w346,w361],[w219,w268,w277,w343,w361]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l4_13 : LevelN true n63_T 4 n63_d4_13 :=
  levelStep_fast (nl := 127) (nx := n63_x3) (hintWords 512 7 [0x3af77ba75ee7724d,0x1bcdeee9d7bc]) n63_cfg n63_l3 n63_len3 rfl (by decide +kernel)
def n63_d4_14 : List (List Nat) := [[w3,w63,w268,w346,w361],[w175,w219,w265,w277,w338],[w176,w219,w268,w346,w361],[w175,w219,w268,w346,w363],[w219,w268,w285,w346,w361],[w63,w175,w268,w338,w346],[w9,w63,w175,w268,w346],[w175,w219,w268,w346,w355],[w11,w175,w219,w268,w346],[w70,w175,w268,w346,w371],[w175,w219,w268,w343,w361],[w21,w175,w219,w268,w361]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l4_14 : LevelN true n63_T 4 n63_d4_14 :=
  levelStep_fast (nl := 127) (nx := n63_x3) (hintWords 512 7 [0x1c8e5be269cb72eb,0x1be]) n63_cfg n63_l3 n63_len3 rfl (by decide +kernel)
def n63_d4_15 : List (List Nat) := [[w70,w105,w175,w268,w346],[w175,w268,w316,w346,w361],[w175,w222,w268,w346,w361],[w175,w268,w322,w346,w361],[w175,w217,w268,w346,w361],[w70,w175,w266,w268,w346],[w5,w70,w175,w268,w346],[w70,w175,w268,w338,w346],[w9,w70,w175,w268,w346],[w175,w265,w272,w346,w361],[w175,w219,w268,w346,w362],[w175,w219,w268,w346,w350]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l4_15 : LevelN true n63_T 4 n63_d4_15 :=
  levelStep_fast (nl := 127) (nx := n63_x3) (hintWords 256 8 [0xebd1d1d1]) n63_cfg n63_l3 n63_len3 rfl (by decide +kernel)
def n63_d4_16 : List (List Nat) := [[w48,w175,w272,w346,w361],[w175,w219,w268,w338,w376],[w106,w219,w268,w346,w361],[w150,w219,w277,w305,w338],[w190,w219,w277,w305,w361],[w29,w92,w219,w346,w361],[w92,w219,w277,w305,w338],[w31,w190,w219,w277,w338],[w135,w192,w277,w294,w361],[w135,w153,w263,w346,w361],[w100,w110,w277,w294,w346],[w92,w150,w219,w287,w338]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l4_16 : LevelN true n63_T 4 n63_d4_16 :=
  levelStep_fast (nl := 127) (nx := n63_x3) (hintWords 512 7 [0x5783c0dfefde472,0xe516]) n63_cfg n63_l3 n63_len3 rfl (by decide +kernel)
def n63_d4_17 : List (List Nat) := [[w219,w277,w310,w346,w361],[w150,w219,w277,w309,w338],[w27,w219,w277,w340,w361],[w173,w219,w277,w301,w361],[w173,w219,w277,w304,w338],[w219,w277,w302,w346,w361],[w219,w277,w304,w343,w361],[w175,w219,w277,w301,w338],[w173,w184,w219,w277,w338],[w93,w184,w219,w346,w361],[w151,w184,w219,w346,w361],[w135,w183,w277,w346,w361]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l4_17 : LevelN true n63_T 4 n63_d4_17 :=
  levelStep_fast (nl := 127) (nx := n63_x3) (hintWords 512 7 [0x1378fc6e2f1387c2,0x1c8]) n63_cfg n63_l3 n63_len3 rfl (by decide +kernel)
def n63_d4_18 : List (List Nat) := [[w175,w183,w219,w277,w338],[w99,w135,w277,w346,w361],[w6,w135,w184,w346,w361],[w135,w184,w277,w338,w346],[w9,w135,w184,w277,w346],[w190,w219,w277,w301,w361],[w190,w219,w277,w304,w338],[w219,w277,w303,w346,w361],[w219,w277,w304,w344,w361],[w92,w219,w277,w301,w338],[w99,w190,w219,w277,w361],[w184,w190,w219,w277,w338]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l4_18 : LevelN true n63_T 4 n63_d4_18 :=
  levelStep_fast (nl := 127) (nx := n63_x3) (hintWords 512 7 [0x73391cbe57258dc8,0x6ff9dcd]) n63_cfg n63_l3 n63_len3 rfl (by decide +kernel)
def n63_d4_19 : List (List Nat) := [[w92,w183,w219,w277,w338],[w107,w175,w277,w294,w346],[w108,w175,w277,w287,w361],[w110,w277,w294,w346,w371],[w110,w148,w175,w294,w346],[w110,w175,w277,w323,w346],[w110,w157,w175,w277,w346],[w166,w175,w277,w294,w346],[w103,w110,w277,w294,w346],[w110,w175,w277,w287,w346],[w42,w110,w175,w277,w346],[w167,w277,w289,w346,w361]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l4_19 : LevelN true n63_T 4 n63_d4_19 :=
  levelStep_fast (nl := 127) (nx := n63_x3) (hintWords 512 7 [0x1379fcf6331b5bc8,0x57a44d99747a12f,0x4d26f3fa6c7]) n63_cfg n63_l3 n63_len3 rfl (by decide +kernel)
def n63_d4_20 : List (List Nat) := [[w167,w277,w294,w346,w355],[w11,w167,w277,w294,w346],[w159,w167,w277,w346,w361],[w167,w277,w292,w346,w361],[w167,w277,w294,w343,w361],[w21,w167,w277,w294,w361],[w151,w167,w294,w346,w361],[w157,w167,w277,w346,w361],[w167,w175,w277,w287,w338],[w169,w175,w277,w294,w346],[w6,w165,w294,w346,w361],[w42,w165,w277,w346,w361]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l4_20 : LevelN true n63_T 4 n63_d4_20 :=
  levelStep_fast (nl := 127) (nx := n63_x3) (hintWords 512 7 [0x31ce472e7f47a1d3,0x1d4]) n63_cfg n63_l3 n63_len3 rfl (by decide +kernel)
def n63_d4_21 : List (List Nat) := [[w165,w277,w294,w338,w346],[w165,w277,w294,w338,w361],[w165,w277,w294,w338],[w9,w165,w277,w294,w346],[w18,w165,w277,w294,w361],[w167,w277,w287,w354,w361],[w167,w277,w294,w346,w352],[w10,w167,w277,w294,w346],[w107,w167,w277,w294,w346],[w1,w167,w277,w294,w346],[w108,w277,w294,w346,w370],[w108,w110,w277,w294,w346]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l4_21 : LevelN true n63_T 4 n63_d4_21 :=
  levelStep_fast (nl := 127) (nx := n63_x3) (hintWords 512 7 [0x1ca72c66331ba9d5,0x75a753a9d1c8e472,0x760e5d89d9cbae72,0x76952c7397658cc6,0xeef73a7db]) n63_cfg n63_l3 n63_len3 rfl (by decide +kernel)
def n63_d4_22 : List (List Nat) := [[w108,w167,w277,w287,w361],[w108,w277,w319,w346,w361],[w108,w159,w277,w346,w361],[w107,w108,w277,w294,w346],[w1,w108,w277,w294,w346],[w6,w108,w294,w346,w361],[w108,w277,w287,w294,w361],[w108,w277,w287,w346,w361],[w108,w277,w287,w361],[w17,w108,w277,w294,w361],[w42,w108,w277,w346,w361],[w108,w277,w294,w338,w346]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l4_22 : LevelN true n63_T 4 n63_d4_22 :=
  levelStep_fast (nl := 127) (nx := n63_x3) (hintWords 512 7 [0x24fbddded137b219,0x76fc0c6eff709bdf,0x24e773bf1f8bc3de,0x5028140a0787c04d,0x3c472]) n63_cfg n63_l3 n63_len3 rfl (by decide +kernel)
def n63_d4_23 : List (List Nat) := [[w108,w277,w294,w361,w376],[w9,w108,w277,w294,w346],[w9,w108,w277,w294,w361],[w110,w277,w294,w346,w370],[w167,w277,w294,w342,w361],[w20,w167,w277,w294,w361],[w167,w277,w287,w346,w370],[w42,w167,w277,w346,w370],[w167,w277,w292,w346,w370],[w44,w167,w277,w346,w370],[w167,w277,w294,w342,w346],[w167,w277,w294,w342,w370]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l4_23 : LevelN true n63_T 4 n63_d4_23 :=
  levelStep_fast (nl := 127) (nx := n63_x3) (hintWords 512 7 [0x79ba0a9f2f8fc9d7,0x7a0e1e7ed137cc72,0x1c8e5ea387a7a070,0x7abd3e6397a3cfdb]) n63_cfg n63_l3 n63_len3 rfl (by decide +kernel)
def n63_d4_24 : List (List Nat) := [[w167,w277,w294,w342],[w20,w167,w277,w294,w370],[w148,w167,w294,w346,w361],[w110,w148,w167,w294,w346],[w110,w167,w277,w323,w346],[w110,w157,w167,w277,w346],[w166,w167,w277,w294,w346],[w110,w167,w277,w287,w346],[w42,w110,w167,w277,w346],[w167,w277,w287,w294,w338],[w167,w277,w287,w338,w346],[w167,w277,w287,w338,w361]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l4_24 : LevelN true n63_T 4 n63_d4_24 :=
  levelStep_fast (nl := 127) (nx := n63_x3) (hintWords 512 7 [0x1c8e472f59ca86c6,0x7bbdb43a1d0fd872,0x5553e5f2d10e5ef,0x7749bd9ee31c2bf0,0xf8f8baa15]) n63_cfg n63_l3 n63_len3 rfl (by decide +kernel)
def n63_d4_25 : List (List Nat) := [[w167,w277,w287,w338],[w9,w167,w277,w287,w346],[w18,w167,w277,w287,w361],[w167,w277,w294,w346,w364],[w167,w277,w294,w346,w349],[w17,w167,w277,w294,w338],[w42,w167,w277,w338,w346],[w9,w42,w167,w277,w346],[w38,w167,w294,w346,w361],[w16,w167,w294,w346,w361],[w167,w277,w294,w338,w376],[w9,w167,w277,w294,w338]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l4_25 : LevelN true n63_T 4 n63_d4_25 :=
  levelStep_fast (nl := 127) (nx := n63_x3) (hintWords 512 7 [0x52bb3f2391ca2d16,0x45be9e38b7ce2d4a,0x7d4e5f1ea52a9472]) n63_cfg n63_l3 n63_len3 rfl (by decide +kernel)
def n63_d4_26 : List (List Nat) := [[w167,w277,w294,w346,w353],[w16,w167,w294,w338,w346],[w111,w277,w294,w346,w361],[w167,w277,w293,w346,w361],[w167,w169,w277,w294,w346],[w172,w277,w294,w346,w361],[w167,w274,w294,w346,w361],[w167,w277,w288,w346,w361],[w50,w173,w219,w277,w294],[w50,w175,w219,w277,w287],[w37,w173,w219,w263,w338],[w37,w175,w219,w263,w345]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l4_26 : LevelN true n63_T 4 n63_d4_26 :=
  levelStep_fast (nl := 127) (nx := n63_x3) (hintWords 512 7 [0x7d7c9f3eb1cbe472,0x166fb4ebe8c7]) n63_cfg n63_l3 n63_len3 rfl (by decide +kernel)
def n63_d4_27 : List (List Nat) := [[w37,w175,w219,w346,w358],[w52,w135,w146,w277,w346],[w175,w219,w277,w279,w338],[w45,w219,w277,w343,w361],[w135,w192,w263,w277,w361],[w50,w173,w219,w263,w277],[w50,w175,w219,w261,w277],[w51,w175,w219,w262,w277],[w51,w52,w173,w219,w277],[w110,w175,w219,w238,w314],[w107,w175,w219,w238,w287],[w110,w159,w219,w238,w346]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l4_27 : LevelN true n63_T 4 n63_d4_27 :=
  levelStep_fast (nl := 127) (nx := n63_x3) (hintWords 512 7 [0x213a571fcfe3eff6,0x74d6bcf]) n63_cfg n63_l3 n63_len3 rfl (by decide +kernel)
def n63_d4_28 : List (List Nat) := [[w110,w167,w219,w238,w314],[w107,w167,w219,w238,w287],[w108,w166,w219,w238,w294],[w108,w110,w219,w238,w287]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l4_28 : LevelN true n63_T 4 n63_d4_28 :=
  levelStep_fast (nl := 127) (nx := n63_x3) (hintWords 512 7 [0x3bbdceca13e171]) n63_cfg n63_l3 n63_len3 rfl (by decide +kernel)
def n63_d4 : List (List Nat) := ((((n63_d4_0 ++ (n63_d4_1 ++ n63_d4_2)) ++ ((n63_d4_3 ++ n63_d4_4) ++ (n63_d4_5 ++ n63_d4_6))) ++ ((n63_d4_7 ++ (n63_d4_8 ++ n63_d4_9)) ++ ((n63_d4_10 ++ n63_d4_11) ++ (n63_d4_12 ++ n63_d4_13)))) ++ (((n63_d4_14 ++ (n63_d4_15 ++ n63_d4_16)) ++ ((n63_d4_17 ++ n63_d4_18) ++ (n63_d4_19 ++ n63_d4_20))) ++ (((n63_d4_21 ++ n63_d4_22) ++ (n63_d4_23 ++ n63_d4_24)) ++ ((n63_d4_25 ++ n63_d4_26) ++ (n63_d4_27 ++ n63_d4_28)))))
theorem n63_l4 : LevelN true n63_T 4 n63_d4 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append n63_l4_0 (LevelN_append n63_l4_1 n63_l4_2)) (LevelN_append (LevelN_append n63_l4_3 n63_l4_4) (LevelN_append n63_l4_5 n63_l4_6))) (LevelN_append (LevelN_append n63_l4_7 (LevelN_append n63_l4_8 n63_l4_9)) (LevelN_append (LevelN_append n63_l4_10 n63_l4_11) (LevelN_append n63_l4_12 n63_l4_13)))) (LevelN_append (LevelN_append (LevelN_append n63_l4_14 (LevelN_append n63_l4_15 n63_l4_16)) (LevelN_append (LevelN_append n63_l4_17 n63_l4_18) (LevelN_append n63_l4_19 n63_l4_20))) (LevelN_append (LevelN_append (LevelN_append n63_l4_21 n63_l4_22) (LevelN_append n63_l4_23 n63_l4_24)) (LevelN_append (LevelN_append n63_l4_25 n63_l4_26) (LevelN_append n63_l4_27 n63_l4_28)))))
def n63_x4 := toC16 n63_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_len4 : 340 = n63_d4.length := by decide +kernel
def n63_d5_0 : List (List Nat) := [[w36,w122,w175,w219,w238,w346],[w175,w219,w232,w239,w346,w361],[w31,w59,w175,w219,w238,w346],[w59,w175,w219,w244,w294,w346],[w57,w175,w219,w238,w294,w346],[w175,w219,w231,w238,w294,w346],[w59,w173,w219,w238,w294,w346],[w59,w103,w219,w238,w294,w346],[w42,w59,w175,w219,w238,w346],[w57,w175,w219,w232,w238,w346],[w175,w219,w231,w232,w238,w346],[w59,w173,w219,w232,w238,w346]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l5_0 : LevelN true n63_T 5 n63_d5_0 :=
  levelStep_fast (nl := 340) (nx := n63_x4) (hintWords 512 7 [0x5f2fa3ebe5ec7d7b,0x17e]) n63_cfg n63_l4 n63_len4 rfl (by decide +kernel)
def n63_d5_1 : List (List Nat) := [[w59,w103,w219,w232,w238,w346],[w58,w59,w175,w219,w238,w346],[w36,w173,w219,w241,w346,w361],[w36,w103,w219,w241,w346,w361],[w173,w277,w294,w297,w346,w361],[w103,w277,w294,w297,w346,w361],[w175,w277,w287,w297,w346,w361],[w7,w175,w277,w297,w346,w361],[w175,w277,w294,w295,w346,w361],[w175,w277,w294,w296,w346,w361],[w175,w277,w294,w297,w338,w346],[w9,w175,w277,w294,w297,w346]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l5_1 : LevelN true n63_T 5 n63_d5_1 :=
  levelStep_fast (nl := 340) (nx := n63_x4) (hintWords 512 7 [0x13f0181c05fefd7d,0x60b037f29144a182]) n63_cfg n63_l4 n63_len4 rfl (by decide +kernel)
def n63_d5_2 : List (List Nat) := [[w122,w175,w235,w277,w294,w346],[w156,w235,w277,w331,w346,w361],[w175,w235,w277,w294,w346,w369],[w114,w122,w156,w219,w238,w346],[w119,w156,w219,w238,w331,w346],[w155,w156,w219,w238,w331,w346],[w115,w122,w219,w238,w331,w346],[w120,w122,w219,w238,w331,w346],[w122,w156,w219,w277,w331,w346],[w63,w122,w156,w219,w331,w346],[w122,w156,w219,w238,w327,w346],[w24,w122,w156,w219,w238,w346]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l5_2 : LevelN true n63_T 5 n63_d5_2 :=
  levelStep_fast (nl := 340) (nx := n63_x4) (hintWords 512 7 [0x20f0671269c03215,0x570f86c36150984,0x30f85]) n63_cfg n63_l4 n63_len4 rfl (by decide +kernel)
def n63_d5_3 : List (List Nat) := [[w122,w156,w175,w277,w336,w346],[w102,w122,w156,w219,w238,w346],[w175,w219,w229,w256,w294,w346],[w63,w122,w175,w229,w294,w346],[w122,w175,w219,w281,w294,w346],[w122,w175,w219,w243,w294,w346],[w56,w175,w219,w256,w294,w346],[w56,w122,w175,w277,w294,w346],[w119,w175,w219,w256,w294,w346],[w155,w175,w219,w256,w294,w346],[w122,w173,w219,w256,w294,w346],[w103,w122,w219,w256,w294,w346]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l5_3 : LevelN true n63_T 5 n63_d5_3 :=
  levelStep_fast (nl := 340) (nx := n63_x4) (hintWords 512 7 [0xc42009a15]) n63_cfg n63_l4 n63_len4 rfl (by decide +kernel)
def n63_d5_4 : List (List Nat) := [[w65,w122,w175,w219,w294,w346],[w122,w147,w175,w219,w294,w346],[w119,w175,w219,w277,w294,w346],[w155,w175,w219,w277,w294,w346],[w122,w150,w219,w277,w294,w346],[w92,w122,w219,w277,w294,w346],[w122,w173,w219,w277,w294,w346],[w103,w122,w219,w277,w294,w346],[w122,w175,w277,w294,w336,w346],[w69,w122,w175,w277,w294,w346],[w122,w175,w219,w263,w277,w346],[w37,w122,w175,w219,w277,w346]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l5_4 : LevelN true n63_T 5 n63_d5_4 :=
  levelStep_fast (nl := 340) (nx := n63_x4) (hintWords 512 7 [0x15c4e2b1280]) n63_cfg n63_l4 n63_len4 rfl (by decide +kernel)
def n63_d5_5 : List (List Nat) := [[w122,w175,w219,w277,w287,w346],[w42,w122,w175,w219,w277,w346],[w102,w122,w219,w238,w294,w346],[w113,w175,w219,w238,w346,w361],[w162,w175,w219,w238,w346,w361],[w115,w175,w219,w277,w346,w361],[w63,w115,w175,w219,w346,w361],[w115,w175,w219,w346,w361,w372],[w4,w115,w175,w219,w346,w361],[w115,w175,w219,w238,w338,w346],[w9,w115,w175,w219,w238,w346],[w113,w219,w238,w294,w346,w361]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l5_5 : LevelN true n63_T 5 n63_d5_5 :=
  levelStep_fast (nl := 340) (nx := n63_x4) (hintWords 512 7 [0x84c5e33178a]) n63_cfg n63_l4 n63_len4 rfl (by decide +kernel)
def n63_d5_6 : List (List Nat) := [[w162,w219,w238,w294,w346,w361],[w115,w219,w277,w294,w346,w361],[w63,w115,w219,w294,w346,w361],[w115,w219,w294,w346,w361,w372],[w4,w115,w219,w294,w346,w361],[w115,w219,w238,w294,w338,w346],[w9,w115,w219,w238,w294,w346],[w115,w219,w238,w331,w346,w369],[w113,w156,w219,w238,w346,w361],[w156,w162,w219,w238,w346,w361],[w114,w156,w219,w238,w346,w361],[w156,w163,w219,w238,w346,w361]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l5_6 : LevelN true n63_T 5 n63_d5_6 :=
  levelStep_fast (nl := 340) (nx := n63_x4) (hintWords 512 7 [0x647218f1f6371d8d,0xbe132792]) n63_cfg n63_l4 n63_len4 rfl (by decide +kernel)
def n63_d5_7 : List (List Nat) := [[w115,w120,w219,w238,w346,w361],[w115,w219,w238,w346,w361,w369],[w115,w219,w238,w346,w369],[w115,w156,w219,w277,w346,w361],[w63,w115,w156,w219,w346,w361],[w115,w156,w219,w238,w338,w346],[w9,w115,w156,w219,w238,w346],[w113,w219,w238,w331,w346,w361],[w162,w219,w238,w331,w346,w361],[w115,w219,w277,w331,w346,w361],[w63,w115,w219,w331,w346,w361],[w115,w219,w238,w327,w346,w361]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l5_7 : LevelN true n63_T 5 n63_d5_7 :=
  levelStep_fast (nl := 340) (nx := n63_x4) (hintWords 512 7 [0x1c0e1950be132991,0x6673197cb6132590,0x6632e19ce653379a,0x67b3f9eca2133b93,0x1a0]) n63_cfg n63_l4 n63_len4 rfl (by decide +kernel)
def n63_d5_8 : List (List Nat) := [[w8,w115,w219,w238,w346,w361],[w115,w219,w238,w331,w338,w346],[w9,w115,w219,w238,w331,w346],[w146,w219,w277,w331,w346,w361],[w96,w219,w277,w331,w346,w361],[w154,w219,w277,w331,w346,w361],[w120,w219,w277,w331,w346,w361],[w156,w219,w277,w331,w346,w369],[w68,w156,w277,w331,w346,w361],[w69,w156,w277,w331,w346,w361],[w70,w156,w277,w331,w346,w361],[w156,w219,w271,w277,w346,w361]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l5_8 : LevelN true n63_T 5 n63_d5_8 :=
  levelStep_fast (nl := 340) (nx := n63_x4) (hintWords 512 7 [0x24b45a148a43419f,0x698e197d2e9127a3,0x6743aad4ea34e19]) n63_cfg n63_l4 n63_len4 rfl (by decide +kernel)
def n63_d5_9 : List (List Nat) := [[w23,w156,w219,w277,w346,w361],[w156,w219,w277,w327,w346,w361],[w24,w156,w219,w277,w346,w361],[w156,w219,w277,w330,w346,w361],[w25,w156,w219,w277,w346,w361],[w156,w219,w277,w331,w338,w346],[w9,w156,w219,w277,w331,w346],[w156,w219,w268,w277,w346,w361],[w156,w219,w277,w305,w346,w361],[w156,w219,w277,w307,w346,w361],[w31,w96,w219,w277,w346,w361],[w31,w120,w219,w277,w346,w361]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l5_9 : LevelN true n63_T 5 n63_d5_9 :=
  levelStep_fast (nl := 340) (nx := n63_x4) (hintWords 512 7 [0x6b03219d58674819,0x6b52bab4a68f5419,0x6cb6219d86bc33ae,0x6bd27ad48ecc3297,0x6b]) n63_cfg n63_l4 n63_len4 rfl (by decide +kernel)
def n63_d5_10 : List (List Nat) := [[w31,w69,w156,w277,w346,w361],[w31,w70,w156,w277,w346,w361],[w31,w156,w219,w277,w338,w346],[w9,w31,w156,w219,w277,w346],[w127,w175,w219,w277,w294,w346],[w96,w150,w219,w294,w346,w361],[w96,w175,w219,w263,w346,w361],[w156,w219,w277,w326,w346,w361],[w156,w219,w277,w304,w346,w361],[w116,w156,w175,w277,w346,w361],[w154,w175,w277,w336,w346,w361],[w120,w175,w277,w336,w346,w361]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l5_10 : LevelN true n63_T 5 n63_d5_10 :=
  levelStep_fast (nl := 340) (nx := n63_x4) (hintWords 512 7 [0x1af6bb326ed3624d,0x1d52a6b396db6494,0x6433b90c9b771b7,0x6fb7a93de24b77ba]) n63_cfg n63_l4 n63_len4 rfl (by decide +kernel)
def n63_d5_11 : List (List Nat) := [[w156,w175,w277,w336,w346,w369],[w156,w173,w277,w336,w346,w361],[w103,w156,w277,w336,w346,w361],[w156,w174,w277,w336,w346,w361],[w105,w156,w277,w336,w346,w361],[w156,w175,w277,w332,w346,w361],[w156,w175,w277,w334,w346,w361],[w156,w175,w277,w336,w338,w346],[w9,w156,w175,w277,w336,w346],[w156,w219,w277,w284,w346,w361],[w52,w156,w175,w219,w277,w346],[w116,w175,w219,w238,w346,w369]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l5_11 : LevelN true n63_T 5 n63_d5_11 :=
  levelStep_fast (nl := 340) (nx := n63_x4) (hintWords 512 7 [0x70125bddf9c374a9,0x6f957c4e1aab85c1,0x7178094de2ab8a92,0x38fba5af183295]) n63_cfg n63_l4 n63_len4 rfl (by decide +kernel)
def n63_d5_12 : List (List Nat) := [[w156,w177,w219,w238,w346,w361],[w156,w178,w219,w238,w346,w361],[w102,w154,w219,w238,w346,w361],[w102,w120,w219,w238,w346,w361],[w102,w156,w219,w238,w346,w369],[w102,w156,w219,w346,w361,w372],[w102,w156,w219,w238,w338,w346],[w9,w102,w156,w219,w238,w346],[w120,w201,w219,w238,w346,w361],[w156,w199,w219,w238,w346,w361],[w156,w200,w219,w238,w346,w361],[w156,w201,w219,w238,w338,w346]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l5_12 : LevelN true n63_T 5 n63_d5_12 :=
  levelStep_fast (nl := 340) (nx := n63_x4) (hintWords 512 7 [0x72796b8e472b93c8,0x39a3ee6f3399ca]) n63_cfg n63_l4 n63_len4 rfl (by decide +kernel)
def n63_d5_13 : List (List Nat) := [[w9,w156,w201,w219,w238,w346],[w120,w175,w235,w277,w346,w361],[w103,w156,w235,w277,w346,w361],[w105,w156,w235,w277,w346,w361],[w156,w175,w233,w277,w346,w361],[w156,w175,w234,w277,w346,w361],[w156,w175,w235,w277,w338,w346],[w9,w156,w175,w235,w277,w346],[w56,w122,w156,w175,w277,w346],[w119,w156,w175,w219,w277,w346],[w155,w156,w175,w219,w277,w346],[w96,w122,w175,w219,w277,w346]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l5_13 : LevelN true n63_T 5 n63_d5_13 :=
  levelStep_fast (nl := 340) (nx := n63_x4) (hintWords 512 7 [0x2ac33cf0cf389a93,0x1c928725574125ce,0x3198cc526f452bd0,0x4d26b1fa4c6]) n63_cfg n63_l4 n63_len4 rfl (by decide +kernel)
def n63_d5_14 : List (List Nat) := [[w120,w122,w175,w219,w277,w346],[w92,w122,w156,w219,w277,w346],[w103,w122,w156,w219,w277,w346],[w69,w122,w156,w175,w277,w346],[w126,w175,w219,w277,w346,w361],[w103,w146,w219,w277,w346,w361],[w105,w146,w219,w277,w346,w361],[w146,w175,w219,w277,w338,w346],[w9,w146,w175,w219,w277,w346],[w96,w175,w219,w277,w346,w369],[w27,w96,w219,w277,w346,w361],[w95,w175,w219,w277,w346,w361]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l5_14 : LevelN true n63_T 5 n63_d5_14 :=
  levelStep_fast (nl := 340) (nx := n63_x4) (hintWords 512 7 [0x1349a150a9349bd2,0x1c8e4ab4874d204d,0x7509a4d381358e72,0x7575a91]) n63_cfg n63_l4 n63_len4 rfl (by decide +kernel)
def n63_d5_15 : List (List Nat) := [[w175,w185,w219,w277,w346,w361],[w96,w150,w219,w346,w361],[w96,w173,w219,w277,w346,w361],[w96,w103,w219,w277,w346,w361],[w96,w174,w219,w277,w346,w361],[w96,w105,w219,w277,w346,w361],[w14,w96,w175,w219,w346,w361],[w6,w96,w175,w219,w346,w361],[w96,w175,w219,w277,w338,w346],[w9,w96,w175,w219,w277,w346],[w124,w156,w219,w277,w346,w361],[w125,w156,w219,w277,w346,w361]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l5_15 : LevelN true n63_T 5 n63_d5_15 :=
  levelStep_fast (nl := 340) (nx := n63_x4) (hintWords 512 7 [0x1349a7526f5c9bd6,0x247b7da3af64ebd8,0x78123dfef247bbdc,0x1b49be362f8923e1,0x79cdbe63af7fcbe4,0x79bbbdaf475cebe3,0x15619f5067b7e9]) n63_cfg n63_l4 n63_len4 rfl (by decide +kernel)
def n63_d5_16 : List (List Nat) := [[w120,w150,w219,w277,w346,w361],[w150,w156,w219,w277,w338,w346],[w9,w150,w156,w219,w277,w346],[w156,w219,w277,w283,w346,w361],[w90,w156,w219,w277,w346,w361],[w156,w190,w219,w277,w346,w361],[w91,w156,w219,w277,w346,w361],[w156,w191,w219,w277,w346,w361],[w92,w154,w219,w277,w346,w361],[w92,w120,w219,w277,w346,w361],[w92,w156,w219,w277,w346,w369],[w92,w156,w219,w277,w338,w346]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l5_16 : LevelN true n63_T 5 n63_d5_16 :=
  levelStep_fast (nl := 340) (nx := n63_x4) (hintWords 512 7 [0x254e5da392509a93,0x7b433ec0c867d7db,0x7c3de920caac33ee,0x253e5f1387afd893,0x3e1ed]) n63_cfg n63_l4 n63_len4 rfl (by decide +kernel)
def n63_d5_17 : List (List Nat) := [[w9,w92,w156,w219,w277,w346],[w175,w219,w268,w331,w346,w361],[w184,w219,w277,w331,w346,w361],[w92,w219,w271,w294,w346,w361],[w23,w175,w219,w263,w346,w361],[w160,w219,w277,w331,w346,w361],[w37,w175,w219,w271,w346,w361],[w100,w175,w219,w268,w346,w361],[w150,w219,w268,w294,w346,w361],[w175,w219,w263,w268,w346,w361],[w37,w175,w219,w268,w346,w361],[w173,w219,w268,w294,w346,w361]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l5_17 : LevelN true n63_T 5 n63_d5_17 :=
  levelStep_fast (nl := 340) (nx := n63_x4) (hintWords 512 7 [0x37dbc0d6d349a295,0x345bdf36901da2d2,0x7d4040f6f347e80d]) n63_cfg n63_l4 n63_len4 rfl (by decide +kernel)
def n63_d5_18 : List (List Nat) := [[w103,w219,w268,w294,w346,w361],[w219,w268,w294,w346,w361,w371],[w3,w219,w268,w294,w346,w361],[w175,w268,w336,w346,w361],[w69,w175,w268,w294,w346,w361],[w70,w175,w268,w294,w346,w361],[w175,w219,w268,w304,w346,w361],[w23,w175,w219,w268,w346,w361],[w175,w219,w268,w287,w346,w361],[w175,w219,w268,w346,w360,w361],[w17,w175,w219,w268,w346,w361],[w42,w175,w219,w268,w346,w361]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l5_18 : LevelN true n63_T 5 n63_d5_18 :=
  levelStep_fast (nl := 340) (nx := n63_x4) (hintWords 1024 6 [0x7e9f97e1f77d803,0x7ddf67d4d1135fb,0x7f8d27f5fc349fb,0x13cb5134d213cd2,0x344d2381ff7e0d2,0x800d134805344de,0x804d13484d348d1,0x6348d1]) n63_cfg n63_l4 n63_len4 rfl (by decide +kernel)
def n63_d5_19 : List (List Nat) := [[w175,w219,w268,w291,w346,w361],[w175,w219,w268,w346,w361,w375],[w7,w175,w219,w268,w346,w361],[w43,w175,w219,w268,w346,w361],[w31,w184,w219,w277,w346,w361],[w31,w92,w219,w263,w346,w361],[w175,w277,w305,w336,w346,w361],[w31,w173,w277,w336,w346,w361],[w31,w103,w277,w336,w346,w361],[w31,w277,w336,w346,w361,w371],[w3,w31,w277,w336,w346,w361],[w31,w175,w277,w332,w346,w361]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l5_19 : LevelN true n63_T 5 n63_d5_19 :=
  levelStep_fast (nl := 340) (nx := n63_x4) (hintWords 1024 6 [0x348d2344d13484d,0x7fdf9348d1808d1,0x810f280c4d0acda,0x819f68144d80df5,0x7ee0881ceb70df7,0x209135fd]) n63_cfg n63_l4 n63_len4 rfl (by decide +kernel)
def n63_d5_20 : List (List Nat) := [[w31,w175,w277,w334,w346,w361],[w31,w175,w277,w336,w338,w346],[w9,w31,w175,w277,w336,w346],[w31,w52,w175,w219,w277,w346],[w31,w103,w219,w278,w346,w361],[w31,w219,w278,w346,w361,w371],[w31,w64,w103,w219,w346,w361],[w31,w64,w219,w346,w361,w371],[w175,w219,w277,w309,w346,w361],[w27,w103,w219,w277,w346,w361],[w27,w219,w277,w346,w361,w371],[w27,w175,w219,w277,w338,w346]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l5_20 : LevelN true n63_T 5 n63_d5_20 :=
  levelStep_fast (nl := 340) (nx := n63_x4) (hintWords 1024 6 [0x826051ca04135fe,0x1360b828eb7d0c7,0x8320e3ae0d830f2,0x72]) n63_cfg n63_l4 n63_len4 rfl (by decide +kernel)
def n63_d5_21 : List (List Nat) := [[w9,w27,w175,w219,w277,w346],[w31,w92,w219,w268,w346,w361],[w175,w219,w268,w346,w348,w361],[w175,w219,w268,w305,w346,w361],[w175,w219,w268,w346,w361,w365],[w175,w219,w268,w307,w346,w361],[w31,w103,w219,w268,w346,w361],[w31,w219,w268,w346,w361,w371],[w31,w69,w175,w268,w346,w361],[w31,w70,w175,w268,w346,w361],[w146,w219,w268,w277,w346,w361],[w150,w219,w268,w346,w361]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l5_21 : LevelN true n63_T 5 n63_d5_21 :=
  levelStep_fast (nl := 340) (nx := n63_x4) (hintWords 1024 6 [0x348d11344d0ae0f,0x34611344d23fa10,0x13612344d2134d2,0x852134004d134ff,0x84a111344d1344d,0x13490855ad84c4d,0x85cd28584d1344d,0x219860d2]) n63_cfg n63_l4 n63_len4 rfl (by decide +kernel)
def n63_d5_22 : List (List Nat) := [[w92,w175,w219,w268,w346,w361],[w173,w219,w268,w277,w346,w361],[w103,w219,w268,w277,w346,w361],[w219,w268,w277,w346,w361,w371],[w3,w219,w268,w277,w346,w361],[w175,w219,w265,w277,w346,w361],[w48,w175,w219,w277,w346,w361],[w175,w219,w268,w273,w346,w361],[w14,w175,w219,w268,w346,w361],[w175,w219,w268,w275,w346,w361],[w6,w175,w219,w268,w346,w361],[w175,w219,w268,w277,w338,w346]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l5_22 : LevelN true n63_T 5 n63_d5_22 :=
  levelStep_fast (nl := 340) (nx := n63_x4) (hintWords 1024 6 [0x8761c86e1a344de,0x88a218821f3ae1e,0x378d1136243ca23,0x8984d344de894d2,0x378d2378d188227,0x8922886e18348d1]) n63_cfg n63_l4 n63_len4 rfl (by decide +kernel)
def n63_d5_23 : List (List Nat) := [[w9,w175,w219,w268,w277,w346],[w175,w219,w268,w346,w356,w361],[w103,w175,w219,w268,w346,w361],[w175,w219,w268,w346,w361,w371],[w105,w175,w219,w268,w346,w361],[w69,w175,w268,w346,w361],[w70,w175,w268,w346,w361],[w175,w219,w265,w268,w346,w361],[w175,w219,w268,w346,w359,w361],[w13,w175,w219,w268,w346,w361],[w48,w175,w219,w268,w346,w361],[w175,w219,w266,w268,w346,w361]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l5_23 : LevelN true n63_T 5 n63_d5_23 :=
  levelStep_fast (nl := 340) (nx := n63_x4) (hintWords 1024 6 [0x8a8d23444d8a619,0x1344d134d134a2b,0x34a2e8b4d23462c,0x34a301344d8bcd1,0x1344d8c4d2344d1,0x344d18ccd234a32,0x8de368d6348be2c,0x894d234638344de,0x3463a8e4d13784d,0x344de136278ecd2,0x234]) n63_cfg n63_l4 n63_len4 rfl (by decide +kernel)
def n63_d5_24 : List (List Nat) := [[w175,w219,w268,w346,w361,w374],[w5,w175,w219,w268,w346,w361],[w49,w175,w219,w268,w346,w361],[w175,w219,w268,w338,w346,w361],[w175,w219,w268,w346,w361,w376],[w9,w175,w219,w268,w346,w361],[w18,w175,w219,w268,w346,w361],[w150,w219,w277,w305,w346,w361],[w31,w124,w219,w277,w346,w361],[w31,w150,w219,w277,w338,w346],[w9,w31,w150,w219,w277,w346],[w31,w98,w219,w277,w346,w361]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l5_24 : LevelN true n63_T 5 n63_d5_24 :=
  levelStep_fast (nl := 340) (nx := n63_x4) (hintWords 1024 6 [0x34635344de348d1,0x1363c8d8d2344d2,0x344d28f0d23463d,0x8f8f2134d134a37,0x83c4d864728fa18]) n63_cfg n63_l4 n63_len4 rfl (by decide +kernel)
def n63_d5_25 : List (List Nat) := [[w30,w92,w219,w277,w346,w361],[w92,w219,w277,w305,w346,w361],[w31,w90,w219,w277,w346,w361],[w31,w190,w219,w277,w346,w361],[w14,w31,w92,w219,w346,w361],[w6,w31,w92,w219,w346,w361],[w31,w92,w219,w277,w338,w346],[w9,w31,w92,w219,w277,w346],[w175,w192,w219,w277,w294,w361],[w175,w193,w219,w277,w294,w346],[w92,w153,w219,w294,w346,w361],[w153,w175,w219,w263,w346,w361]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l5_25 : LevelN true n63_T 5 n63_d5_25 :=
  levelStep_fast (nl := 340) (nx := n63_x4) (hintWords 1024 6 [0x1363f906403ca3f,0x904d20ac2b13642,0x24490e42]) n63_cfg n63_l4 n63_len4 rfl (by decide +kernel)
def n63_d5_26 : List (List Nat) := [[w100,w167,w277,w294,w346,w361],[w100,w110,w219,w238,w294,w346],[w92,w150,w219,w304,w346,w361],[w92,w150,w184,w219,w346,w361],[w92,w150,w219,w287,w346,w361],[w42,w92,w150,w219,w346,w361],[w92,w150,w219,w294,w338,w346],[w9,w92,w150,w219,w294,w346],[w127,w150,w219,w277,w294,w346],[w146,w219,w277,w326,w346,w361],[w126,w150,w219,w277,w346,w361],[w124,w146,w219,w277,w346,w361]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l5_26 : LevelN true n63_T 5 n63_d5_26 :=
  levelStep_fast (nl := 340) (nx := n63_x4) (hintWords 1024 6 [0x1d4d29141591419,0x9191845e4613515,0x901344d24119]) n63_cfg n63_l4 n63_len4 rfl (by decide +kernel)
def n63_d5_27 : List (List Nat) := [[w125,w146,w219,w277,w346,w361],[w146,w150,w219,w277,w338,w346],[w9,w146,w150,w219,w277,w346],[w150,w219,w277,w309,w346,w361],[w27,w124,w219,w277,w346,w361],[w27,w219,w277,w346,w361,w368],[w27,w150,w219,w277,w338,w346],[w9,w27,w150,w219,w277,w346],[w173,w219,w277,w304,w346,w361],[w103,w219,w277,w304,w346,w361],[w219,w277,w304,w346,w361,w371],[w3,w219,w277,w304,w346,w361]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l5_27 : LevelN true n63_T 5 n63_d5_27 :=
  levelStep_fast (nl := 340) (nx := n63_x4) (hintWords 1024 6 [0x1c872768ab24247,0x920f2134c776c72,0x1ca48862493ae47,0x9364c3ae4b92a19]) n63_cfg n63_l4 n63_len4 rfl (by decide +kernel)
def n63_d5_28 : List (List Nat) := [[w175,w219,w277,w301,w346,w361],[w33,w175,w219,w277,w346,w361],[w175,w219,w277,w304,w338,w346],[w9,w175,w219,w277,w304,w346],[w173,w184,w219,w277,w346,w361],[w103,w184,w219,w277,w346,w361],[w174,w184,w219,w277,w346,w361],[w105,w184,w219,w277,w346,w361],[w175,w183,w219,w277,w346,w361],[w99,w175,w219,w277,w346,w361],[w6,w175,w184,w219,w346,w361],[w175,w184,w219,w277,w338,w346]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l5_28 : LevelN true n63_T 5 n63_d5_28 :=
  levelStep_fast (nl := 340) (nx := n63_x4) (hintWords 1024 6 [0x93a4b1364e3ca4a,0x25e50368da93cda,0x94c4d948ab944da,0x94e4f95a5526a54]) n63_cfg n63_l4 n63_len4 rfl (by decide +kernel)
def n63_d5_29 : List (List Nat) := [[w9,w175,w184,w219,w277,w346],[w92,w219,w263,w284,w346,w361],[w45,w92,w219,w263,w346,w361],[w92,w175,w219,w263,w346,w373],[w52,w92,w175,w219,w263,w346],[w92,w192,w219,w277,w294,w361],[w92,w193,w219,w277,w294,w346],[w184,w219,w277,w304,w346,w361],[w90,w219,w277,w304,w346,w361],[w190,w219,w277,w304,w346,w361],[w219,w277,w304,w346,w361,w366],[w0,w219,w277,w304,w346,w361]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l5_29 : LevelN true n63_T 5 n63_d5_29 :=
  levelStep_fast (nl := 340) (nx := n63_x4) (hintWords 1024 6 [0x90df44992534a57,0x4a25b96a59960da]) n63_cfg n63_l4 n63_len4 rfl (by decide +kernel)
def n63_d5_30 : List (List Nat) := [[w6,w92,w219,w304,w346,w361],[w92,w219,w277,w301,w346,w361],[w33,w92,w219,w277,w346,w361],[w92,w219,w277,w304,w338,w346],[w9,w92,w219,w277,w304,w346],[w23,w184,w219,w277,w346,w361],[w90,w184,w219,w277,w346,w361],[w184,w190,w219,w277,w346,w361],[w91,w184,w219,w277,w346,w361],[w184,w191,w219,w277,w346,w361],[w92,w183,w219,w277,w346,w361],[w92,w99,w219,w277,w346,w361]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l5_30 : LevelN true n63_T 5 n63_d5_30 :=
  levelStep_fast (nl := 340) (nx := n63_x4) (hintWords 1024 6 [0x9665c900f2960e0,0x978da974da36a5c,0x940da2ae5136a5a,0x25d9525f7be52]) n63_cfg n63_l4 n63_len4 rfl (by decide +kernel)
def n63_d5_31 : List (List Nat) := [[w6,w92,w184,w219,w346,w361],[w92,w184,w219,w277,w338,w346],[w9,w92,w184,w219,w277,w346],[w108,w175,w277,w294,w346,w361],[w110,w175,w277,w294,w346,w361],[w110,w175,w277,w294,w346],[w167,w277,w294,w346,w356,w361],[w103,w167,w277,w294,w346,w361],[w167,w277,w294,w346,w361,w371],[w105,w167,w277,w294,w346,w361],[w167,w175,w277,w287,w346,w361],[w42,w167,w175,w277,w346,w361]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l5_31 : LevelN true n63_T 5 n63_d5_31 :=
  levelStep_fast (nl := 340) (nx := n63_x4) (hintWords 1024 6 [0x97e5e95a5526a50,0x1344d24e604ae57,0x552e4b52c9844d,0x4c44d989304c262,0x136669826599263,0x9144d0541505531,0x9a6684c53199c4d,0x13e6c9ac4f9a934,0x9bc4f9ba6299e6d,0x9867213e714ce70,0x1344d9cc4d24a68,0x269]) n63_cfg n63_l4 n63_len4 rfl (by decide +kernel)
def n63_d5_32 : List (List Nat) := [[w167,w175,w277,w294,w338,w346],[w9,w167,w175,w277,w294,w346],[w165,w277,w294,w346,w361],[w167,w277,w294,w346,w354,w361],[w108,w167,w277,w294,w346,w361],[w108,w277,w294,w346,w361],[w167,w277,w294,w346,w361,w370],[w167,w277,w294,w346,w370],[w110,w167,w277,w294,w346,w361],[w110,w167,w277,w294,w346],[w167,w277,w287,w294,w346,w361],[w167,w277,w287,w346,w361]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l5_32 : LevelN true n63_T 5 n63_d5_32 :=
  levelStep_fast (nl := 340) (nx := n63_x4) (hintWords 1024 6 [0x1c8721c8941ca60,0x1353531c959d273,0x24c4d248924d84d,0x9d5374dd371344d,0x9ea799e2779d938,0x4f26a9f0931367b,0xa027f9b53d9fa7d,0xa0a811344d24c93,0x13685a113f4fa83,0x4d1344d287a1892,0xa2e8aa26884d134,0xa4690a3e8ea368c,0x5066e4c130a4870,0x1c0705084da5293,0x5681134701c070,0xa5e96a554250a92,0xa7280a6e9aa6698,0xa48159c945a7533,0xa79311c2924c130,0x4c44da867fa829f,0x136450541505415,0xa26a3a89314c682,0x2494751aa413c4f,0xa2e8aa0e7c4e148,0x5254952549a8a95,0xaa2a7a9aa54f04f,0x2a9]) n63_cfg n63_l4 n63_len4 rfl (by decide +kernel)
def n63_d5_33 : List (List Nat) := [[w17,w167,w277,w294,w346,w361],[w42,w167,w277,w346,w361],[w167,w277,w291,w294,w346,w361],[w7,w167,w277,w294,w346,w361],[w167,w277,w294,w338,w346,w361],[w167,w277,w294,w338,w346],[w167,w277,w294,w346,w361,w376],[w9,w167,w277,w294,w346,w361],[w9,w167,w277,w294,w346],[w18,w167,w277,w294,w346,w361],[w37,w52,w175,w219,w263,w346],[w50,w175,w219,w277,w294,w346]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l5_33 : LevelN true n63_T 5 n63_d5_33 :=
  levelStep_fast (nl := 340) (nx := n63_x4) (hintWords 1024 6 [0xa32abaa94c2494b,0x5354d06419ab04f,0xa3676539175304f,0x5414fabaada8e96,0x4c2b04ce78abd33,0x54d52546b2ac6a6,0x9e6771ca7facd53,0xad15455154a3872,0xab2a7a96a455154,0xad44da3d55acaad,0x4c291556b113eb6,0x46494aca80adeb2,0x55e909e89525556,0x4cc4dae2aeaa157,0xaa67b252ba13eb9,0xaf2bb0f4b0]) n63_cfg n63_l4 n63_len4 rfl (by decide +kernel)
def n63_d5_34 : List (List Nat) := [[w175,w219,w262,w277,w294,w346],[w52,w173,w219,w277,w294,w346],[w52,w103,w219,w277,w294,w346],[w52,w175,w219,w277,w287,w346],[w42,w52,w175,w219,w277,w346],[w175,w179,w219,w263,w346,w361],[w37,w173,w219,w263,w346,w361],[w37,w103,w219,w263,w346,w361],[w37,w175,w219,w263,w346,w373],[w37,w175,w219,w263,w338,w346],[w9,w37,w175,w219,w263,w346],[w127,w175,w219,w263,w277,w346]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l5_34 : LevelN true n63_T 5 n63_d5_34 :=
  levelStep_fast (nl := 340) (nx := n63_x4) (hintWords 1024 6 [0x59163af562af2bb,0x5a2bf59ebdaf965]) n63_cfg n63_l4 n63_len4 rfl (by decide +kernel)
def n63_d5_35 : List (List Nat) := [[w146,w219,w277,w284,w346,w361],[w52,w146,w175,w219,w277,w346],[w45,w52,w175,w219,w277,w346],[w175,w219,w277,w279,w346,w361],[w45,w103,w219,w277,w346,w361],[w45,w219,w277,w346,w361,w371],[w45,w175,w219,w277,w338,w346],[w9,w45,w175,w219,w277,w346],[w175,w192,w219,w263,w277,w361],[w175,w193,w219,w263,w277,w346],[w50,w175,w219,w263,w277,w346],[w175,w219,w262,w263,w277,w346]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l5_35 : LevelN true n63_T 5 n63_d5_35 :=
  levelStep_fast (nl := 340) (nx := n63_x4) (hintWords 1024 6 [0xb04f2135f4b0090,0xb0c72b06c23add3,0x2c6b16c4]) n63_cfg n63_l4 n63_len4 rfl (by decide +kernel)
def n63_d5_36 : List (List Nat) := [[w52,w173,w219,w263,w277,w346],[w52,w103,w219,w263,w277,w346],[w52,w175,w219,w261,w277,w346],[w51,w52,w175,w219,w277,w346],[w118,w175,w219,w277,w294,w346],[w23,w160,w219,w277,w346,w361],[w37,w118,w175,w219,w277,w346],[w117,w175,w219,w277,w346,w361],[w103,w160,w219,w277,w346,w361],[w105,w160,w219,w277,w346,w361],[w160,w175,w219,w277,w338,w346],[w9,w160,w175,w219,w277,w346]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l5_36 : LevelN true n63_T 5 n63_d5_36 :=
  levelStep_fast (nl := 340) (nx := n63_x4) (hintWords 1024 6 [0x37ec7b1ac5b1ec4,0x2acdf834df1344d,0x31c721c872]) n63_cfg n63_l4 n63_len4 rfl (by decide +kernel)
def n63_d5_37 : List (List Nat) := [[w110,w175,w219,w254,w294,w346],[w110,w175,w219,w238,w323,w346],[w110,w157,w175,w219,w238,w346],[w107,w175,w219,w238,w294,w346],[w166,w175,w219,w238,w294,w346],[w103,w110,w219,w238,w294,w346],[w110,w175,w219,w238,w287,w346],[w42,w110,w175,w219,w238,w346],[w110,w167,w219,w254,w294,w346],[w110,w167,w219,w238,w323,w346],[w110,w157,w167,w219,w238,w346],[w107,w167,w219,w238,w294,w346]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l5_37 : LevelN true n63_T 5 n63_d5_37 :=
  levelStep_fast (nl := 340) (nx := n63_x4) (hintWords 1024 6 [0x56c8990182d531,0x5cac99808421265,0x9a018b2667b2a66,0x54b54c5319a418,0x21084a8015b2e9f,0xb327f]) n63_cfg n63_l4 n63_len4 rfl (by decide +kernel)
def n63_d5_38 : List (List Nat) := [[w166,w167,w219,w238,w294,w346],[w108,w110,w219,w238,w294,w346],[w110,w167,w219,w238,w287,w346],[w42,w110,w167,w219,w238,w346]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l5_38 : LevelN true n63_T 5 n63_d5_38 :=
  levelStep_fast (nl := 340) (nx := n63_x4) (hintWords 1024 6 [0xa0acdb2aa1b3572,0x56a2b3818b32ce,0x2a3]) n63_cfg n63_l4 n63_len4 rfl (by decide +kernel)
def n63_d5 : List (List Nat) := (((((n63_d5_0 ++ n63_d5_1) ++ (n63_d5_2 ++ n63_d5_3)) ++ ((n63_d5_4 ++ n63_d5_5) ++ (n63_d5_6 ++ (n63_d5_7 ++ n63_d5_8)))) ++ (((n63_d5_9 ++ n63_d5_10) ++ (n63_d5_11 ++ (n63_d5_12 ++ n63_d5_13))) ++ ((n63_d5_14 ++ n63_d5_15) ++ (n63_d5_16 ++ (n63_d5_17 ++ n63_d5_18))))) ++ ((((n63_d5_19 ++ n63_d5_20) ++ (n63_d5_21 ++ (n63_d5_22 ++ n63_d5_23))) ++ ((n63_d5_24 ++ n63_d5_25) ++ (n63_d5_26 ++ (n63_d5_27 ++ n63_d5_28)))) ++ (((n63_d5_29 ++ n63_d5_30) ++ (n63_d5_31 ++ (n63_d5_32 ++ n63_d5_33))) ++ ((n63_d5_34 ++ n63_d5_35) ++ (n63_d5_36 ++ (n63_d5_37 ++ n63_d5_38))))))
theorem n63_l5 : LevelN true n63_T 5 n63_d5 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append n63_l5_0 n63_l5_1) (LevelN_append n63_l5_2 n63_l5_3)) (LevelN_append (LevelN_append n63_l5_4 n63_l5_5) (LevelN_append n63_l5_6 (LevelN_append n63_l5_7 n63_l5_8)))) (LevelN_append (LevelN_append (LevelN_append n63_l5_9 n63_l5_10) (LevelN_append n63_l5_11 (LevelN_append n63_l5_12 n63_l5_13))) (LevelN_append (LevelN_append n63_l5_14 n63_l5_15) (LevelN_append n63_l5_16 (LevelN_append n63_l5_17 n63_l5_18))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append n63_l5_19 n63_l5_20) (LevelN_append n63_l5_21 (LevelN_append n63_l5_22 n63_l5_23))) (LevelN_append (LevelN_append n63_l5_24 n63_l5_25) (LevelN_append n63_l5_26 (LevelN_append n63_l5_27 n63_l5_28)))) (LevelN_append (LevelN_append (LevelN_append n63_l5_29 n63_l5_30) (LevelN_append n63_l5_31 (LevelN_append n63_l5_32 n63_l5_33))) (LevelN_append (LevelN_append n63_l5_34 n63_l5_35) (LevelN_append n63_l5_36 (LevelN_append n63_l5_37 n63_l5_38))))))
def n63_x5 := toC16 n63_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_len5 : 460 = n63_d5.length := by decide +kernel
def n63_d6_0 : List (List Nat) := [[w122,w175,w219,w236,w238,w294,w346],[w36,w156,w175,w219,w238,w346,w361],[w175,w219,w236,w239,w294,w346,w361],[w31,w175,w219,w232,w238,w346,w361],[w59,w175,w219,w238,w294,w346],[w59,w175,w219,w232,w238,w346],[w36,w175,w219,w241,w346,w361],[w175,w277,w294,w297,w346,w361],[w61,w175,w277,w294,w331,w346,w361],[w61,w100,w175,w277,w294,w346,w361],[w31,w156,w219,w277,w294,w346,w361],[w122,w175,w219,w235,w238,w294,w346]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l6_0 : LevelN true n63_T 6 n63_d6_0 :=
  levelStep_fast (nl := 460) (nx := n63_x5) (hintWords 512 7 [0x70001b0c86af615,0xa04f7c135f04d7b,0x602fe3a1d0f6fd7d,0xf02a15c1606fa15,0x542b85c20e87583,0xf02a15c3e1afa15,0x62b12442206c4d88,0x1209a4d090484c26,0x3c1a12096331649,0x13c9f8d269089c4e,0x64b224fc813f1f8e,0x10be5e259749a54,0x542a6c279acca19,0x542b93]) n63_cfg n63_l5 n63_len5 rfl (by decide +kernel)
def n63_d6_1 : List (List Nat) := [[w156,w219,w235,w238,w331,w346,w361],[w156,w175,w235,w277,w294,w346,w361],[w100,w156,w175,w219,w277,w346,w361],[w122,w156,w175,w219,w256,w294,w346],[w122,w156,w219,w238,w331,w346],[w122,w156,w175,w219,w277,w294,w346],[w122,w156,w175,w219,w238,w336,w346],[w122,w175,w219,w229,w238,w294,w346],[w56,w122,w175,w219,w238,w294,w346],[w122,w175,w219,w256,w294,w346],[w122,w175,w219,w238,w294,w331,w346],[w122,w175,w219,w277,w294,w346]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l6_1 : LevelN true n63_T 6 n63_d6_1 :=
  levelStep_fast (nl := 460) (nx := n63_x5) (hintWords 512 7 [0x654da190c867286f,0x10e87326e503393,0x209047f3e064ea65,0x633218cc65d0796,0x67b3a150ae73379a,0x67c9b9b0a857267e,0x68b4215cfe802a15,0x21901a40c21501a3,0x20101a5d0e9b4a3c,0x68f55a9d469cfe7f,0x6b347a60a99d07ab,0x6bc9a15d76b50e87,0x20101b2d893501b0,0x6df6db5da0542bb3,0x1b8]) n63_cfg n63_l5 n63_len5 rfl (by decide +kernel)
def n63_d6_2 : List (List Nat) := [[w122,w175,w219,w238,w294,w336,w346],[w115,w175,w219,w238,w294,w346,w361],[w115,w175,w219,w238,w346,w361],[w156,w175,w219,w277,w331,w346,w361],[w115,w219,w238,w294,w346,w361],[w156,w219,w277,w294,w331,w346,w361],[w115,w156,w219,w238,w331,w346,w361],[w115,w156,w219,w238,w346,w361],[w115,w219,w238,w331,w346,w361],[w156,w219,w277,w331,w346,w361],[w68,w156,w219,w238,w331,w346,w361],[w31,w156,w219,w277,w346,w361]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l6_2 : LevelN true n63_T 6 n63_d6_2 :=
  levelStep_fast (nl := 460) (nx := n63_x5) (hintWords 512 7 [0x5c300000ecf7215,0x6377ba000602e01,0x6ff7dbdde0602e17,0x1d4324d37ef383c0,0x71b8bc4e1f083017,0x727903c2190c79c7,0x72834193793d1bc4,0x73396190ca3c2f99,0x747a018e78639dcd,0x63abd4e9f483018,0x5fb5d9ec75fac65,0x7791d94eef73b617,0x66fc5e1f0763a5df,0x78c321937864ca65,0x7a3cfe6f29bfc86f,0x78c33edf67afd5e9,0x649a190ca580001,0x137de4df71349a4d,0x7c89bf1269b09bf0,0xa0504d359acd64d,0x3edf5fa1b3e66c]) n63_cfg n63_l5 n63_len5 rfl (by decide +kernel)
def n63_d6_3 : List (List Nat) := [[w146,w175,w219,w277,w294,w346,w361],[w96,w175,w219,w277,w294,w346,w361],[w150,w156,w219,w277,w294,w346,w361],[w92,w156,w219,w277,w294,w346,w361],[w156,w175,w277,w294,w336,w346,w361],[w156,w175,w277,w336,w346,w361],[w156,w175,w219,w263,w277,w346,w361],[w37,w156,w175,w219,w277,w346,w361],[w102,w156,w219,w238,w294,w346,w361],[w116,w156,w175,w219,w238,w346,w361],[w102,w156,w219,w238,w346,w361],[w156,w201,w219,w238,w346,w361]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l6_3 : LevelN true n63_T 6 n63_d6_3 :=
  levelStep_fast (nl := 460) (nx := n63_x5) (hintWords 1024 6 [0x778997dc981b404,0x106d028901d44d,0x7c5df7e0912680f,0x7e89e275f924475,0x281f81149f0484d,0x79dfb278a11d5af,0x290756c0a328812,0x644f13db329c54,0x7f0751d4a813c74,0x1d59f7fdfe7f454,0x1d44d0641906475,0x80e0280600,0x81e061d6051d604,0x7e44509c552b012,0x4d820ae6d4ad,0x7479c4d82474,0x64b16d8b02bc12,0x828b4065b92cc19,0x5c9e05819151fc,0x83e0e8360c05e0b,0x844758407c1f1a0,0xf2130f0170f212,0x85417850162783c,0x2178586f1bc17]) n63_cfg n63_l5 n63_len5 rfl (by decide +kernel)
def n63_d6_4 : List (List Nat) := [[w156,w175,w235,w277,w346,w361],[w122,w156,w175,w219,w229,w238,w346],[w56,w122,w156,w175,w219,w238,w346],[w122,w156,w175,w219,w277,w346],[w146,w175,w219,w277,w346,w361],[w96,w156,w175,w219,w277,w346,w361],[w96,w175,w219,w277,w346,w361],[w150,w156,w219,w277,w346,w361],[w92,w156,w175,w219,w277,w346,w361],[w92,w156,w219,w277,w346,w361],[w31,w175,w219,w277,w331,w346,w361],[w100,w219,w277,w294,w331,w346,w361]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l6_4 : LevelN true n63_T 6 n63_d6_4 :=
  levelStep_fast (nl := 460) (nx := n63_x5) (hintWords 1024 6 [0x1d44d0646d1344d,0x64191344d8604d,0x134751341913419,0x86c000021a13619,0x30e1e8747587075,0x1b818214c409418,0x54a61347e21e1f,0x1344d136218821f,0x56231362213415,0x8904d0544d05415,0x89815200808944d,0x1b44d240551584d,0x264991344d89c4d,0x1341b2649013499,0x15629136281341b,0x8a8752407524055,0x7c4001b4161362b,0x246228b04d1b475,0x1b44806c498b44d,0x2462f8b8551346d,0x6c4d2444d24491,0x8ce328c41b06e30,0x244752446d1b634,0x8de3606e3506c75,0x2784d3201b26638,0x584d0589e2789e,0x2844d8e84d8e44d,0x1363006c4d06c99,0x284c93244d1363b,0x32a3d8f07528475,0x134a4134cb27800,0x3301605a3e3284d,0x9023f2784d2789e,0x6c1b2907590a41,0x334cd8924591243,0x91e461d4a41d4a4,0x23cd204c049208f,0x15004]) n63_cfg n63_l5 n63_len5 rfl (by decide +kernel)
def n63_d6_5 : List (List Nat) := [[w150,w219,w277,w294,w331,w346,w361],[w92,w219,w277,w294,w331,w346,w361],[w68,w175,w277,w294,w331,w346,w361],[w175,w219,w263,w277,w331,w346,w361],[w37,w175,w219,w277,w331,w346,w361],[w175,w219,w271,w277,w294,w346,w361],[w23,w175,w219,w277,w294,w346,w361],[w175,w219,w223,w239,w294,w346,w361],[w31,w175,w219,w278,w294,w346,w361],[w31,w64,w175,w219,w294,w346,w361],[w31,w67,w175,w219,w239,w346,w361],[w100,w175,w219,w239,w294,w346,w361]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l6_5 : LevelN true n63_T 6 n63_d6_5 :=
  levelStep_fast (nl := 460) (nx := n63_x5) (hintWords 1024 6 [0x36e493641227dde,0x78cdd32e4a048a2,0x92cca048ac778d2,0x934122bc4c1264c,0x3404375e692807,0x79ce03740493449,0x98260104104a4b,0x4263484d3784d,0x283942604804]) n63_cfg n63_l5 n63_len5 rfl (by decide +kernel)
def n63_d6_6 : List (List Nat) := [[w67,w175,w219,w239,w294,w346,w361],[w31,w100,w175,w219,w277,w346,w361],[w31,w100,w219,w277,w294,w346,w361],[w27,w175,w219,w277,w294,w346,w361],[w31,w175,w219,w268,w294,w346,w361],[w175,w219,w268,w277,w294,w346,w361],[w175,w219,w268,w294,w346,w361],[w31,w150,w219,w277,w294,w346,w361],[w31,w92,w219,w277,w294,w346,w361],[w31,w175,w277,w336,w346,w361],[w31,w175,w219,w263,w277,w346,w361],[w31,w37,w175,w219,w277,w346,w361]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l6_6 : LevelN true n63_T 6 n63_d6_6 :=
  levelStep_fast (nl := 460) (nx := n63_x5) (hintWords 1024 6 [0x151c404cd2939bc,0x3484d3780412428,0x136481044d344ea,0x7ba4f028d113c01,0x34d1348de12404,0x344ca944ca940e0,0x94a4e37a481344d,0x10de0125595253,0x9584f344d1010d1,0x95cd1344d1344d1,0x32a5a96650960d1,0x97a5d9725b0ec3b,0x320ed98a619825f,0x288ee3484d93c4d,0x990ef34a6311412,0x3484f348d23c44f,0x13c111081112656,0x134d2134d234a65,0x9a66899e6634842,0x34a6b34a6a00401,0x94045048ac9b66c,0x1266e3cc019904d,0x3cc4d944123a844,1]) n63_cfg n63_l5 n63_len5 rfl (by decide +kernel)
def n63_d6_7 : List (List Nat) := [[w31,w75,w175,w219,w238,w346,w361],[w31,w175,w219,w278,w346,w361],[w31,w64,w175,w219,w239,w346,w361],[w31,w64,w175,w219,w346,w361],[w27,w175,w219,w277,w346,w361],[w31,w175,w219,w268,w277,w346,w361],[w31,w175,w219,w268,w346,w361],[w175,w219,w268,w277,w346,w361],[w175,w219,w268,w346,w361],[w31,w150,w219,w277,w346,w361],[w31,w92,w175,w219,w277,w346,w361],[w31,w92,w219,w277,w346,w361]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l6_7 : LevelN true n63_T 6 n63_d6_7 :=
  levelStep_fast (nl := 460) (nx := n63_x5) (hintWords 1024 6 [0x1342606c4d3488e,0x3284d098de328de,0x1084d9c26f134ca,0x328d2098d2098ca,0x98e5394e500401,0x396729c4e5104ca,0x3784d124491204d,0x3204d32273134de,0x1244d9d674134ca,0x9d8d23f4d23f449,0x3284d134d17ba77,0x6781342b134ca,0x344d11344d37849,0x3784d3444d344d1,0x9e84d9e44d32841,0x134d19f04d9ec4d,0x1367e9f44d9e04d,0x344013440137801,0x1544d346803467f,0xa08ca134ca15a81,0xa168432a83328ca,0x378de344dea1e86,0x134d2344d2344de,0xa2ccaa2a89a2049,0xa38caa34caa30ca,0x134d1344d13468f,0x13683134ca134d1,0x136921369113690,0x344d1378de37a93,0x344d1344d1344de,0x344d1344d134694,0xa6a99a6297a5a95,0xa829fa7a9da729b,0x40499134ca322a1,0xa08ca134ca3204d,0xac4d40902a884d,0x409021ac6ba8c4d,0xa96a4348ee348ee,0x3bd02006833341b,0x1350306ea61344d,0xaa2a732a78328ca,0xaaaa94084d3bc2b,0x348ef0ac2b1ac6b,0xab0caaacca348ef,0xabaad]) n63_cfg n63_l5 n63_len5 rfl (by decide +kernel)
def n63_d6_8 : List (List Nat) := [[w100,w175,w227,w277,w294,w346,w361],[w89,w175,w219,w277,w294,w346,w361],[w153,w175,w219,w277,w294,w346,w361],[w100,w150,w219,w277,w294,w346,w361],[w92,w100,w219,w277,w294,w346,w361],[w100,w175,w277,w294,w336,w346,w361],[w100,w175,w219,w263,w277,w346,w361],[w37,w100,w175,w219,w277,w346,w361],[w100,w167,w219,w238,w294,w346,w361],[w92,w150,w175,w219,w294,w346,w361],[w175,w219,w277,w294,w326,w346,w361],[w123,w175,w219,w277,w294,w346,w361]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l6_8 : LevelN true n63_T 6 n63_d6_8 :=
  levelStep_fast (nl := 460) (nx := n63_x5) (hintWords 1024 6 [0x269040105e1d504,0x1d07ac098abc9c,0xac50803c5501104,0x42c5e3249f04ab2,0x3c4cdac4a20485e,0x154592b012acc19,0x43caf0481b43ab2,0x13407012b3ad019,0x275fa1344d13510,0x4100e3b449040dd,0x44455]) n63_cfg n63_l5 n63_len5 rfl (by decide +kernel)
def n63_d6_9 : List (List Nat) := [[w92,w150,w219,w294,w346,w361],[w146,w150,w219,w277,w294,w346,w361],[w146,w150,w219,w277,w346,w361],[w150,w219,w277,w294,w326,w346,w361],[w27,w150,w219,w277,w294,w346,w361],[w27,w150,w219,w277,w346,w361],[w123,w150,w219,w277,w294,w346,w361],[w92,w175,w219,w277,w304,w346,w361],[w175,w219,w277,w294,w304,w346,w361],[w175,w219,w277,w304,w346,w361],[w92,w175,w184,w219,w277,w346,w361],[w175,w184,w219,w277,w294,w346,w361]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l6_9 : LevelN true n63_T 6 n63_d6_9 :=
  levelStep_fast (nl := 460) (nx := n63_x5) (hintWords 1024 6 [0x1c0701d1301c0a,0x440a0282b6ad513,0x28c4d1340a4400a,0x4501245114048a3,0x1ebaae6b8adc12,0xaf099aeca07e09f,0x264c81351a1d44d,0xaf44d8c01b1351a,0x26499264991344d,0x136be1341b13490,0x4687546899266bf,0x46c9faf2c1b0075,0x3484d93c07320c8,0x134c8320991351c,0x320c8b084da08ca,0x136c4b0c4d3284d,0x3491c3491c320c8,0x4449927d1db1ac5,0xad4d24789a478e0,0x3490b7ee8332ccd,0x478de328490391e,0x5fb000e0328d2,0x382cab26c8b1cca,0x478d24791e348e0,0x3284937a59378d2,0x268e0b3acdb32cb,0xad875368cb334da,0x3a63924da36c4d,0xda1d46d]) n63_cfg n63_l5 n63_len5 rfl (by decide +kernel)
def n63_d6_10 : List (List Nat) := [[w175,w184,w219,w277,w346,w361],[w92,w175,w219,w263,w294,w346,w361],[w92,w175,w219,w263,w346,w361],[w89,w92,w219,w277,w294,w346,w361],[w92,w219,w277,w294,w304,w346,w361],[w92,w219,w277,w304,w346,w361],[w23,w92,w219,w277,w294,w346,w361],[w92,w184,w219,w277,w294,w346,w361],[w92,w184,w219,w277,w346,w361],[w167,w175,w277,w294,w346,w361],[w167,w277,w294,w346,w361],[w175,w219,w277,w284,w294,w346,w361]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l6_10 : LevelN true n63_T 6 n63_d6_10 :=
  levelStep_fast (nl := 460) (nx := n63_x5) (hintWords 1024 6 [0x368da98c0106c00,0xb3c9a06c9a1d4da,0x154da1d6d2b46d0,0x3689a26ad4b4c6d,0xb5ad506c7536875,0x2a6492cde036d7,0x48921114a348012,0x9428348c0d0340d,0x49204804d92cde,0x492d9136d813520,0xb68124801248120,0x47c9aac4a202adb,0x34ade41edd28edc,0xad51e380a249d1e,0xb86e0b7ede268ca,0x4791e348e0382e2,0x328ca328d2478d2,0x2ae7b9ae5b92e3,0xb78daba0e0928a2,0x380da1d4a249ee8,0x368da3689a26ade,0xbb2ebbaae906eb6,0xbbaed06c1b36875,0x1d4da1d4da2689a,0x1084dbc6f0bbc1b,0x124194a81902807,0xbcc4d1344dbc84d,0x64124cd33136f4,0x1344d1344f06419,0x136f6136f5136b3,0x4c01204af8136f7,0x136fcbeefabe530,0x640a049334cc07,0x136b30641906419,0x13700bfc4dbfafd,0x4b04c0c4dc0b01,0x49330481227412,0x4c1330493304933,0x13f06c15334c012,0xc284fc270813f07,0xc3f0ec370cc2c4f,0x427024dd82310]) n63_cfg n63_l5 n63_len5 rfl (by decide +kernel)
def n63_d6_11 : List (List Nat) := [[w45,w175,w219,w277,w294,w346,w361],[w37,w175,w219,w263,w294,w346,w361],[w52,w175,w219,w263,w277,w294,w346],[w52,w175,w219,w277,w294,w346],[w37,w175,w219,w263,w346,w361],[w146,w175,w219,w263,w277,w346,w361],[w175,w219,w263,w277,w284,w346,w361],[w45,w175,w219,w263,w277,w346,w361],[w45,w175,w219,w277,w346,w361],[w89,w175,w219,w263,w277,w346,w361],[w52,w175,w219,w263,w277,w346],[w175,w179,w219,w277,w294,w346,w361]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l6_11 : LevelN true n63_T 6 n63_d6_11 :=
  levelStep_fast (nl := 460) (nx := n63_x5) (hintWords 1024 6 [0x13459004de02449,0x5741203c0456cd2,0x5783d57926494b0,0x2b4ad2b43d57b11,0x57c3d57b13c48ad,0x49b15c526e8255f,0x4983d5795e0f526,0x5824bc6317c595f,0x5840d03c0d5800d,0x3d5d03f1ac6412,0x49610496103d5d,0xc73112c0b02c31b,0xc78ad7e4ac0371d,0xc80901544dc7d69,0x484565a8acb631f,0x136504856a2b24b,0x1544dc855b15ad9,0x3784d328491355b,0x3284d56f22134de,0xc9323134ca134ca,0x56cd256c561584d,0x154ac03726c94d2,0x5af282b727572b2,0xcab29494ad0f55e,0x57d5fc87200f55e,0x57926cb32b57edb,0x57f110f55e49926,0x94116ccbb2d,0xc6044]) n63_cfg n63_l5 n63_len5 rfl (by decide +kernel)
def n63_d6_12 : List (List Nat) := [[w160,w175,w219,w277,w294,w346,w361],[w27,w37,w175,w219,w277,w346,w361],[w37,w175,w179,w219,w277,w346,w361],[w23,w37,w175,w219,w277,w346,w361],[w37,w160,w175,w219,w277,w346,w361],[w160,w175,w219,w277,w346,w361],[w110,w175,w219,w238,w294,w346],[w110,w167,w219,w238,w294,w346]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l6_12 : LevelN true n63_T 6 n63_d6_12 :=
  levelStep_fast (nl := 460) (nx := n63_x5) (hintWords 1024 6 [0xcbc98130001b408,0x3a8481d44d930df,0x120493a84d9440f,0x3c495b8af5b318,0xcc04d92f30934af,0xcc4b02bd6f12048,0x154df13449134df,0x37c4d137321346d,0x6c1b37c4d37cdf,0x12048cd04dccc4d,0xcdb351d4df1d4df,0x4c737055314c130,0x5415cef3ace738,0x573c062b406015,0xcfb3d05415bd131,0x4c73f055314c130,0x5415d0f42d0740,0x5744062b405415,0x541505415c1131,0xd1b45]) n63_cfg n63_l5 n63_len5 rfl (by decide +kernel)
def n63_d6 : List (List Nat) := (((n63_d6_0 ++ (n63_d6_1 ++ n63_d6_2)) ++ (n63_d6_3 ++ (n63_d6_4 ++ n63_d6_5))) ++ ((n63_d6_6 ++ (n63_d6_7 ++ n63_d6_8)) ++ ((n63_d6_9 ++ n63_d6_10) ++ (n63_d6_11 ++ n63_d6_12))))
theorem n63_l6 : LevelN true n63_T 6 n63_d6 := (LevelN_append (LevelN_append (LevelN_append n63_l6_0 (LevelN_append n63_l6_1 n63_l6_2)) (LevelN_append n63_l6_3 (LevelN_append n63_l6_4 n63_l6_5))) (LevelN_append (LevelN_append n63_l6_6 (LevelN_append n63_l6_7 n63_l6_8)) (LevelN_append (LevelN_append n63_l6_9 n63_l6_10) (LevelN_append n63_l6_11 n63_l6_12))))
def n63_x6 := toC16 n63_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_len6 : 152 = n63_d6.length := by decide +kernel
def n63_d7_0 : List (List Nat) := [[w156,w175,w219,w236,w238,w294,w346,w361],[w156,w175,w219,w236,w238,w346,w361],[w31,w175,w219,w236,w238,w294,w346,w361],[w31,w175,w219,w236,w238,w346,w361],[w175,w219,w232,w238,w294,w346,w361],[w175,w219,w232,w238,w346,w361],[w36,w175,w219,w238,w294,w346,w361],[w36,w175,w219,w238,w346,w361],[w175,w219,w238,w294,w297,w346,w361],[w175,w219,w226,w238,w294,w346,w361],[w61,w175,w219,w238,w294,w331,w346,w361],[w61,w100,w175,w219,w238,w294,w346,w361]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l7_0 : LevelN true n63_T 7 n63_d7_0 :=
  levelStep_fast (nl := 152) (nx := n63_x6) (hintWords 512 7 [0x6430170b5ec2813,0x4c301d0c05ef817,0x6432180f8783c13,0x8040160c8583218,0x46190c0884221,0x804824100004623,0x644020108944a21,0x4c2f7e0c04c117d,0x6032190c0a43017,0x4c3013098a8541d,0xb85a2d160b0262b,0xb0022c098605e2e,0xb85a30180b4022c,0x64322d168b86231,0x5f82e191a0046600,0xdc1e36068d46a17,0x1032190c8644e19,0xe46a380b8104e27,0xec763b1d0e86a39,0x9c4e2713dfc743c,0xe86a351a8d44e3a,0x6432351a8e8743a,0x6400190c8643227,0x9c4e2713864037e,0xe86a351a8d46a35,0x6432190c8e8743a,0xd44e27138644e27,0xe8743a1d0d46a35,0xd46a351389c4e27,0xe8743a1d0d46a35,0x9c4e271389f003a,0xd46a351a89c4e27,0x3c00401f8046a35,0x1148843020348441,0x11c8c17020108844,0x70763b0e11c7239,0x4c8e470b84c2f7c,0x11088130984c2644,0x11c8e47220708844,0x11c8e1c0e0703847,0x4c017c0984c0213,0x11302442204c2613,0x11c8e472391c8844,0x110261c0e0703847,0x11c8844221102613,0x7038472391c8e47,0x110881322110381c,0x7038472391c8e44,0x110884422110381c,0x11c8e47239108844,0x12416480c0608e47,0x133044c25928940c,0x14c1e460692c964c,0x109804261309c4e,0x1289418211309c4c,0x13894391c9289c4e,0x150a84a25138763b,0x15c3018061581655,0x164a838079601a57,0x6008592c810a854,0xecb4571c8e4ae37,0x15cb25a2c964b43b,0x60a8572b968b457,0x3085f2f12cbb83]) n63_cfg n63_l6 n63_len6 rfl (by decide +kernel)
def n63_d7_1 : List (List Nat) := [[w61,w175,w277,w294,w346,w361],[w31,w156,w219,w238,w294,w346,w361],[w156,w175,w219,w235,w238,w294,w346,w361],[w100,w156,w175,w219,w238,w346,w361],[w122,w156,w175,w219,w238,w294,w346],[w122,w175,w219,w238,w294,w346],[w156,w175,w219,w238,w294,w331,w346,w361],[w156,w175,w219,w238,w331,w346,w361],[w156,w219,w238,w294,w331,w346,w361],[w156,w219,w238,w331,w346,w361],[w31,w156,w219,w238,w346,w361],[w156,w175,w219,w277,w294,w346,w361]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l7_1 : LevelN true n63_T 7 n63_d7_1 :=
  levelStep_fast (nl := 152) (nx := n63_x6) (hintWords 512 7 [0x24c0040481c2211,0x489b82091340809,0x184c26130984c212,0x134c46231188c462,0x1349a1209024c012,0x18cc663c21349b83,0x190c8643218cc663,0x18cc012091802412,0x190b8643218cc663,0x18cc6633198cc85c,0x18cc66432190c863,0x1000013198cc663,0x194ca180d0603219,0x1a4d0183399ccc66,0x6143031188c4d469,0xa0503c3610cd828,0x1a4d269141a85028,0x1a4d26a351a8d469,0x643386371b43019,0x64ea19c40630e16,0x5c08000605ce873,0x32173a864ca65,0x1dc48243b800ec76,0x1e8f2183c0944a78,0x1e8f47c3e060f67a,0x1e8fa7b3ee24f67b,0x6284a183f1f84a7a,0x2050225128947880,0x2002a18c30543018,0x205023c0c2010080,0x62c78180a8550281,0x63102810c0603018,0x201003c0ae342a80,0x61028140a050080,0x571f8e0a8944a25,0xf10080406410080,0x2050225128944a25,0x62f61540a050281,0x2010080402010015,0x20502811e0603191,0x2032480402050281,0x2047815c98550080,0x2010080402050281,0x2050281402010080,0x632288ca2050281,0x6542e18448603417,0x602e6f0c209148a,0x5cec6532994ca6f,0x20d068345a2d168b,0x1d432170c9972c83,0x22cca8332800ca00,0x20c4a2541a2c4824,0x65c863c4605d168b,0xf1108844209148a,0x64786f219bccb98,0x195066532994ca19,0x22d168b45868301a,0x20d168b41a0d0683,0x23831874722d1683,0x66f359947a3d1e8f,0x209148a45229148a,0x194cb8b412090482,0x5c326f32994cb9c,0x22d168b45e74326f,0x194ca6541a0d0683,0x194ca6532994ca65,0x22d168b45a2cca65,0x20d068341a0d068b,0xa1168b45a2d168b,0x25830180ca580001,0x68341a0c0683419,0x19ccc6633198cc66,0x60d8673399cce67,0x1a45028140a0d818,0x1a8d469349a4d269,0x60d431350c4626a,0x1a45028146785028,0x1a8d46a351a4d269,0xa05028140a05028,0x1a4d269349a4d228,0x642419c40440385,0x6808a45cf8442219,0x21d369c4e26c1989,0x6490f8c4c2613087,0x68b4219268643219,0x6273d8526e733196,0x640000532994aa5,0x6432190ce934619,0x69837a5532994aa5,0x2954aa5528944a1b,0x14aa5532994ca6]) n63_cfg n63_l6 n63_len6 rfl (by decide +kernel)
def n63_d7_2 : List (List Nat) := [[w156,w175,w219,w238,w294,w336,w346,w361],[w156,w175,w219,w238,w336,w346,w361],[w67,w156,w175,w219,w238,w346,w361],[w156,w175,w219,w235,w238,w346,w361],[w122,w156,w175,w219,w238,w346],[w156,w175,w219,w277,w346,w361],[w31,w175,w219,w238,w331,w346,w361],[w100,w219,w238,w294,w331,w346,w361],[w175,w219,w277,w294,w331,w346,w361],[w67,w175,w219,w238,w294,w331,w346,w361],[w68,w175,w219,w238,w294,w331,w346,w361],[w31,w175,w219,w223,w238,w294,w346,w361]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l7_2 : LevelN true n63_T 7 n63_d7_2 :=
  levelStep_fast (nl := 152) (nx := n63_x6) (hintWords 512 7 [0x69c324321e4d6454,0x4422a8219d0eba3,0x671ab75b2d8a9a8,0x5c30170c8643219,0x6574ba5cae75275,0xeabb399cf4873,0x9172735d1cc0073,0x2e5742512ae97224,0x442e9a0c8446eb9,0x1d42faa0b9d46e55,0x2ed7600399d43018,0x957abc120917800,0x64ea115f0f17a25,0x64323c602fd7e11,0x3018219603017ebf,0x6432180c2fd7ec1,0x3098419368643019,0x6430190c864306e,0x642c18118643219,0x606e6e373098416,0x30984361b6ac6c19,0x30800361b000dc6e,0x1b84a25373084824,0x60307e1289584c2,0x6b75815128944a25,0x2050280402010015,0x60301840a050281,0x20100800a8603015,0x205028140a050280,0x2002a150c0602a15,0x205028140a010080,0x20101ae402010281,0x201008140a050280,0x643201cf1350080,0x6f5e4d0c86433ab,0x26d369b4dec7601b,0x21d0e8743a1d369b,0x6432190c86433ae,0x6c37b226864324d,0x2954aa552a9769b3,0x2994ca6532994ca5,0x2954aa5528000000,0x2994ca6532994aa5,0x2994ca552a954aa6,0x2954aa552a954ca6,0x5121847a3c30a5,0x33c2e6867338080b,0x5c26d3dab41a0cf,0x341a60169805a413,0xc5a0cf180c19ed3,0x23d1e1767b3da031,0x22110d46a010160c,0x1e5aad62a151abb6,0x359acd76bb5dae17,0x65b71b7c192daed7,0x3736c0cdb6d73998,0x12c9e0b05a351adc,0x6e49611258449611,0x6ef748d46b71b812,0x5108822ef48bbc,0x27138dc6e37003b5,0x371b88d4c2611adc,0x5f739d6eaf87813,0x1077cde0c04da44b,0x38403bf09b488218,0x3882617]) n63_cfg n63_l6 n63_len6 rfl (by decide +kernel)
def n63_d7_3 : List (List Nat) := [[w31,w175,w219,w239,w294,w346,w361],[w175,w219,w239,w294,w346,w361],[w31,w100,w175,w219,w238,w294,w346,w361],[w31,w100,w175,w219,w238,w346,w361],[w31,w100,w219,w238,w294,w346,w361],[w31,w175,w219,w277,w294,w346,w361],[w31,w175,w219,w238,w336,w346,w361],[w31,w67,w175,w219,w238,w294,w346,w361],[w31,w67,w175,w219,w238,w346,w361],[w31,w175,w219,w223,w238,w346,w361],[w31,w175,w219,w239,w346,w361],[w31,w175,w219,w277,w346,w361]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l7_3 : LevelN true n63_T 7 n63_d7_3 :=
  levelStep_fast (nl := 152) (nx := n63_x6) (hintWords 512 7 [0x44c18df0983018,0x38dc6e3218600801,0x6030e472391c8e3,0x391c6e3218603018,0x7044c43137037ee4,0x38c6231008059401,0x391c8e47238dc6e3,0x114020113062fa26,0x7080201218603001,0x391c8e471b8dc6e3,0x488a26229144ce4,0x38dc6e3e18988626,0x402e472391c8e3,0x38dc6e3008040245,0x39076e41db91c8e3,0x391c8e471b8dc6e3,0x70b28e371b8dc6e4,0x6542e180b860500c,0x5dcce63c860fa18,0x1a002130bb4826d3,0x3a1ce301839c0268,0x3a1d0e773ba06231,0x10dcee7343a0d1c4,0x5cf2432a1532e3c,0xa030e974b99ccd5,0x1a38a3118b9dce28,0x39dd0e873b9cd0e8,0x4c2211098030ae7,0x1177fc608848264d,0x2f6bc9e471c8a45,0x26130977627138ec,0x6149bcbe51342697,0x1ade0f0e2f136b9e,0x7309e1309804026b,0x1ade0f00984c2613,0xc462cae732b9a6b,0x1acd66b783c1e0f0,0x34822f121bc1e06b,0x4492a8218442213,0x3d1e8e00884c8417,0x3482e420b861a418,0x731ee137b3d9eaf5,0x5ee0169389eef7,0x3d460307abddecf7,0x12deaf57b0c462f6,0x12f9ed21e38421c3,0x3e17dc108845823c,0x3dda4130b85c30f8,0xc060f900b89c401,0x3e5f2fa188c5f4f9,0x3e5c4fa7104df4fa,0x4c30130986030f9,0x4df6fb2086026de,0x3edf62b0c0b02618,0x10426410c109f8fc,0x5f8fc7dbec8241,0x4024120f4082d2,0xc462fc7d8c060fb,0x9830180c3edf6fc,0x38c0201008983018,0x391c8e47238dc6e3,0x3280201130603026,0x38dc6e371b8dc601,0x99c8e472391c8e4,0x38dc7d2e889ba0ca,0x38dc8e472391c6e3,0x391c8e47238dc6e3,0x33c4d71b8dc6e3,0x134264d0984c2613,0x75babd46574195d3,0x3b1d8ec763b1d9d7,0x4c26134ba5d2e97,0x32995d82684c9a13,0x3c1e0f0783c3b5d9,0x1acd66b359acd6f0,0x3c1e0f0780040201,0x1acd66b359ade0f0,0x1acd6f0783c1e06b,0x3c1e0f0783c0d66b,0xf0]) n63_cfg n63_l6 n63_len6 rfl (by decide +kernel)
def n63_d7_4 : List (List Nat) := [[w100,w175,w219,w227,w238,w294,w346,w361],[w100,w175,w219,w277,w294,w346,w361],[w100,w175,w219,w238,w294,w336,w346,w361],[w150,w175,w219,w277,w294,w346,w361],[w150,w219,w277,w294,w346,w361],[w92,w175,w219,w277,w294,w346,w361],[w92,w219,w277,w294,w346,w361],[w175,w277,w294,w336,w346,w361],[w175,w219,w263,w277,w294,w346,w361],[w175,w219,w263,w277,w346,w361],[w37,w175,w219,w277,w294,w346,w361],[w37,w175,w219,w277,w346,w361]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l7_4 : LevelN true n63_T 7 n63_d7_4 :=
  levelStep_fast (nl := 152) (nx := n63_x6) (hintWords 1024 6 [0x178541d50405c54,0x76c1102db676c54,0x44111505404854,0x18977445115dc,0x429092709c42400,0x150541510a26098,0x6d98977dde15184,0x4350d4310c715c4,0x4310c151e00300c,0x41906789e14350d,0x64f14310c4310c,0x2445151e0151e3,0x10070100701c07,0x67c4d029e402804,0x799d37184d795af,0x260a04489c27112,0x27c0701c0728098,0x1144527c1227c4d,0x6844d79c4579045,0x779d87284d6ddb2,0x280a04491244912,0x27c1201c07280a0,0x11445280a044912,0x4491244912280a0,0x27c0701c0701c07,0x7a9e97a00a79c45,0x44912449ed7b1eb,0x280a02811244912,0x27c9f01c0701ca0,0x4491227c9f27c12,0x280a04491244912,0x11445280a0280a0,0x449121144511445,0x280a0280a044912,0x4491244912280a0,0x280a0280a044912,0x449124491244912,0x10040280a02045,0x1de401c0728804,0x7c5bd7c1ef7b9dc,0x47c9c2711f7cdf2,0x288a228c98260a3,0x281228812288a2,0x11445115e7115e4,0x72dd96e1b4689b3,0x47d1f47d1f77dda,0x280a28ca328ca3,0x28ca347d1f28812,0x47c45115f57d045,0x47d1f47ca328d1f,0x2880a0280a0291f,0x7ddf601de7114a2,0x47d1f7edfa7e5f8,0x28ca347d1f47d1f,0x2880a0280a28ca3,0x47ca2288a2048a2,0x28d1f47d1f47d1f,0x114a328ca328ca3,0x47c451144511445,0x28ca328d1f47d1f,0x47d1f47ca328ca3,0x28ca328d1f47d1f,0x47d1f47d1f47ca3,0x49294a4120491f,0x7304f13da468c12,0x49fd049fc049e0,0x561580481204812,0x29ca75615856158,0x480e0481229ca7,0x380e0100e4a412,0x56559565594a404,0x568b2568b25695a,0x561585601103c11,0x29ca729d5856158,0x5615856158560a7,0x29ca729ca729d58,0x5615856158560a7,0x7fdfe67c122b158,0x694457d045115dc,0x355c571e1735ba,0x3cac03c0403404,0x48ac0340d03404,0x570ac2b0ac2b012,0x1140f800ad2b55c,0x2b55c2709c57010,0x2b60126098260ad,0x80e001144511602,0x5715c570ad2b445,0x570ad2b4ad2b55c,0x48ac2b0ac2b15c,0x81e06815af810ac,0x114451144511608,0x5715c570457d445,0x2b4ad2b55c5715c,0x2b0ac0340d034ad,0x5715c0340d0340d,0x2b4ad5715c5715c,0x80c452b4ad2b4ad,0x5715c5715c5700f,0x2b4ad2b4ad2b55c,0x2b55c5715c57209,0x5715c570ad2b4ad,0x6f60a7195c5715c,0x3c0403c0f03e0b,0x1140d8000d01004,0x2c16d2709c5b40e,0x114122bcb026098,0x5b5e2739bb69845,0x48af2bc0f03d6d,0x5b4af03c0f03c12,0x80e00114b02c16d,0x5b4b02c04511445,0x2c0b02c16d5b56d,0x835d38316d5b4b0,0x3c0f03e1083e0e,0x3603114af03c0f,0x5b56d5b56d5b56d,0x2bcaf2c0b02c0b0,0x114452bc122bcaf,0x5b56d1144511445,0x2c0b05b56d5b56d,0x5b40f03c0f2c0b0,0x2c16d5b56d5b56d,0x5b4b02c0b02c0b0,0x2c0b02c16d5b56d,0x5b56d5b4b02c0b0,0x16d5b56d]) n63_cfg n63_l6 n63_len6 rfl (by decide +kernel)
def n63_d7_5 : List (List Nat) := [[w167,w175,w219,w238,w294,w346,w361],[w167,w219,w238,w294,w346,w361],[w102,w175,w219,w238,w294,w346,w361],[w102,w219,w238,w294,w346,w361],[w175,w201,w219,w238,w294,w346,w361],[w140,w175,w219,w238,w294,w346,w361]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l7_5 : LevelN true n63_T 7 n63_d7_5 :=
  levelStep_fast (nl := 152) (nx := n63_x6) (hintWords 1024 6 [0x28370d80710818,0x190109d27404,0x5c00c124194a800,0xed304c1700e439,0x66114c0180ec3b,0x2749d2741906419,0x6043064190649d,0x5c1705c1e306018,0x65304c1304c170,0x64192749d7f09d,0x5c170275304c130,0x6419064195c170,0x64192749d2749d,0x5c17078c1906419,0x4c1305c1705c170,0x2749d849304c130,0x2749d275fd27419,0x6419274190649d,0x4c1705c1705c019,0x275304c1304c130,0x2749d2749d2749d,0x2749d4c09d2749d,0x5c1705c1705c09d,0x5c1304c1304c170,0x5d705c1705c170,0x10070e05802846,0x380540300442d0b,0x5cc0000017100e0,0xec3b2cd730e439,0x42c5415054150b3,0x6a5a705d0b42d0b,0x5cd731504305c17,0x2ccb32ccb35cd73,0x5cd7342cb342c54,0x15054150545cd73,0x1505442d0b42d0b,0x5cd736a5a715054,0x2ccb35cd735cd73,0x42c5442d0b2ccb3,0x1505442c5442d0b,0x2ccb35cd735cd73,0x42d0b42d0b2ccb3,0x42d0b42d0b42d0b,0x5cd7342d0b42cb3,0x2ccb35cd735cd73,0x5cd735cd732ccb3,0x12c4b05c385cd73,0x5daa0f01736cdb,0x1d765d9755d417,0x36cdb0100a14c46,0x5c0b2689a12c04,0xe4395d43400401,0x12d760ec3b5d975,0x5d5755d4db5d8db,0x1084101c3706175,0x3b4453b4180100a,0x2c5504c04010ed,0xe5774440100413,0x5e03b0ed785dc39,0x60183b4ed04c13,0x5e1775dc3c04c18,0x5e01304ced04d78,0x1775dd775dced]) n63_cfg n63_l6 n63_len6 rfl (by decide +kernel)
def n63_d7 : List (List Nat) := ((n63_d7_0 ++ (n63_d7_1 ++ n63_d7_2)) ++ (n63_d7_3 ++ (n63_d7_4 ++ n63_d7_5)))
theorem n63_l7 : LevelN true n63_T 7 n63_d7 := (LevelN_append (LevelN_append n63_l7_0 (LevelN_append n63_l7_1 n63_l7_2)) (LevelN_append n63_l7_3 (LevelN_append n63_l7_4 n63_l7_5)))
def n63_x7 := toC16 n63_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_len7 : 66 = n63_d7.length := by decide +kernel
def n63_d8_0 : List (List Nat) := [[w175,w219,w236,w238,w294,w346,w361],[w61,w175,w219,w238,w294,w346,w361],[w156,w175,w219,w238,w294,w346,w361],[w156,w175,w219,w238,w346,w361],[w175,w219,w238,w294,w331,w346,w361],[w31,w175,w219,w238,w294,w346,w361],[w31,w175,w219,w238,w346,w361],[w100,w175,w219,w238,w294,w346,w361],[w175,w219,w277,w294,w346,w361],[w175,w219,w238,w294,w336,w346,w361],[w67,w175,w219,w238,w294,w346,w361]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l8_0 : LevelN true n63_T 8 n63_d8_0 :=
  levelStep_fast (nl := 66) (nx := n63_x7) (hintWords 512 7 [0x442212088442211,0x201008040441411,0xc82f7ebe85ef97b,0x502832190c86432,0x201012048442814,0x442211040201011,0x502832190c86411,0x201008020202814,0x602fe12090101008,0x5f0581090482417,0xe46439190c86412,0x5076140a0506432,0x20100804050283b,0x501008040201008,0xc86432190201008,0xc828140a0506432,0x442232190c86432,0x240809040482207,0x483004048241209,0x16f0812090630612,0x16cb6392d8e4b65b,0x170765c1d970b85c,0x44221208844225c,0x603009048241211,0x16cb65bc30603185,0x170b85c2e16cb65b,0x241387048441209,0x16c2211088441209,0x170b85c2e16cb65b,0x24120904824b85c,0x24b809048241209,0x16cb65b2d96c1209,0x16cb65c2e170b85b,0x710182d96cb65b,0x642418096242219,0x100011,0x90480cc50f00800,0x9448241c8907224,0xec4a3b1d8944a25,0x5ec3219c60971625,0x643218,0x6203018c863f1d8d,0x904824126287991,0x944a25128944824,0xc90000025,0xf03219ca64c3219,0x944a24120904995,0x4a25,0,0x900000000940000,0x904824120904824,0x944a25128944a25,0x904824120904825,0x6431960c8072218,0x904824000000000,0x944a25128904824,0x64317c0c8672e25,0x904800000000019,0x944a25120904824,0x33000000944a25,0x944824120900000,0x944a25,0x904824000000000,0x12f0a17258904824,0x63f1d8d0582c160b,0x302f9a0be648790,0x361b0d86c361b19a,0x2d1088442211088,0x10c960b0582f360b,0x12c24170892f384b,0x361b0d86c04b3a11,0x2c160b442211088,0x10160b05810160b,0x2c160b0582c160b,0x4860b0582d100b,0x361b0d86c3600399,0x361b0884422110d8,0x221b0d81cb6072d8,0x221103b440ed1088,0x61b0d86c361b0d8,0x60259e0884c0188,0x67c0204008442612,0x100201008074001,0xc0603005e648604,0xc46230180e46039,0x4c62311d8c47631,0x402010084c317d,0x6873243c8e203018,0xc06030180c347a2,0xc46231188c46230,0x4c020100e900201,0x69f4c1309e948613,0xc46231180c06030,0x40201008040231,0x40201008040201,0xc06001008046201,0xc46030180c06030,0xc46231188c46231,0x606030180c06030,0x42618d404c0191,0xc06001008075201,0xc46231180c06030,0x402130c5f82631,0xc06030180c00201,0xc46231188c46230,0xc0020100ea80201,0xc46231188c06030,0x40201008040201,0xc06030180c06001,0x4b56112a02f3417,0x30080c089502417,0x628780406030180c,0x414730582c140000,0xee0d06834160a39,0x5ca854834187706,0x30180c06150a986,0x68f45a1cd05f143c,0x41a0b0582c160b05,0x3019068341a0d06,0x1535a540603019ac,0x41a0d0582c160a3c,0x30180c060320d06,0x320c0c06030180c,0x4160b0582c14180c,0x4160b068341a0d05,0x44221182c160b05,0x1148bafd70470e11,0x6ab499bcc64b63b0,0x271389c4e27139ac,0x1008044c2613098,0x270221108ec82211,0x261309c4e271389c,0x11769b34c2613098,0x271389c4e1176db5,0x271303b4c0ed3098,0x261309c4e271389c,0x271389c4e2713098,0x381c1108844229c,0x6948643ca64c1c0e,0x4825b8096dc25ad,0x5d37412dc8482412,0x2c96574ba5d2e974,0x6c81c110703964b2,0x442211070381c0e,0x482011090442211,0x2c964b2ba5d2e974,0x381c0e072c964b2,0x38080e07038080e,0x381c0e070381c0e,0x441e11070381cb2,0x2cae974ba5d2e974,0xe6e974ba2c964b2,0x2c964b2ba5d07374,0x5d2e8b2590ed643b,0x482412ba5d2e974,0x4823bc0904825bb,0x40201008010200e,0x5e6f20d088440810,0x5eaf3791cde47379,0x5eaf43bbd0eef57a,0x402010088442211,0xf34fa6ce6547810,0x5eaf379bcde6f379,0x402210085eaf57a,0x442411088442010,0x5eaf379bcde42211,0x402010085eaf57a,0x5e82010080402010,0x5e6f379bc8402010,0x5e6f57abd5eaf379,0x179bcde6f379]) n63_cfg n63_l7 n63_len7 rfl (by decide +kernel)
def n63_d8 : List (List Nat) := n63_d8_0
theorem n63_l8 : LevelN true n63_T 8 n63_d8 := n63_l8_0
def n63_x8 := toC16 n63_d8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_len8 : 11 = n63_d8.length := by decide +kernel
def n63_d9_0 : List (List Nat) := [[w175,w219,w238,w294,w346,w361]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l9_0 : LevelN true n63_T 9 n63_d9_0 :=
  levelStep_fast (nl := 11) (nx := n63_x8) (hintWords 512 7 [0x10080408df2f611,0x60b0380bfdfafa04,0xec72391c8e47239,0x130604020ec763b,0xe70a11c20440804,0xec763b1d8e47239,0x100804020100804,0x1008041d8100804,0xec72391c8e47239,0xe472391c8ec763b,0x7239]) n63_cfg n63_l8 n63_len8 rfl (by decide +kernel)
def n63_d9 : List (List Nat) := n63_d9_0
theorem n63_l9 : LevelN true n63_T 9 n63_d9 := n63_l9_0
def n63_x9 := toC16 n63_d9
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_len9 : 1 = n63_d9.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_L : LowN true n63_R n63_T 10 :=
  lowSearch n63_B n63_l9 (by decide +kernel)


def raw : Nat := 6163454250744347900
def wit : Circuit := ⟨[⟨.and, [3, 0]⟩, ⟨.and, [5, 4]⟩, ⟨.and, [1, 0]⟩, ⟨.not, [7]⟩, ⟨.and, [6, 4]⟩, ⟨.or, [2, 1]⟩, ⟨.or, [9, 3]⟩, ⟨.not, [10]⟩, ⟨.or, [12, 8]⟩, ⟨.or, [11, 7]⟩, ⟨.and, [15, 14]⟩, ⟨.and, [16, 13]⟩], 17⟩
theorem legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) 12 :=
  ⟨wit, legal, by decide, witOK_sound legal (by decide +kernel)⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) t) : 12 ≤ t := by
  by_contra! hlt
  exact tooSmall_two_not (T := raw) (Tp := n63_T) (V := 12) (p0 := 2) (p1 := 50) (p2 := 51) (p3 := 59)
    (by decide +kernel) (by decide +kernel) n63_B n63_L h hlt

end PEqualNP.Outside.V_meta_128001__k12

theorem PEqualNP.Outside.V_meta_128001__k12 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6163454250744347900 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6163454250744347900 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_128001__k12.upper, PEqualNP.Outside.V_meta_128001__k12.lower⟩
