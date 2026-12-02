import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127600__k12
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

def w0 : Nat := 0x44f4000044f4

def w1 : Nat := 0xaafa0000aafa

def w2 : Nat := 0xccfc0000ccfc

def w3 : Nat := 0xeefe0000eefe

def w4 : Nat := 0xfcfc0000fcfc

def w5 : Nat := 0xfef00000fef0

def w6 : Nat := 0xfff00000fff0

def w7 : Nat := 0xaaaaa000aaaaa

def w8 : Nat := 0xe000e000e000e

def w9 : Nat := 0xf0000000f0000

def w10 : Nat := 0x30003000300030

def w11 : Nat := 0x33000000330000

def w12 : Nat := 0x50005000500050

def w13 : Nat := 0x50505000505050

def w14 : Nat := 0x55000000550000

def w15 : Nat := 0xaaaaaa00aaaaaa

def w16 : Nat := 0xe000e000e000e0

def w17 : Nat := 0xee000000ee0000

def w18 : Nat := 0xee00aa00ee00aa

def w19 : Nat := 0xee00ee00ee00ee

def w20 : Nat := 0xeeeeee00eeeeee

def w21 : Nat := 0xf0000000f00000

def w22 : Nat := 0xf000f000f000f0

def w23 : Nat := 0xf0f0f000f0f0f0

def w24 : Nat := 0xfa00aa00fa00aa

def w25 : Nat := 0xfa00fa00fa00fa

def w26 : Nat := 0xfafafa00fafafa

def w27 : Nat := 0xfc00fc00fc00fc

def w28 : Nat := 0xfcfcfc00fcfcfc

def w29 : Nat := 0xfe00aa00fe00aa

def w30 : Nat := 0xfe00ee00fe00ee

def w31 : Nat := 0xfe00fe00fe00fe

def w32 : Nat := 0xff000000ff0000

def w33 : Nat := 0x202aaaa0202aaaa

def w34 : Nat := 0x300030003000300

def w35 : Nat := 0x300ff000300ff00

def w36 : Nat := 0x303000003030000

def w37 : Nat := 0x500050005000500

def w38 : Nat := 0x500550005005500

def w39 : Nat := 0x505000005050000

def w40 : Nat := 0xa0a0a0a0a0a0a0a

def w41 : Nat := 0xa0aaaaa0a0aaaaa

def w42 : Nat := 0xc0c0c0c0c0c0c0c

def w43 : Nat := 0xe000e000e000e00

def w44 : Nat := 0xe0e00000e0e0000

def w45 : Nat := 0xe0e0e0e0e0e0e0e

def w46 : Nat := 0xe0eeeee0e0eeeee

def w47 : Nat := 0xeee0eee0eee0eee

def w48 : Nat := 0xf0000000f000000

def w49 : Nat := 0xf000f000f000f00

def w50 : Nat := 0xf00ff000f00ff00

def w51 : Nat := 0xf0a0a0a0f0a0a0a

def w52 : Nat := 0xf0a0f0a0f0a0f0a

def w53 : Nat := 0xf0affaa0f0affaa

def w54 : Nat := 0xf0c0f0c0f0c0f0c

def w55 : Nat := 0xf0cffcc0f0cffcc

def w56 : Nat := 0xf0e0f0e0f0e0f0e

def w57 : Nat := 0xf0f00000f0f0000

def w58 : Nat := 0xff00ff00ff00ff0

def w59 : Nat := 0xfff00000fff0000

def w60 : Nat := 0x1010101010101010

def w61 : Nat := 0x1010f0f01010f0f0

def w62 : Nat := 0x10f0101010f01010

def w63 : Nat := 0x10f010f010f010f0

def w64 : Nat := 0x10f0f0f010f0f0f0

def w65 : Nat := 0x1100110011001100

def w66 : Nat := 0x1100ff001100ff00

def w67 : Nat := 0x1111000011110000

def w68 : Nat := 0x11ee11ee11ee11ee

def w69 : Nat := 0x11ff000011ff0000

def w70 : Nat := 0x1e1e1e1e1e1e1e1e

def w71 : Nat := 0x1f001f001f001f00

def w72 : Nat := 0x1f00ff001f00ff00

def w73 : Nat := 0x1f1f00001f1f0000

def w74 : Nat := 0x2202aaaa2202aaaa

def w75 : Nat := 0x2232223222322232

def w76 : Nat := 0x3000300030003000

def w77 : Nat := 0x3000f0f03000f0f0

def w78 : Nat := 0x3030000030300000

def w79 : Nat := 0x3030303030303030

def w80 : Nat := 0x30ff303030ff3030

def w81 : Nat := 0x3232222232322222

def w82 : Nat := 0x3232323232323232

def w83 : Nat := 0x3300000033000000

def w84 : Nat := 0x3300330033003300

def w85 : Nat := 0x3322222233222222

def w86 : Nat := 0x3322332233223322

def w87 : Nat := 0x3330333033303330

def w88 : Nat := 0x3333000033330000

def w89 : Nat := 0x33f300f033f300f0

def w90 : Nat := 0x3f0f33003f0f3300

def w91 : Nat := 0x3f330f003f330f00

def w92 : Nat := 0x4044444440444444

def w93 : Nat := 0x4404440444044404

def w94 : Nat := 0x4404444444044444

def w95 : Nat := 0x4444444444444444

def w96 : Nat := 0x4454444444544444

def w97 : Nat := 0x4454445444544454

def w98 : Nat := 0x4454545444545454

def w99 : Nat := 0x4455444444554444

def w100 : Nat := 0x44f4000044f40000

def w101 : Nat := 0x44f4444444f44444

def w102 : Nat := 0x44f444f444f444f4

def w103 : Nat := 0x44f4f4f444f4f4f4

def w104 : Nat := 0x4544444445444444

def w105 : Nat := 0x4544454445444544

def w106 : Nat := 0x4545444445454444

def w107 : Nat := 0x4c4c4c4c4c4c4c4c

def w108 : Nat := 0x4e0e4e0e4e0e4e0e

def w109 : Nat := 0x4f4444444f444444

def w110 : Nat := 0x5000500050005000

def w111 : Nat := 0x5050000050500000

def w112 : Nat := 0x5050505050505050

def w113 : Nat := 0x5055505050555050

def w114 : Nat := 0x50ff505050ff5050

def w115 : Nat := 0x5150515051505150

def w116 : Nat := 0x5151505051515050

def w117 : Nat := 0x5444544454445444

def w118 : Nat := 0x5450545054505450

def w119 : Nat := 0x5454444454544444

def w120 : Nat := 0x5454545454545454

def w121 : Nat := 0x5500000055000000

def w122 : Nat := 0x5500550055005500

def w123 : Nat := 0x5505000055050000

def w124 : Nat := 0x5505550055055500

def w125 : Nat := 0x5510551055105510

def w126 : Nat := 0x5511550055115500

def w127 : Nat := 0x5544444455444444

def w128 : Nat := 0x5544554455445544

def w129 : Nat := 0x5550505055505050

def w130 : Nat := 0x5550550055505500

def w131 : Nat := 0x5550555055505550

def w132 : Nat := 0x5554555455545554

def w133 : Nat := 0x5555000055550000

def w134 : Nat := 0x55ee55ee55ee55ee

def w135 : Nat := 0x55f500f055f500f0

def w136 : Nat := 0x5f0f55005f0f5500

def w137 : Nat := 0x5f550f005f550f00

def w138 : Nat := 0x7350735073507350

def w139 : Nat := 0x7373505073735050

def w140 : Nat := 0x7530753075307530

def w141 : Nat := 0x7575303075753030

def w142 : Nat := 0x7733550077335500

def w143 : Nat := 0x7755330077553300

def w144 : Nat := 0x8888888888888888

def w145 : Nat := 0x8a8a8a8a8a8a8a8a

def w146 : Nat := 0xa0a0f0f0a0a0f0f0

def w147 : Nat := 0xa0f0a0f0a0f0a0f0

def w148 : Nat := 0xa8a8fcfca8a8fcfc

def w149 : Nat := 0xa8fca8fca8fca8fc

def w150 : Nat := 0xaa00ff00aa00ff00

def w151 : Nat := 0xaa0aaa0aaa0aaa0a

def w152 : Nat := 0xaa88ffccaa88ffcc

def w153 : Nat := 0xaaa0fff0aaa0fff0

def w154 : Nat := 0xaaaaaaaaaaaaaaaa

def w155 : Nat := 0xaaafaaaaaaafaaaa

def w156 : Nat := 0xaabaaabaaabaaaba

def w157 : Nat := 0xaabbaaaaaabbaaaa

def w158 : Nat := 0xaaeeaaeeaaeeaaee

def w159 : Nat := 0xaafa0000aafa0000

def w160 : Nat := 0xaafaaaaaaafaaaaa

def w161 : Nat := 0xaafaaafaaafaaafa

def w162 : Nat := 0xaafafafaaafafafa

def w163 : Nat := 0xaafeaafeaafeaafe

def w164 : Nat := 0xaaff0000aaff0000

def w165 : Nat := 0xaaffaaaaaaffaaaa

def w166 : Nat := 0xabaaabaaabaaabaa

def w167 : Nat := 0xababaaaaababaaaa

def w168 : Nat := 0xaeaeaeaeaeaeaeae

def w169 : Nat := 0xaf00af00af00af00

def w170 : Nat := 0xaf8caf8caf8caf8c

def w171 : Nat := 0xafa0afa0afa0afa0

def w172 : Nat := 0xafaaaaaaafaaaaaa

def w173 : Nat := 0xafaaafaaafaaafaa

def w174 : Nat := 0xafaaffaaafaaffaa

def w175 : Nat := 0xafaeafaeafaeafae

def w176 : Nat := 0xafaf0000afaf0000

def w177 : Nat := 0xafafaaaaafafaaaa

def w178 : Nat := 0xafffaaaaafffaaaa

def w179 : Nat := 0xbaaabaaabaaabaaa

def w180 : Nat := 0xbabaaaaababaaaaa

def w181 : Nat := 0xbabababababababa

def w182 : Nat := 0xbafabafabafabafa

def w183 : Nat := 0xbbaaaaaabbaaaaaa

def w184 : Nat := 0xbbaabbaabbaabbaa

def w185 : Nat := 0xbbbabbbabbbabbba

def w186 : Nat := 0xbbbbaaaabbbbaaaa

def w187 : Nat := 0xc0c0c0c0c0c0c0c0

def w188 : Nat := 0xc0c0f0f0c0c0f0f0

def w189 : Nat := 0xc0f0c0f0c0f0c0f0

def w190 : Nat := 0xc8c8c8c8c8c8c8c8

def w191 : Nat := 0xc8c8fafac8c8fafa

def w192 : Nat := 0xc8fac8fac8fac8fa

def w193 : Nat := 0xcc00ff00cc00ff00

def w194 : Nat := 0xcc0ccc0ccc0ccc0c

def w195 : Nat := 0xcc88ffaacc88ffaa

def w196 : Nat := 0xccc0fff0ccc0fff0

def w197 : Nat := 0xcccccccccccccccc

def w198 : Nat := 0xccdcccdcccdcccdc

def w199 : Nat := 0xccdcdcdcccdcdcdc

def w200 : Nat := 0xccfc0000ccfc0000

def w201 : Nat := 0xccfcccccccfccccc

def w202 : Nat := 0xccfcccfcccfcccfc

def w203 : Nat := 0xccfcfcfcccfcfcfc

def w204 : Nat := 0xccfecceeccfeccee

def w205 : Nat := 0xccfeccfeccfeccfe

def w206 : Nat := 0xccff0000ccff0000

def w207 : Nat := 0xccffccccccffcccc

def w208 : Nat := 0xcf00cf00cf00cf00

def w209 : Nat := 0xcf8acf8acf8acf8a

def w210 : Nat := 0xcfc0cfc0cfc0cfc0

def w211 : Nat := 0xcfcccccccfcccccc

def w212 : Nat := 0xcfcccfcccfcccfcc

def w213 : Nat := 0xcfcecececfcecece

def w214 : Nat := 0xcfcf0000cfcf0000

def w215 : Nat := 0xcfcfcccccfcfcccc

def w216 : Nat := 0xcfff0000cfff0000

def w217 : Nat := 0xdcdcdcdcdcdcdcdc

def w218 : Nat := 0xddccddccddccddcc

def w219 : Nat := 0xddddccccddddcccc

def w220 : Nat := 0xe000e000e000e000

def w221 : Nat := 0xe0e00000e0e00000

def w222 : Nat := 0xe0e0e0e0e0e0e0e0

def w223 : Nat := 0xe0e0eeeee0e0eeee

def w224 : Nat := 0xe0e0f0f0e0e0f0f0

def w225 : Nat := 0xe0eee0eee0eee0ee

def w226 : Nat := 0xe0eeeeeee0eeeeee

def w227 : Nat := 0xe0f0e0f0e0f0e0f0

def w228 : Nat := 0xeaeafafaeaeafafa

def w229 : Nat := 0xeafaeafaeafaeafa

def w230 : Nat := 0xececfcfcececfcfc

def w231 : Nat := 0xecfcecfcecfcecfc

def w232 : Nat := 0xee000000ee000000

def w233 : Nat := 0xee00ee00ee00ee00

def w234 : Nat := 0xee00eeeeee00eeee

def w235 : Nat := 0xee00ff00ee00ff00

def w236 : Nat := 0xee0e0e0eee0e0e0e

def w237 : Nat := 0xee0eee0eee0eee0e

def w238 : Nat := 0xee0eeeeeee0eeeee

def w239 : Nat := 0xeeaaffaaeeaaffaa

def w240 : Nat := 0xeeaeeeaeeeaeeeae

def w241 : Nat := 0xeee0eee0eee0eee0

def w242 : Nat := 0xeeee0000eeee0000

def w243 : Nat := 0xeeeeeeeeeeeeeeee

def w244 : Nat := 0xeefe0000eefe0000

def w245 : Nat := 0xeefeaa0aeefeaa0a

def w246 : Nat := 0xeefeaaaaeefeaaaa

def w247 : Nat := 0xeefecccceefecccc

def w248 : Nat := 0xeefeeeeeeefeeeee

def w249 : Nat := 0xeefeeefeeefeeefe

def w250 : Nat := 0xeeff0000eeff0000

def w251 : Nat := 0xeeffaaaaeeffaaaa

def w252 : Nat := 0xef00ef00ef00ef00

def w253 : Nat := 0xefaaefaaefaaefaa

def w254 : Nat := 0xefeeeeeeefeeeeee

def w255 : Nat := 0xefef0000efef0000

def w256 : Nat := 0xefefaaaaefefaaaa

def w257 : Nat := 0xf0000000f0000000

def w258 : Nat := 0xf000f000f000f000

def w259 : Nat := 0xf000f0f0f000f0f0

def w260 : Nat := 0xf000ff00f000ff00

def w261 : Nat := 0xf010f010f010f010

def w262 : Nat := 0xf0a0a0a0f0a0a0a0

def w263 : Nat := 0xf0a0f0a0f0a0f0a0

def w264 : Nat := 0xf0a0ffaaf0a0ffaa

def w265 : Nat := 0xf0c0f0c0f0c0f0c0

def w266 : Nat := 0xf0c0ffccf0c0ffcc

def w267 : Nat := 0xf0e0f0e0f0e0f0e0

def w268 : Nat := 0xf0f00000f0f00000

def w269 : Nat := 0xf0f0f0f0f0f0f0f0

def w270 : Nat := 0xf0fef0fef0fef0fe

def w271 : Nat := 0xf0ff0000f0ff0000

def w272 : Nat := 0xf0fff0f0f0fff0f0

def w273 : Nat := 0xf100f100f100f100

def w274 : Nat := 0xf1f0f1f0f1f0f1f0

def w275 : Nat := 0xf1f10000f1f10000

def w276 : Nat := 0xf1f1f0f0f1f1f0f0

def w277 : Nat := 0xf333f000f333f000

def w278 : Nat := 0xf3f03300f3f03300

def w279 : Nat := 0xf3f0f3f0f3f0f3f0

def w280 : Nat := 0xf3f3f0f0f3f3f0f0

def w281 : Nat := 0xf555f000f555f000

def w282 : Nat := 0xf5f00000f5f00000

def w283 : Nat := 0xf5f05500f5f05500

def w284 : Nat := 0xf5f0f5f0f5f0f5f0

def w285 : Nat := 0xf5f5f0f0f5f5f0f0

def w286 : Nat := 0xf8f8f8f8f8f8f8f8

def w287 : Nat := 0xfa00aa00fa00aa00

def w288 : Nat := 0xfa00fa00fa00fa00

def w289 : Nat := 0xfa00fafafa00fafa

def w290 : Nat := 0xfa0afa0afa0afa0a

def w291 : Nat := 0xfaaaaaaafaaaaaaa

def w292 : Nat := 0xfaaafaaafaaafaaa

def w293 : Nat := 0xfaaafafafaaafafa

def w294 : Nat := 0xfaaaffaafaaaffaa

def w295 : Nat := 0xfac8fac8fac8fac8

def w296 : Nat := 0xfaeafaeafaeafaea

def w297 : Nat := 0xfafa0000fafa0000

def w298 : Nat := 0xfafaaaaafafaaaaa

def w299 : Nat := 0xfafafafafafafafa

def w300 : Nat := 0xfaffaaaafaffaaaa

def w301 : Nat := 0xfc00fc00fc00fc00

def w302 : Nat := 0xfc00fcfcfc00fcfc

def w303 : Nat := 0xfc0cfc0cfc0cfc0c

def w304 : Nat := 0xfca8fca8fca8fca8

def w305 : Nat := 0xfcccfcccfcccfccc

def w306 : Nat := 0xfcfc0000fcfc0000

def w307 : Nat := 0xfcfcccccfcfccccc

def w308 : Nat := 0xfcfcfcfcfcfcfcfc

def w309 : Nat := 0xfcff0000fcff0000

def w310 : Nat := 0xfcfff0f0fcfff0f0

def w311 : Nat := 0xfe00aa00fe00aa00

def w312 : Nat := 0xfe00ee00fe00ee00

def w313 : Nat := 0xfe00fe00fe00fe00

def w314 : Nat := 0xfeaafeaafeaafeaa

def w315 : Nat := 0xfef00000fef00000

def w316 : Nat := 0xfef0f0f0fef0f0f0

def w317 : Nat := 0xfef0fef0fef0fef0

def w318 : Nat := 0xfef0fefefef0fefe

def w319 : Nat := 0xfefe0000fefe0000

def w320 : Nat := 0xfefeaaaafefeaaaa

def w321 : Nat := 0xfefeeeeefefeeeee

def w322 : Nat := 0xfefef0f0fefef0f0

def w323 : Nat := 0xfefefefefefefefe

def w324 : Nat := 0xff000000ff000000

def w325 : Nat := 0xff00aa00ff00aa00

def w326 : Nat := 0xff00ff00ff00ff00

def w327 : Nat := 0xff01aa00ff01aa00

def w328 : Nat := 0xff0eff0eff0eff0e

def w329 : Nat := 0xff0f0000ff0f0000

def w330 : Nat := 0xff0fff00ff0fff00

def w331 : Nat := 0xff10ff10ff10ff10

def w332 : Nat := 0xff110000ff110000

def w333 : Nat := 0xff11ff00ff11ff00

def w334 : Nat := 0xff303030ff303030

def w335 : Nat := 0xff30ff30ff30ff30

def w336 : Nat := 0xff33ff00ff33ff00

def w337 : Nat := 0xff505050ff505050

def w338 : Nat := 0xff50ff50ff50ff50

def w339 : Nat := 0xff55ff00ff55ff00

def w340 : Nat := 0xffaa0000ffaa0000

def w341 : Nat := 0xffaaaaaaffaaaaaa

def w342 : Nat := 0xffaaffaaffaaffaa

def w343 : Nat := 0xffafaaaaffafaaaa

def w344 : Nat := 0xffcc0000ffcc0000

def w345 : Nat := 0xffccccccffcccccc

def w346 : Nat := 0xffccffccffccffcc

def w347 : Nat := 0xffe0ff00ffe0ff00

def w348 : Nat := 0xffe0ffe0ffe0ffe0

def w349 : Nat := 0xffee0000ffee0000

def w350 : Nat := 0xffeeaaaaffeeaaaa

def w351 : Nat := 0xffeeeeeeffeeeeee

def w352 : Nat := 0xffeeff00ffeeff00

def w353 : Nat := 0xffeeffeeffeeffee

def w354 : Nat := 0xfff00000fff00000

def w355 : Nat := 0xfff0f0f0fff0f0f0

def w356 : Nat := 0xfff0ff00fff0ff00

def w357 : Nat := 0xfff0fff0fff0fff0

def w358 : Nat := 0xfff10000fff10000

def w359 : Nat := 0xfffa0000fffa0000

def w360 : Nat := 0xfffaaaaafffaaaaa

def w361 : Nat := 0xfffafafafffafafa

def w362 : Nat := 0xfffaffaafffaffaa

def w363 : Nat := 0xfffafffafffafffa

def w364 : Nat := 0xfffc0000fffc0000

def w365 : Nat := 0xfffcccccfffccccc

def w366 : Nat := 0xfffcff00fffcff00

def w367 : Nat := 0xfffcfffcfffcfffc

def w368 : Nat := 0xffff0000ffff0000

def w369 : Nat := 0xffff3300ffff3300

def w370 : Nat := 0xffffaaaaffffaaaa

def w371 : Nat := 0xffffaafaffffaafa

def w372 : Nat := 0xffffffff00000000

def n12_T : Nat := 0x2e2e2e2e2e2e2e2e
def n12_R : List Nat := [0,1,2]
def n12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_B : baseOK n12_T n12_R n12_E = true := by decide +kernel
def n12_Z : List SliceD := []
theorem n12_Z_ok : ∀ s ∈ n12_Z, SliceProp true n12_R n12_T s := by simp [n12_Z]
def n12_C : List (Nat × List (Nat × Nat × Nat)) := []
def n12_t : Tabs := (n12_C.map (mkCut true n12_Z),[],[],[1,2,3,5],[0,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_tp : TabsP true n12_R n12_T n12_t :=
  mkTabsP (cutsGood n12_Z_ok (by decide +kernel)) (by decide +kernel)
def n12_PM : List Nat := [2,4,8,32]
def n12_QM : List Nat := [1,16,64,0x80]
def n12_C16 := toC16 n12_t.cuts
def n12_K16 := toC16 (n12_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_cfg : DagCfg true n12_R n12_T n12_E n12_t 0 0 15 4 4 16 0x1111 0xffff n12_PM n12_QM n12_C16 n12_K16 := mkDagCfg n12_B n12_tp (by decide +kernel)
def n12_d2_0 : List (List Nat) := [[w154,w197,w269]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_l2_0 : LevelN true n12_T 2 n12_d2_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n12_cfg (LevelN_nil true n12_T 1) rfl rfl (by decide +kernel)
def n12_d2 : List (List Nat) := n12_d2_0
theorem n12_l2 : LevelN true n12_T 2 n12_d2 := n12_l2_0
def n12_x2 := toC16 n12_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_len2 : 1 = n12_d2.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_L : LowN true n12_R n12_T 3 :=
  lowSearch n12_B n12_l2 (by decide +kernel)

def n15_T : Nat := 0x4e4e4e4e4e4e4e4e
def n15_R : List Nat := [0,1,2]
def n15_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_B : baseOK n15_T n15_R n15_E = true := by decide +kernel
def n15_Z : List SliceD := []
theorem n15_Z_ok : ∀ s ∈ n15_Z, SliceProp true n15_R n15_T s := by simp [n15_Z]
def n15_C : List (Nat × List (Nat × Nat × Nat)) := []
def n15_t : Tabs := (n15_C.map (mkCut true n15_Z),[],[],[1,2,3,6],[0,4,5,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_tp : TabsP true n15_R n15_T n15_t :=
  mkTabsP (cutsGood n15_Z_ok (by decide +kernel)) (by decide +kernel)
def n15_PM : List Nat := [2,4,8,64]
def n15_QM : List Nat := [1,16,32,0x80]
def n15_C16 := toC16 n15_t.cuts
def n15_K16 := toC16 (n15_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_cfg : DagCfg true n15_R n15_T n15_E n15_t 0 0 15 4 4 16 0x1111 0xffff n15_PM n15_QM n15_C16 n15_K16 := mkDagCfg n15_B n15_tp (by decide +kernel)
def n15_d2_0 : List (List Nat) := [[w154,w197,w269]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_l2_0 : LevelN true n15_T 2 n15_d2_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n15_cfg (LevelN_nil true n15_T 1) rfl rfl (by decide +kernel)
def n15_d2 : List (List Nat) := n15_d2_0
theorem n15_l2 : LevelN true n15_T 2 n15_d2 := n15_l2_0
def n15_x2 := toC16 n15_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_len2 : 1 = n15_d2.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_L : LowN true n15_R n15_T 3 :=
  lowSearch n15_B n15_l2 (by decide +kernel)

def n16_T : Nat := 0x4242424242424242
def n16_R : List Nat := [0,1,2]
def n16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_B : baseOK n16_T n16_R n16_E = true := by decide +kernel
def n16_Z : List SliceD := []
theorem n16_Z_ok : ∀ s ∈ n16_Z, SliceProp true n16_R n16_T s := by simp [n16_Z]
def n16_C : List (Nat × List (Nat × Nat × Nat)) := []
def n16_t : Tabs := (n16_C.map (mkCut true n16_Z),[],[[],[1]],[1,6],[0,2,3,4,5,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_tp : TabsP true n16_R n16_T n16_t :=
  mkTabsP (cutsGood n16_Z_ok (by decide +kernel)) (by decide +kernel)
def n16_PM : List Nat := [2,64]
def n16_QM : List Nat := [1,4,8,16,32,0x80]
def n16_C16 := toC16 n16_t.cuts
def n16_K16 := toC16 (n16_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_cfg : DagCfg true n16_R n16_T n16_E n16_t 0 0 63 2 6 64 65 0xfff n16_PM n16_QM n16_C16 n16_K16 := mkDagCfg n16_B n16_tp (by decide +kernel)
def n16_d2_0 : List (List Nat) := [[w154,w197,w286],[w107,w154,w269],[w154,w190,w269],[w45,w154,w197],[w40,w112,w197],[w154,w187,w308],[w168,w197,w269],[w145,w197,w269]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_l2_0 : LevelN true n16_T 2 n16_d2_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n16_cfg (LevelN_nil true n16_T 1) rfl rfl (by decide +kernel)
def n16_d2 : List (List Nat) := n16_d2_0
theorem n16_l2 : LevelN true n16_T 2 n16_d2 := n16_l2_0
def n16_x2 := toC16 n16_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_len2 : 8 = n16_d2.length := by decide +kernel
def n16_d3_0 : List (List Nat) := [[w144,w154,w197,w269],[w154,w197,w243,w269],[w40,w154,w197,w269],[w95,w154,w197,w269],[w154,w187,w197,w269],[w154,w197,w269,w308],[w42,w154,w197,w269]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_l3_0 : LevelN true n16_T 3 n16_d3_0 :=
  levelStep_fast (nl := 8) (nx := n16_x2) (hintWords 16 16 [0xf655c43a90]) n16_cfg n16_l2 n16_len2 rfl (by decide +kernel)
def n16_d3 : List (List Nat) := n16_d3_0
theorem n16_l3 : LevelN true n16_T 3 n16_d3 := n16_l3_0
def n16_x3 := toC16 n16_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_len3 : 7 = n16_d3.length := by decide +kernel
def n16_d4_0 : List (List Nat) := [[w154,w197,w269]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_l4_0 : LevelN true n16_T 4 n16_d4_0 :=
  levelStep_fast (nl := 7) (nx := n16_x3) (hintWords 16 16 [0xd654a2873910]) n16_cfg n16_l3 n16_len3 rfl (by decide +kernel)
def n16_d4 : List (List Nat) := n16_d4_0
theorem n16_l4 : LevelN true n16_T 4 n16_d4 := n16_l4_0
def n16_x4 := toC16 n16_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_len4 : 1 = n16_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_L : LowN true n16_R n16_T 5 :=
  lowSearch n16_B n16_l4 (by decide +kernel)

def n17_T : Nat := 0x42ee42ee42ee42ee
def n17_R : List Nat := [0,1,2,3]
def n17_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,9,13),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_B : baseOK n17_T n17_R n17_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_s0 : SliceProp true n17_R n17_T (0xff00,5,[0,1,2],false) :=
  mkSlice (w := 8) n17_B n16_B n16_L (by decide +kernel)
def n17_Z : List SliceD := [(0xff00,5,[0,1,2],false)]
theorem n17_Z_ok : ∀ s ∈ n17_Z, SliceProp true n17_R n17_T s := by
  simp only [n17_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n17_s0
def n17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,0,1)]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(3,0,1)]),(0,[(0,0,2)]),(0,[(1,0,2)]),(0,[(2,0,2)]),(0,[(3,0,2)]),(0,[(0,1,2)]),(0,[(1,1,2)]),(0,[(2,1,2)]),(0,[(3,1,2)])]
def n17_t : Tabs := (n17_C.map (mkCut true n17_Z),[],[],[1,2,3,5,6,7,9,14],[0,4,8,10,11,12,13,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_tp : TabsP true n17_R n17_T n17_t :=
  mkTabsP (cutsGood n17_Z_ok (by decide +kernel)) (by decide +kernel)
def n17_PM : List Nat := [2,4,8,32,64,0x80,0x200,0x4000]
def n17_QM : List Nat := [1,16,0x100,0x400,0x800,0x1000,0x2000,0x8000]
def n17_C16 := toC16 n17_t.cuts
def n17_K16 := toC16 (n17_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_cfg : DagCfg true n17_R n17_T n17_E n17_t 13 13 255 8 8 256 0x101010101010101 0xffffffffffffffff n17_PM n17_QM n17_C16 n17_K16 := mkDagCfg n17_B n17_tp (by decide +kernel)
def n17_d5_0 : List (List Nat) := [[w154,w197,w269,w326]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_l5_0 : LevelN true n17_T 5 n17_d5_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 16 [0xcba9000087654321,0]) n17_cfg (LevelN_nil true n17_T 4) rfl rfl (by decide +kernel)
def n17_d5 : List (List Nat) := n17_d5_0
theorem n17_l5 : LevelN true n17_T 5 n17_d5 := n17_l5_0
def n17_x5 := toC16 n17_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_len5 : 1 = n17_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_L : LowN true n17_R n17_T 6 :=
  lowSearch n17_B n17_l5 (by decide +kernel)

def n28_T : Nat := 0x424e424e424e424e
def n28_R : List Nat := [0,1,2,3]
def n28_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_B : baseOK n28_T n28_R n28_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_s0 : SliceProp true n28_R n28_T (0xff00,5,[0,1,2],false) :=
  mkSlice (w := 8) n28_B n16_B n16_L (by decide +kernel)
def n28_Z : List SliceD := [(0xff00,5,[0,1,2],false)]
theorem n28_Z_ok : ∀ s ∈ n28_Z, SliceProp true n28_R n28_T s := by
  simp only [n28_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n28_s0
def n28_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,0,1)]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(3,0,1)]),(0,[(0,0,2)]),(0,[(1,0,2)]),(0,[(2,0,2)]),(0,[(3,0,2)]),(0,[(0,1,2)]),(0,[(1,1,2)]),(0,[(2,1,2)]),(0,[(3,1,2)])]
def n28_t : Tabs := (n28_C.map (mkCut true n28_Z),[],[],[1,2,3,6,9,14],[0,4,5,7,8,10,11,12,13,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_tp : TabsP true n28_R n28_T n28_t :=
  mkTabsP (cutsGood n28_Z_ok (by decide +kernel)) (by decide +kernel)
def n28_PM : List Nat := [2,4,8,64,0x200,0x4000]
def n28_QM : List Nat := [1,16,32,0x80,0x100,0x400,0x800,0x1000,0x2000,0x8000]
def n28_C16 := toC16 n28_t.cuts
def n28_K16 := toC16 (n28_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_cfg : DagCfg true n28_R n28_T n28_E n28_t 13 13 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n28_PM n28_QM n28_C16 n28_K16 := mkDagCfg n28_B n28_tp (by decide +kernel)
def n28_d5_0 : List (List Nat) := [[w154,w197,w269,w326]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_l5_0 : LevelN true n28_T 5 n28_d5_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 16 [0xcba9000087654321,0]) n28_cfg (LevelN_nil true n28_T 4) rfl rfl (by decide +kernel)
def n28_d5 : List (List Nat) := n28_d5_0
theorem n28_l5 : LevelN true n28_T 5 n28_d5 := n28_l5_0
def n28_x5 := toC16 n28_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_len5 : 1 = n28_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_L : LowN true n28_R n28_T 6 :=
  lowSearch n28_B n28_l5 (by decide +kernel)

def n35_T : Nat := 0xfca0fca0fca0fca0
def n35_R : List Nat := [0,1,2,3]
def n35_E : List (Nat × Nat × Nat) := [(0,4,5),(1,8,10),(2,1,5),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_B : baseOK n35_T n35_R n35_E = true := by decide +kernel
def n35_Z : List SliceD := []
theorem n35_Z_ok : ∀ s ∈ n35_Z, SliceProp true n35_R n35_T s := by simp [n35_Z]
def n35_C : List (Nat × List (Nat × Nat × Nat)) := []
def n35_t : Tabs := (n35_C.map (mkCut true n35_Z),[],[],[5,7,10,11,12,13,14,15],[0,1,2,3,4,6,8,9])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_tp : TabsP true n35_R n35_T n35_t :=
  mkTabsP (cutsGood n35_Z_ok (by decide +kernel)) (by decide +kernel)
def n35_PM : List Nat := [32,0x80,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n35_QM : List Nat := [1,2,4,8,16,64,0x100,0x200]
def n35_C16 := toC16 n35_t.cuts
def n35_K16 := toC16 (n35_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_cfg : DagCfg true n35_R n35_T n35_E n35_t 0 0 255 8 8 256 0x101010101010101 0xffffffffffffffff n35_PM n35_QM n35_C16 n35_K16 := mkDagCfg n35_B n35_tp (by decide +kernel)
def n35_d3_0 : List (List Nat) := [[w154,w197,w269,w326]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_l3_0 : LevelN true n35_T 3 n35_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n35_cfg (LevelN_nil true n35_T 2) rfl rfl (by decide +kernel)
def n35_d3 : List (List Nat) := n35_d3_0
theorem n35_l3 : LevelN true n35_T 3 n35_d3 := n35_l3_0
def n35_x3 := toC16 n35_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_len3 : 1 = n35_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_L : LowN true n35_R n35_T 4 :=
  lowSearch n35_B n35_l3 (by decide +kernel)

def n42_T : Nat := 0xefe0efe0efe0efe
def n42_R : List Nat := [0,1,2,3]
def n42_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_B : baseOK n42_T n42_R n42_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_s0 : SliceProp true n42_R n42_T (0x5555,3,[1,2,3],false) :=
  mkSlice (w := 0) n42_B n12_B n12_L (by decide +kernel)
def n42_Z : List SliceD := [(0x5555,3,[1,2,3],false)]
theorem n42_Z_ok : ∀ s ∈ n42_Z, SliceProp true n42_R n42_T s := by
  simp only [n42_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n42_s0
def n42_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n42_t : Tabs := (n42_C.map (mkCut true n42_Z),[],[],[1,2,3,4,5,6,7,9,10,11],[0,8,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_tp : TabsP true n42_R n42_T n42_t :=
  mkTabsP (cutsGood n42_Z_ok (by decide +kernel)) (by decide +kernel)
def n42_PM : List Nat := [2,4,8,16,32,64,0x80,0x200,0x400,0x800]
def n42_QM : List Nat := [1,0x100,0x1000,0x2000,0x4000,0x8000]
def n42_C16 := toC16 n42_t.cuts
def n42_K16 := toC16 (n42_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_cfg : DagCfg true n42_R n42_T n42_E n42_t 1 1 63 10 6 64 0x41041041041041 0xfffffffffffffff n42_PM n42_QM n42_C16 n42_K16 := mkDagCfg n42_B n42_tp (by decide +kernel)
def n42_d3_0 : List (List Nat) := [[w154,w197,w269,w326]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_l3_0 : LevelN true n42_T 3 n42_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 [0]) n42_cfg (LevelN_nil true n42_T 2) rfl rfl (by decide +kernel)
def n42_d3 : List (List Nat) := n42_d3_0
theorem n42_l3 : LevelN true n42_T 3 n42_d3 := n42_l3_0
def n42_x3 := toC16 n42_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_len3 : 1 = n42_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_L : LowN true n42_R n42_T 4 :=
  lowSearch n42_B n42_l3 (by decide +kernel)

def n44_T : Nat := 0xe4e0e4e0e4e0e4e
def n44_R : List Nat := [0,1,2,3]
def n44_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,6,14)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_B : baseOK n44_T n44_R n44_E = true := by decide +kernel
def n44_Z : List SliceD := []
theorem n44_Z_ok : ∀ s ∈ n44_Z, SliceProp true n44_R n44_T s := by simp [n44_Z]
def n44_C : List (Nat × List (Nat × Nat × Nat)) := []
def n44_t : Tabs := (n44_C.map (mkCut true n44_Z),[],[],[1,2,3,6,9,10,11],[0,4,5,7,8,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_tp : TabsP true n44_R n44_T n44_t :=
  mkTabsP (cutsGood n44_Z_ok (by decide +kernel)) (by decide +kernel)
def n44_PM : List Nat := [2,4,8,64,0x200,0x400,0x800]
def n44_QM : List Nat := [1,16,32,0x80,0x100,0x1000,0x2000,0x4000,0x8000]
def n44_C16 := toC16 n44_t.cuts
def n44_K16 := toC16 (n44_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_cfg : DagCfg true n44_R n44_T n44_E n44_t 0 0 511 7 9 512 0x40201008040201 0x7fffffffffffffff n44_PM n44_QM n44_C16 n44_K16 := mkDagCfg n44_B n44_tp (by decide +kernel)
def n44_d3_0 : List (List Nat) := [[w154,w197,w269,w326]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l3_0 : LevelN true n44_T 3 n44_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n44_cfg (LevelN_nil true n44_T 2) rfl rfl (by decide +kernel)
def n44_d3 : List (List Nat) := n44_d3_0
theorem n44_l3 : LevelN true n44_T 3 n44_d3 := n44_l3_0
def n44_x3 := toC16 n44_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_len3 : 1 = n44_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_L : LowN true n44_R n44_T 4 :=
  lowSearch n44_B n44_l3 (by decide +kernel)

def n46_T : Nat := 0xefa0efa0efa0efa0
def n46_R : List Nat := [0,1,2,3]
def n46_E : List (Nat × Nat × Nat) := [(0,4,5),(1,12,14),(2,1,5),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_B : baseOK n46_T n46_R n46_E = true := by decide +kernel
def n46_Z : List SliceD := []
theorem n46_Z_ok : ∀ s ∈ n46_Z, SliceProp true n46_R n46_T s := by simp [n46_Z]
def n46_C : List (Nat × List (Nat × Nat × Nat)) := []
def n46_t : Tabs := (n46_C.map (mkCut true n46_Z),[],[],[5,7,8,9,10,11,13,14,15],[0,1,2,3,4,6,12])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_tp : TabsP true n46_R n46_T n46_t :=
  mkTabsP (cutsGood n46_Z_ok (by decide +kernel)) (by decide +kernel)
def n46_PM : List Nat := [32,0x80,0x100,0x200,0x400,0x800,0x2000,0x4000,0x8000]
def n46_QM : List Nat := [1,2,4,8,16,64,0x1000]
def n46_C16 := toC16 n46_t.cuts
def n46_K16 := toC16 (n46_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_cfg : DagCfg true n46_R n46_T n46_E n46_t 0 0 127 9 7 128 0x102040810204081 0x7fffffffffffffff n46_PM n46_QM n46_C16 n46_K16 := mkDagCfg n46_B n46_tp (by decide +kernel)
def n46_d3_0 : List (List Nat) := [[w154,w197,w269,w326]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_l3_0 : LevelN true n46_T 3 n46_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n46_cfg (LevelN_nil true n46_T 2) rfl rfl (by decide +kernel)
def n46_d3 : List (List Nat) := n46_d3_0
theorem n46_l3 : LevelN true n46_T 3 n46_d3 := n46_l3_0
def n46_x3 := toC16 n46_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_len3 : 1 = n46_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_L : LowN true n46_R n46_T 4 :=
  lowSearch n46_B n46_l3 (by decide +kernel)

def n48_T : Nat := 0x1054105410541054
def n48_R : List Nat := [0,1,2,3]
def n48_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_B : baseOK n48_T n48_R n48_E = true := by decide +kernel
def n48_Z : List SliceD := []
theorem n48_Z_ok : ∀ s ∈ n48_Z, SliceProp true n48_R n48_T s := by simp [n48_Z]
def n48_C : List (Nat × List (Nat × Nat × Nat)) := []
def n48_t : Tabs := (n48_C.map (mkCut true n48_Z),[],[],[2,4,6,12],[0,1,3,5,7,8,9,10,11,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_tp : TabsP true n48_R n48_T n48_t :=
  mkTabsP (cutsGood n48_Z_ok (by decide +kernel)) (by decide +kernel)
def n48_PM : List Nat := [4,16,64,0x1000]
def n48_QM : List Nat := [1,2,8,32,0x80,0x100,0x200,0x400,0x800,0x2000,0x4000,0x8000]
def n48_C16 := toC16 n48_t.cuts
def n48_K16 := toC16 (n48_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_cfg : DagCfg true n48_R n48_T n48_E n48_t 0 0 4095 4 12 4096 0x1001001001 0xffffffffffff n48_PM n48_QM n48_C16 n48_K16 := mkDagCfg n48_B n48_tp (by decide +kernel)
def n48_d3_0 : List (List Nat) := [[w154,w197,w269,w326]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_l3_0 : LevelN true n48_T 3 n48_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n48_cfg (LevelN_nil true n48_T 2) rfl rfl (by decide +kernel)
def n48_d3 : List (List Nat) := n48_d3_0
theorem n48_l3 : LevelN true n48_T 3 n48_d3 := n48_l3_0
def n48_x3 := toC16 n48_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_len3 : 1 = n48_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_L : LowN true n48_R n48_T 4 :=
  lowSearch n48_B n48_l3 (by decide +kernel)

def n49_T : Nat := 0x54fe54fe54fe54fe
def n49_R : List Nat := [0,1,2,3]
def n49_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_B : baseOK n49_T n49_R n49_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_s0 : SliceProp true n49_R n49_T (0x3333,3,[0,2,3],false) :=
  mkSlice (w := 0) n49_B n15_B n15_L (by decide +kernel)
def n49_Z : List SliceD := [(0x3333,3,[0,2,3],false)]
theorem n49_Z_ok : ∀ s ∈ n49_Z, SliceProp true n49_R n49_T s := by
  simp only [n49_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n49_s0
def n49_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n49_t : Tabs := (n49_C.map (mkCut true n49_Z),[],[],[1,2,3,4,5,6,7,10,12,14],[0,8,9,11,13,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_tp : TabsP true n49_R n49_T n49_t :=
  mkTabsP (cutsGood n49_Z_ok (by decide +kernel)) (by decide +kernel)
def n49_PM : List Nat := [2,4,8,16,32,64,0x80,0x400,0x1000,0x4000]
def n49_QM : List Nat := [1,0x100,0x200,0x800,0x2000,0x8000]
def n49_C16 := toC16 n49_t.cuts
def n49_K16 := toC16 (n49_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_cfg : DagCfg true n49_R n49_T n49_E n49_t 1 1 63 10 6 64 0x41041041041041 0xfffffffffffffff n49_PM n49_QM n49_C16 n49_K16 := mkDagCfg n49_B n49_tp (by decide +kernel)
def n49_d3_0 : List (List Nat) := [[w154,w197,w269,w326]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_l3_0 : LevelN true n49_T 3 n49_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 [0]) n49_cfg (LevelN_nil true n49_T 2) rfl rfl (by decide +kernel)
def n49_d3 : List (List Nat) := n49_d3_0
theorem n49_l3 : LevelN true n49_T 3 n49_d3 := n49_l3_0
def n49_x3 := toC16 n49_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_len3 : 1 = n49_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_L : LowN true n49_R n49_T 4 :=
  lowSearch n49_B n49_l3 (by decide +kernel)

def n50_T : Nat := 0x100e100e100e100e
def n50_R : List Nat := [0,1,2,3]
def n50_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_B : baseOK n50_T n50_R n50_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_s0 : SliceProp true n50_R n50_T (0x5555,5,[1,2,3],false) :=
  mkSlice (w := 0) n50_B n16_B n16_L (by decide +kernel)
def n50_Z : List SliceD := [(0x5555,5,[1,2,3],false)]
theorem n50_Z_ok : ∀ s ∈ n50_Z, SliceProp true n50_R n50_T s := by
  simp only [n50_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n50_s0
def n50_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,0,1)]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(3,0,1)]),(0,[(0,0,2)]),(0,[(1,0,2)]),(0,[(2,0,2)]),(0,[(3,0,2)]),(0,[(0,1,2)]),(0,[(1,1,2)]),(0,[(2,1,2)]),(0,[(3,1,2)])]
def n50_t : Tabs := (n50_C.map (mkCut true n50_Z),[],[],[1,2,3,12],[0,4,5,6,7,8,9,10,11,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_tp : TabsP true n50_R n50_T n50_t :=
  mkTabsP (cutsGood n50_Z_ok (by decide +kernel)) (by decide +kernel)
def n50_PM : List Nat := [2,4,8,0x1000]
def n50_QM : List Nat := [1,16,32,64,0x80,0x100,0x200,0x400,0x800,0x2000,0x4000,0x8000]
def n50_C16 := toC16 n50_t.cuts
def n50_K16 := toC16 (n50_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_cfg : DagCfg true n50_R n50_T n50_E n50_t 13 13 4095 4 12 4096 0x1001001001 0xffffffffffff n50_PM n50_QM n50_C16 n50_K16 := mkDagCfg n50_B n50_tp (by decide +kernel)
def n50_d5_0 : List (List Nat) := [[w154,w197,w269,w326]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_l5_0 : LevelN true n50_T 5 n50_d5_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 16 [0,0xcba9876543210]) n50_cfg (LevelN_nil true n50_T 4) rfl rfl (by decide +kernel)
def n50_d5 : List (List Nat) := n50_d5_0
theorem n50_l5 : LevelN true n50_T 5 n50_d5 := n50_l5_0
def n50_x5 := toC16 n50_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_len5 : 1 = n50_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_L : LowN true n50_R n50_T 6 :=
  lowSearch n50_B n50_l5 (by decide +kernel)

def n51_T : Nat := 0x100e54fe100e54fe
def n51_R : List Nat := [0,1,2,3,4]
def n51_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,1,9),(4,4,20)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_B : baseOK n51_T n51_R n51_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_s0 : SliceProp true n51_R n51_T (0x55555555,6,[1,2,3,4],false) :=
  mkSlice (w := 0) n51_B n17_B n17_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_s1 : SliceProp true n51_R n51_T (0x33333333,6,[0,2,3,4],false) :=
  mkSlice (w := 0) n51_B n28_B n28_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_s2 : SliceProp true n51_R n51_T (0xcccccccc,4,[0,2,3,4],true) :=
  mkSlice (w := 2) n51_B n35_B n35_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_s3 : SliceProp true n51_R n51_T (0xf0f0f0f,4,[0,1,3,4],false) :=
  mkSlice (w := 0) n51_B n44_B n44_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_s4 : SliceProp true n51_R n51_T (0xf0f0f0f0,4,[0,1,3,4],true) :=
  mkSlice (w := 4) n51_B n46_B n46_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_s5 : SliceProp true n51_R n51_T (0xff00ff,4,[0,1,2,4],false) :=
  mkSlice (w := 0) n51_B n42_B n42_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_s6 : SliceProp true n51_R n51_T (0xff00ff00,4,[0,1,2,4],false) :=
  mkSlice (w := 8) n51_B n48_B n48_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_s7 : SliceProp true n51_R n51_T (0xffff,4,[0,1,2,3],false) :=
  mkSlice (w := 0) n51_B n49_B n49_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_s8 : SliceProp true n51_R n51_T (0xffff0000,6,[0,1,2,3],false) :=
  mkSlice (w := 16) n51_B n50_B n50_L (by decide +kernel)
def n51_Z : List SliceD := [(0x55555555,6,[1,2,3,4],false),(0x33333333,6,[0,2,3,4],false),(0xcccccccc,4,[0,2,3,4],true),(0xf0f0f0f,4,[0,1,3,4],false),(0xf0f0f0f0,4,[0,1,3,4],true),(0xff00ff,4,[0,1,2,4],false),(0xff00ff00,4,[0,1,2,4],false),(0xffff,4,[0,1,2,3],false),(0xffff0000,6,[0,1,2,3],false)]
theorem n51_Z_ok : ∀ s ∈ n51_Z, SliceProp true n51_R n51_T s := by
  simp only [n51_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact n51_s0
  · exact n51_s1
  · exact n51_s2
  · exact n51_s3
  · exact n51_s4
  · exact n51_s5
  · exact n51_s6
  · exact n51_s7
  · exact n51_s8
def n51_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,0,1)]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(3,0,1)]),(0,[(0,0,2)]),(0,[(1,0,2)]),(0,[(2,0,2)]),(0,[(3,0,2)]),(0,[(0,0,3)]),(0,[(1,0,3)]),(0,[(2,0,3)]),(0,[(3,0,3)]),(0,[(0,1,2)]),(0,[(1,1,2)]),(0,[(2,1,2)]),(0,[(3,1,2)]),(0,[(0,1,3)]),(0,[(1,1,3)]),(0,[(2,1,3)]),(0,[(3,1,3)]),(0,[(0,2,3)]),(0,[(1,2,3)]),(0,[(2,2,3)]),(0,[(3,2,3)]),(1,[]),(1,[(0,1,2)]),(3,[]),(8,[(0,2,3)]),(8,[]),(5,[]),(1,[(1,1,2)]),(4,[]),(8,[(1,2,3)]),(0,[(1,1,2),(0,3,4)]),(7,[]),(1,[(1,1,2),(0,3,4)]),(1,[(2,1,2),(1,0,4)]),(1,[(2,1,2)]),(0,[(2,1,2),(1,0,4)]),(2,[]),(8,[(2,2,3),(1,1,4)]),(8,[(2,2,3)]),(1,[(3,1,2)]),(8,[(3,2,3)]),(1,[(3,0,2)]),(5,[(1,0,1)]),(6,[]),(8,[(1,0,1)]),(8,[(3,0,3),(1,0,1)]),(8,[(1,0,1),(1,1,2)]),(7,[(1,1,2)]),(0,[(0,0,2),(1,1,4)]),(0,[(2,0,3),(1,1,4)]),(0,[(1,0,1),(0,2,4)]),(8,[(1,0,1),(1,2,4)]),(0,[(1,0,1),(0,3,4)]),(1,[(0,1,3)]),(0,[(0,0,2),(2,1,4)]),(8,[(1,0,1),(2,2,4)]),(8,[(3,1,2),(1,0,1)]),(0,[(2,0,3),(2,1,4)]),(8,[(1,0,1),(1,1,3)]),(8,[(1,0,1),(1,3,4)]),(8,[(1,0,1),(2,3,4)]),(8,[(3,1,3),(1,0,1)]),(1,[(3,2,3),(0,0,2)]),(0,[(3,0,2),(2,3,4)]),(1,[(3,2,3)]),(8,[(3,0,1),(1,0,1)]),(0,[(2,1,3),(1,0,4)]),(1,[(0,0,1)]),(1,[(1,0,1)]),(1,[(0,1,3),(1,0,1)]),(0,[(1,0,1),(3,2,4)]),(1,[(1,0,1),(3,2,4)]),(1,[(2,0,1)]),(8,[(1,0,1),(3,2,4)]),(1,[(3,0,1)]),(1,[(0,0,2)]),(1,[(0,0,2),(1,1,4)]),(1,[(0,0,2),(2,1,4)]),(1,[(1,0,2)]),(1,[(2,0,2)]),(8,[(1,0,1),(3,3,4)]),(1,[(3,0,2),(2,3,4)]),(1,[(0,0,3)]),(1,[(3,0,3)]),(1,[(2,1,2),(2,0,4)]),(0,[(2,1,2),(2,0,4)]),(1,[(3,1,2),(2,0,4)]),(8,[(1,0,2)]),(1,[(0,1,3),(2,0,4)]),(1,[(3,1,3)]),(1,[(0,2,3)]),(1,[(0,2,3),(2,0,4)]),(8,[(1,0,1),(3,0,3)]),(8,[(1,0,1),(0,2,4)]),(0,[(0,0,1),(1,2,4)]),(0,[(0,0,1),(2,2,4)]),(1,[(1,0,3)]),(1,[(1,0,1),(0,2,4)]),(1,[(1,0,1),(0,3,4)]),(0,[(2,1,3),(2,0,4)]),(8,[(1,0,1),(0,3,4)]),(0,[(1,0,3),(0,2,4)]),(0,[(1,0,3),(3,2,4)]),(0,[(3,2,3),(0,0,3)]),(8,[(1,0,1),(0,2,3)]),(8,[(0,2,3),(1,0,1)]),(8,[(1,0,1),(1,2,3)]),(0,[(1,1,2),(3,3,4)]),(8,[(2,2,3),(1,0,1)]),(8,[(1,0,1),(3,2,3)]),(8,[(3,2,3),(1,0,1)]),(8,[(1,0,2),(1,0,1)]),(0,[(0,1,3),(0,2,3)]),(8,[(3,0,2),(1,0,1)]),(0,[(3,2,3),(0,2,3)]),(8,[(1,0,1),(1,0,3)]),(8,[(3,0,1)]),(1,[(3,1,2),(1,0,4)]),(1,[(0,1,3),(1,0,4)]),(1,[(0,2,3),(1,0,4)]),(8,[(3,0,1),(1,0,3)]),(8,[(1,0,2),(3,1,4)]),(8,[(2,0,2)]),(8,[(1,0,2),(1,3,4)]),(8,[(1,0,2),(3,3,4)]),(8,[(0,2,3),(1,0,4)]),(8,[(1,0,3)]),(8,[(2,2,3),(1,0,4)]),(1,[(3,0,1),(0,1,3)]),(8,[(3,0,2)]),(8,[(0,0,2)]),(8,[(3,2,3),(1,0,4)]),(8,[(1,0,3),(3,1,4)]),(8,[(1,0,3),(3,2,4)]),(8,[(3,0,3)]),(8,[(2,0,1)]),(8,[(0,0,2),(1,1,4)]),(8,[(2,0,3)]),(8,[(0,0,3)]),(0,[(1,0,1),(3,3,4)]),(0,[(3,0,2),(1,3,4)]),(8,[(1,1,2)]),(1,[(0,1,3),(3,2,4)]),(1,[(2,1,3)]),(8,[(2,1,2)]),(1,[(0,1,3),(1,2,4)]),(1,[(3,1,2),(2,3,4)]),(1,[(1,1,3)]),(1,[(3,2,3),(2,1,4)]),(8,[(3,1,2),(1,0,4)]),(1,[(0,1,2),(2,3,4)]),(8,[(3,1,2)]),(8,[(0,1,2)]),(8,[(1,1,3)]),(1,[(2,2,3)]),(1,[(1,2,3)]),(8,[(3,1,3),(1,0,4)]),(8,[(3,1,3)]),(1,[(2,1,3),(1,2,4)]),(8,[(2,1,3)]),(8,[(0,1,3)]),(8,[(0,2,3),(1,2,3)]),(1,[(1,1,2),(3,3,4)]),(8,[(2,2,3),(2,0,4)]),(1,[(1,2,3),(2,1,4)]),(8,[(2,2,3),(2,1,4)]),(8,[(3,2,3),(1,1,4)])]
def n51_t : Tabs := (n51_C.map (mkCut true n51_Z),[],[[]],[1,2,3,4,5,6,7,10,12,14,17,18,19,28],[0,8,9,11,13,15,16,20,21,22,23,24,25,26,27,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_tp : TabsP true n51_R n51_T n51_t :=
  mkTabsP (cutsGood n51_Z_ok (by decide +kernel)) (by decide +kernel)
def n51_PM : List Nat := [2,4,8,16,32,64,0x80,0x400,0x1000,0x4000,0x20000,0x40000,0x80000,0x10000000]
def n51_QM : List Nat := [1,0x100,0x200,0x800,0x2000,0x8000,0x10000,0x100000,0x200000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x40000000]
def n51_C16 := toC16 n51_t.cuts
def n51_K16 := toC16 (n51_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_cfg : DagCfg true n51_R n51_T n51_E n51_t 171 171 65535 14 16 65536 0x10001000100010001000100010001000100010001000100010001 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffff n51_PM n51_QM n51_C16 n51_K16 := mkDagCfg n51_B n51_tp (by decide +kernel)
def n51_d3_0 : List (List Nat) := [[w120,w243,w326,w354],[w163,w233,w269,w368],[w243,w269,w306,w311],[w181,w243,w326,w354],[w46,w181,w326,w368],[w46,w79,w326,w370],[w243,w269,w347,w370],[w243,w269,w327,w368],[w243,w269,w311,w319],[w46,w60,w326,w370],[w118,w243,w315,w326],[w182,w237,w326,w368]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_l3_0 : LevelN true n51_T 3 n51_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n51_cfg (LevelN_nil true n51_T 2) rfl rfl (by decide +kernel)
def n51_d3_1 : List (List Nat) := [[w249,w269,w325,w368],[w237,w269,w325,w368],[w238,w269,w326,w370],[w62,w243,w326,w370],[w0,w249,w269,w326],[w205,w269,w325,w368],[w197,w245,w269,w326],[w202,w245,w269,w326],[w2,w246,w269,w326],[w199,w268,w326,w341],[w213,w269,w325,w368]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_l3_1 : LevelN true n51_T 3 n51_d3_1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n51_cfg (LevelN_nil true n51_T 2) rfl rfl (by decide +kernel)
def n51_d3 : List (List Nat) := (n51_d3_0 ++ n51_d3_1)
theorem n51_l3 : LevelN true n51_T 3 n51_d3 := (LevelN_append n51_l3_0 n51_l3_1)
def n51_x3 := toC16 n51_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_len3 : 23 = n51_d3.length := by decide +kernel
def n51_d4_0 : List (List Nat) := [[w161,w249,w269,w326,w368],[w122,w243,w269,w306,w326],[w142,w243,w269,w326,w368],[w120,w243,w326,w357,w368],[w22,w120,w243,w326,w368],[w120,w243,w268,w326,w368],[w57,w120,w243,w326,w368],[w22,w154,w233,w308,w368],[w27,w154,w233,w269,w368],[w154,w243,w308,w326,w354],[w154,w237,w308,w326,w368],[w163,w243,w269,w326,w368]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_l4_0 : LevelN true n51_T 4 n51_d4_0 :=
  levelStep_fast (nl := 23) (nx := n51_x3) (hintWords 256 8 [0xacabac30ab]) n51_cfg n51_l3 n51_len3 rfl (by decide +kernel)
def n51_d4_1 : List (List Nat) := [[w243,w269,w306,w320,w326],[w181,w243,w326,w357,w368],[w22,w181,w243,w326,w368],[w181,w243,w268,w326,w368],[w57,w181,w243,w326,w368],[w125,w243,w269,w326,w368],[w79,w154,w243,w326,w354],[w46,w79,w154,w326,w368],[w206,w243,w251,w269,w326],[w45,w154,w206,w269,w326],[w45,w186,w269,w326,w368],[w126,w243,w269,w326,w368]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_l4_1 : LevelN true n51_T 4 n51_d4_1 :=
  levelStep_fast (nl := 23) (nx := n51_x3) (hintWords 256 8 [0x42b0afaeafaead]) n51_cfg n51_l3 n51_len3 rfl (by decide +kernel)
def n51_d4_2 : List (List Nat) := [[w31,w197,w269,w368,w370],[w60,w154,w197,w326,w354],[w161,w197,w233,w269,w368],[w19,w197,w269,w341,w368],[w122,w243,w269,w282,w326],[w122,w249,w269,w326,w368],[w108,w122,w269,w326,w368],[w122,w233,w269,w323,w368],[w31,w122,w243,w269,w368],[w122,w243,w269,w319,w326],[w45,w122,w233,w269,w368],[w122,w243,w269,w331,w368]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_l4_2 : LevelN true n51_T 4 n51_d4_2 :=
  levelStep_fast (nl := 23) (nx := n51_x3) (hintWords 256 8 [0xac]) n51_cfg n51_l3 n51_len3 rfl (by decide +kernel)
def n51_d4_3 : List (List Nat) := [[w19,w134,w243,w269,w368],[w122,w243,w269,w333,w368],[w122,w243,w269,w326,w354],[w122,w237,w269,w326,w368],[w243,w269,w283,w326,w368],[w122,w243,w269,w356,w368],[w136,w243,w269,w326,w368],[w154,w243,w269,w347,w368],[w72,w154,w243,w269,w368],[w70,w154,w269,w326,w368],[w63,w154,w323,w326,w368],[w22,w154,w233,w323,w368]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_l4_3 : LevelN true n51_T 4 n51_d4_3 :=
  levelStep_fast (nl := 23) (nx := n51_x3) (hintWords 256 8 [0xb1]) n51_cfg n51_l3 n51_len3 rfl (by decide +kernel)
def n51_d4_4 : List (List Nat) := [[w31,w154,w233,w269,w368],[w154,w242,w268,w323,w326],[w154,w243,w323,w326,w354],[w154,w237,w323,w326,w368],[w22,w154,w243,w313,w368],[w243,w269,w313,w368,w370],[w154,w243,w313,w317,w368],[w31,w163,w243,w269,w368],[w31,w243,w269,w368,w370],[w243,w269,w319,w320,w326],[w154,w243,w269,w326,w358],[w45,w154,w250,w269,w326]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_l4_4 : LevelN true n51_T 4 n51_d4_4 :=
  levelStep_fast (nl := 23) (nx := n51_x3) (hintWords 256 8 [0xb3b2ac2eab49ac]) n51_cfg n51_l3 n51_len3 rfl (by decide +kernel)
def n51_d4_5 : List (List Nat) := [[w45,w61,w154,w326,w368],[w60,w154,w243,w326,w354],[w46,w60,w154,w326,w368],[w22,w154,w243,w317,w368],[w154,w243,w269,w315,w326],[w118,w243,w317,w326,w368],[w243,w317,w326,w368,w370],[w154,w243,w315,w317,w326],[w5,w154,w243,w317,w326],[w63,w182,w243,w326,w368],[w63,w154,w237,w326,w368],[w63,w243,w326,w368,w370]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_l4_5 : LevelN true n51_T 4 n51_d4_5 :=
  levelStep_fast (nl := 23) (nx := n51_x3) (hintWords 256 8 [0xb6b6b52eb5b4afae,46]) n51_cfg n51_l3 n51_len3 rfl (by decide +kernel)
def n51_d4_6 : List (List Nat) := [[w154,w243,w316,w326,w368],[w64,w154,w243,w326,w368],[w68,w154,w269,w326,w368],[w161,w233,w243,w269,w368],[w233,w243,w269,w341,w368],[w165,w233,w243,w269,w368],[w19,w161,w243,w269,w368],[w19,w243,w269,w341,w368],[w19,w165,w243,w269,w368],[w243,w250,w251,w269,w326],[w242,w243,w269,w298,w326],[w165,w242,w243,w269,w326]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_l4_6 : LevelN true n51_T 4 n51_d4_6 :=
  levelStep_fast (nl := 23) (nx := n51_x3) (hintWords 64 10 [0xb95]) n51_cfg n51_l3 n51_len3 rfl (by decide +kernel)
def n51_d4_7 : List (List Nat) := [[w243,w269,w291,w326,w368],[w178,w243,w269,w326,w368],[w58,w154,w243,w269,w368],[w58,w154,w243,w326,w368],[w131,w243,w269,w326,w354],[w6,w131,w243,w269,w326],[w243,w269,w326,w360,w368],[w243,w269,w326,w354,w360],[w155,w243,w269,w326,w368],[w161,w237,w269,w326,w368],[w249,w269,w326,w368,w370],[w237,w269,w326,w368,w370]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_l4_7 : LevelN true n51_T 4 n51_d4_7 :=
  levelStep_fast (nl := 23) (nx := n51_x3) (hintWords 256 8 [0xb8b76e15]) n51_cfg n51_l3 n51_len3 rfl (by decide +kernel)
def n51_d4_8 : List (List Nat) := [[w160,w243,w269,w326,w368],[w154,w238,w269,w326,w368],[w243,w269,w326,w343,w368],[w172,w243,w269,w326,w368],[w154,w226,w269,w326,w368],[w243,w269,w300,w326,w368],[w130,w243,w269,w326,w368],[w177,w243,w268,w269,w326],[w243,w268,w269,w326,w341],[w124,w243,w269,w326,w368],[w32,w243,w269,w326,w341],[w154,w236,w269,w326,w368]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_l4_8 : LevelN true n51_T 4 n51_d4_8 :=
  levelStep_fast (nl := 23) (nx := n51_x3) (hintWords 256 8 [0x767415b9]) n51_cfg n51_l3 n51_len3 rfl (by decide +kernel)
def n51_d4_9 : List (List Nat) := [[w154,w243,w318,w326,w368],[w62,w154,w243,w326,w368],[w95,w269,w291,w326,w368],[w58,w95,w154,w269,w368],[w58,w95,w154,w326,w368],[w102,w154,w269,w357,w368],[w95,w173,w326,w357,w368],[w95,w269,w326,w360,w368],[w95,w269,w326,w354,w360],[w102,w161,w269,w326,w368],[w102,w249,w269,w326,w368],[w100,w102,w154,w269,w326]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_l4_9 : LevelN true n51_T 4 n51_d4_9 :=
  levelStep_fast (nl := 23) (nx := n51_x3) (hintWords 256 8 [0xbbba]) n51_cfg n51_l3 n51_len3 rfl (by decide +kernel)
def n51_d4_10 : List (List Nat) := [[w0,w102,w154,w269,w326],[w49,w102,w154,w269,w368],[w101,w154,w269,w326,w368],[w95,w160,w269,w326,w368],[w22,w95,w173,w326,w368],[w109,w154,w269,w326,w368],[w95,w172,w269,w326,w368],[w95,w268,w269,w326,w341],[w103,w154,w269,w326,w368],[w122,w197,w282,w299,w326],[w122,w197,w299,w326,w354],[w197,w283,w299,w326,w368]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_l4_10 : LevelN true n51_T 4 n51_d4_10 :=
  levelStep_fast (nl := 23) (nx := n51_x3) (hintWords 256 8 [0xbb]) n51_cfg n51_l3 n51_len3 rfl (by decide +kernel)
def n51_d4_11 : List (List Nat) := [[w122,w197,w299,w356,w368],[w82,w154,w197,w326,w354],[w161,w197,w290,w326,w368],[w197,w268,w299,w326,w341],[w205,w269,w326,w368,w370],[w25,w197,w269,w341,w368],[w154,w197,w217,w326,w354],[w154,w197,w206,w269,w338],[w197,w269,w338,w341,w368],[w112,w197,w326,w354,w360],[w112,w197,w268,w326,w341],[w79,w154,w197,w282,w326]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_l4_11 : LevelN true n51_T 4 n51_d4_11 :=
  levelStep_fast (nl := 23) (nx := n51_x3) (hintWords 256 8 [0xbc74]) n51_cfg n51_l3 n51_len3 rfl (by decide +kernel)
def n51_d4_12 : List (List Nat) := [[w148,w154,w197,w268,w326],[w120,w181,w269,w326,w368],[w120,w184,w269,w326,w368],[w120,w154,w206,w269,w326],[w120,w154,w197,w326,w354],[w154,w206,w308,w326,w357],[w22,w154,w206,w308,w326],[w84,w154,w308,w326,w354],[w84,w154,w308,w356,w368],[w89,w154,w308,w326,w368],[w197,w308,w326,w354,w360],[w7,w197,w308,w326,w354]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_l4_12 : LevelN true n51_T 4 n51_d4_12 :=
  levelStep_fast (nl := 23) (nx := n51_x3) (hintWords 256 8 [0x339292ab]) n51_cfg n51_l3 n51_len3 rfl (by decide +kernel)
def n51_d4_13 : List (List Nat) := [[w161,w197,w269,w306,w326],[w154,w202,w303,w326,w368],[w22,w154,w200,w308,w326],[w197,w268,w308,w326,w341],[w28,w154,w197,w268,w326],[w163,w197,w269,w306,w326],[w4,w163,w197,w269,w326],[w163,w249,w269,w326,w368],[w197,w269,w311,w320,w368],[w29,w197,w269,w320,w368],[w154,w197,w269,w306,w311],[w29,w154,w197,w269,w306]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_l4_13 : LevelN true n51_T 4 n51_d4_13 :=
  levelStep_fast (nl := 23) (nx := n51_x3) (hintWords 256 8 [0xadac]) n51_cfg n51_l3 n51_len3 rfl (by decide +kernel)
def n51_d4_14 : List (List Nat) := [[w197,w269,w306,w311,w320],[w29,w197,w269,w306,w320],[w154,w181,w197,w326,w354],[w79,w197,w326,w354,w360],[w7,w79,w197,w326,w354],[w79,w154,w326,w354,w365],[w79,w197,w268,w326,w341],[w128,w184,w269,w326,w368],[w18,w197,w269,w350,w368],[w161,w197,w206,w269,w326],[w24,w197,w269,w360,w368],[w197,w269,w325,w354,w360]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_l4_14 : LevelN true n51_T 4 n51_d4_14 :=
  levelStep_fast (nl := 23) (nx := n51_x3) (hintWords 256 8 [0xae]) n51_cfg n51_l3 n51_len3 rfl (by decide +kernel)
def n51_d4_15 : List (List Nat) := [[w24,w197,w269,w354,w360],[w97,w161,w269,w326,w368],[w161,w240,w269,w326,w368],[w161,w197,w200,w269,w326],[w161,w200,w202,w269,w326],[w2,w161,w202,w269,w326],[w161,w197,w244,w269,w326],[w249,w269,w326,w368,w371],[w1,w249,w269,w326,w368],[w161,w233,w249,w269,w368],[w31,w161,w249,w269,w368],[w161,w244,w249,w269,w326]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_l4_15 : LevelN true n51_T 4 n51_d4_15 :=
  levelStep_fast (nl := 23) (nx := n51_x3) (hintWords 256 8 [0xb7]) n51_cfg n51_l3 n51_len3 rfl (by decide +kernel)
def n51_d4_16 : List (List Nat) := [[w3,w161,w249,w269,w326],[w161,w247,w269,w326,w368],[w151,w197,w200,w269,w326],[w151,w200,w202,w269,w326],[w2,w151,w202,w269,w326],[w97,w154,w200,w269,w326],[w2,w97,w154,w269,w326],[w202,w246,w269,w326,w368],[w200,w202,w246,w269,w326],[w74,w200,w202,w269,w326],[w202,w269,w326,w341,w368],[w160,w248,w269,w326,w368]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_l4_16 : LevelN true n51_T 4 n51_d4_16 :=
  levelStep_fast (nl := 23) (nx := n51_x3) (hintWords 256 8 [0xbfbfbebd]) n51_cfg n51_l3 n51_len3 rfl (by decide +kernel)
def n51_d4_17 : List (List Nat) := [[w94,w160,w269,w326,w368],[w96,w154,w269,w326,w368],[w172,w254,w269,w326,w368],[w92,w172,w269,w326,w368],[w104,w154,w269,w326,w368],[w197,w269,w298,w312,w368],[w30,w197,w269,w298,w368],[w204,w269,w298,w326,w368],[w197,w268,w326,w341,w361],[w13,w197,w268,w326,w341],[w203,w269,w326,w341,w368],[w199,w269,w326,w341,w368]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_l4_17 : LevelN true n51_T 4 n51_d4_17 :=
  levelStep_fast (nl := 23) (nx := n51_x3) (hintWords 256 8 [0xc033c07f]) n51_cfg n51_l3 n51_len3 rfl (by decide +kernel)
def n51_d4_18 : List (List Nat) := [[w213,w269,w326,w341,w368],[w15,w203,w269,w326,w368],[w98,w154,w269,w326,w368]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_l4_18 : LevelN true n51_T 4 n51_d4_18 :=
  levelStep_fast (nl := 23) (nx := n51_x3) (hintWords 256 8 [0xc1]) n51_cfg n51_l3 n51_len3 rfl (by decide +kernel)
def n51_d4 : List (List Nat) := ((((n51_d4_0 ++ n51_d4_1) ++ (n51_d4_2 ++ n51_d4_3)) ++ ((n51_d4_4 ++ n51_d4_5) ++ (n51_d4_6 ++ (n51_d4_7 ++ n51_d4_8)))) ++ (((n51_d4_9 ++ n51_d4_10) ++ (n51_d4_11 ++ (n51_d4_12 ++ n51_d4_13))) ++ ((n51_d4_14 ++ n51_d4_15) ++ (n51_d4_16 ++ (n51_d4_17 ++ n51_d4_18)))))
theorem n51_l4 : LevelN true n51_T 4 n51_d4 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append n51_l4_0 n51_l4_1) (LevelN_append n51_l4_2 n51_l4_3)) (LevelN_append (LevelN_append n51_l4_4 n51_l4_5) (LevelN_append n51_l4_6 (LevelN_append n51_l4_7 n51_l4_8)))) (LevelN_append (LevelN_append (LevelN_append n51_l4_9 n51_l4_10) (LevelN_append n51_l4_11 (LevelN_append n51_l4_12 n51_l4_13))) (LevelN_append (LevelN_append n51_l4_14 n51_l4_15) (LevelN_append n51_l4_16 (LevelN_append n51_l4_17 n51_l4_18)))))
def n51_x4 := toC16 n51_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_len4 : 219 = n51_d4.length := by decide +kernel
def n51_d5_0 : List (List Nat) := [[w154,w197,w269,w326,w354],[w161,w197,w269,w326,w368],[w154,w202,w269,w326,w368],[w122,w218,w243,w269,w326,w368],[w122,w243,w269,w308,w326,w368],[w79,w122,w243,w269,w326,w368],[w122,w243,w269,w326,w346,w368],[w88,w122,w243,w269,w326,w368],[w122,w197,w269,w323,w326,w368],[w45,w122,w197,w269,w326,w368],[w122,w197,w233,w243,w269,w368],[w19,w122,w197,w243,w269,w368]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_l5_0 : LevelN true n51_T 5 n51_d5_0 :=
  levelStep_fast (nl := 219) (nx := n51_x4) (hintWords 256 8 [0x2424222322222222,0xac2e2928272725ab,0x2f252ead07002e31,0]) n51_cfg n51_l4 n51_len4 rfl (by decide +kernel)
def n51_d5_1 : List (List Nat) := [[w120,w243,w269,w326,w368],[w154,w233,w269,w308,w326,w368],[w154,w242,w269,w308,w326,w368],[w154,w243,w308,w326,w357,w368],[w22,w154,w243,w308,w326,w368],[w154,w243,w268,w308,w326,w368],[w57,w154,w243,w308,w326,w368],[w154,w243,w269,w301,w326,w368],[w27,w154,w243,w269,w326,w368],[w154,w243,w269,w306,w326,w368],[w154,w243,w269,w306,w326],[w181,w243,w269,w326,w368]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_l5_1 : LevelN true n51_T 5 n51_d5_1 :=
  levelStep_fast (nl := 219) (nx := n51_x4) (hintWords 256 8 [0x282830302e2e0000,0x19b3b21bb1b0afae,0xb2afb5b434ae3033,0x362eb135303332b0,0x320037b32700b634,0xac3838b73938,0xb9b8282830302e2e,0xbbba]) n51_cfg n51_l4 n51_len4 rfl (by decide +kernel)
def n51_d5_2 : List (List Nat) := [[w154,w243,w269,w326,w335,w368],[w154,w208,w243,w269,w326,w368],[w154,w214,w243,w269,w326,w368],[w79,w154,w243,w326,w357,w368],[w22,w79,w154,w243,w326,w368],[w79,w154,w243,w268,w326,w368],[w57,w79,w154,w243,w326,w368],[w128,w243,w269,w326,w368],[w154,w243,w265,w269,w326,w368],[w54,w154,w243,w269,w326,w368],[w154,w243,w269,w326,w344,w368],[w184,w243,w269,w326,w368]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_l5_2 : LevelN true n51_T 5 n51_d5_2 :=
  levelStep_fast (nl := 219) (nx := n51_x4) (hintWords 256 8 [0xbdb8003b3a2ebc00,0xbbbe3c3dbab93a,0x3f28283030000000,0x2830300508000000,40]) n51_cfg n51_l4 n51_len4 rfl (by decide +kernel)
def n51_d5_3 : List (List Nat) := [[w154,w243,w269,w279,w326,w368],[w154,w189,w243,w269,w326,w368],[w154,w206,w243,w269,w326,w368],[w154,w206,w243,w269,w326],[w45,w84,w154,w269,w326,w368],[w186,w243,w269,w326,w368],[w154,w243,w269,w280,w326,w368],[w154,w188,w243,w269,w326,w368],[w154,w243,w269,w326,w336,w368],[w154,w193,w243,w269,w326,w368],[w45,w88,w154,w269,w326,w368],[w22,w154,w197,w323,w326,w368]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_l5_3 : LevelN true n51_T 5 n51_d5_3 :=
  levelStep_fast (nl := 219) (nx := n51_x4) (hintWords 256 8 [0x444343bf41004027,0xc02828c0282e43,0x28c12800002e2e00,0x1ec12e00c2004645]) n51_cfg n51_l4 n51_len4 rfl (by decide +kernel)
def n51_d5_4 : List (List Nat) := [[w154,w197,w268,w323,w326,w368],[w154,w197,w269,w313,w368],[w31,w154,w197,w269,w368],[w154,w197,w269,w319,w326],[w60,w154,w197,w326,w357,w368],[w57,w60,w154,w197,w326,w368],[w154,w197,w243,w317,w326,w368],[w63,w154,w197,w243,w326,w368],[w154,w197,w317,w326,w368],[w63,w154,w197,w326,w368],[w22,w154,w197,w233,w269,w368],[w32,w154,w197,w233,w269,w368]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_l5_4 : LevelN true n51_T 5 n51_d5_4 :=
  levelStep_fast (nl := 219) (nx := n51_x4) (hintWords 256 8 [0x2f1e2036361d4937,0x384ac34a4a4b284a,0x34345150c4382338,0x511b3a1b20202020,0x20b228c53a3a]) n51_cfg n51_l4 n51_len4 rfl (by decide +kernel)
def n51_d5_5 : List (List Nat) := [[w19,w154,w197,w258,w269,w368],[w19,w154,w197,w269,w324,w368],[w154,w197,w250,w269,w326],[w47,w154,w197,w269,w326,w368],[w131,w197,w243,w269,w326,w368],[w154,w197,w241,w269,w326,w368],[w154,w197,w243,w269,w326,w354],[w161,w197,w243,w269,w326,w368],[w154,w197,w237,w269,w326,w368],[w154,w197,w225,w269,w326,w368],[w197,w243,w269,w298,w326,w368],[w46,w154,w197,w269,w326,w368]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_l5_5 : LevelN true n51_T 5 n51_d5_5 :=
  levelStep_fast (nl := 219) (nx := n51_x4) (hintWords 256 8 [0x19190055284343c6,0x19c420bdb4243400,0x3ab500590058c519,0x3d00005b1919005a,0xbe4d5c]) n51_cfg n51_l4 n51_len4 rfl (by decide +kernel)
def n51_d5_6 : List (List Nat) := [[w177,w197,w243,w269,w326,w368],[w154,w197,w223,w269,w326,w368],[w197,w243,w269,w326,w341,w368],[w20,w154,w197,w269,w326,w368],[w165,w197,w243,w269,w326,w368],[w154,w197,w234,w269,w326,w368],[w122,w243,w269,w326,w353,w368],[w122,w158,w243,w269,w326,w368],[w122,w243,w269,w284,w326,w368],[w122,w147,w243,w269,w326,w368],[w122,w164,w243,w269,w326,w368],[w122,w222,w243,w269,w326,w368]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_l5_6 : LevelN true n51_T 5 n51_d5_6 :=
  levelStep_fast (nl := 219) (nx := n51_x4) (hintWords 256 8 [0x1519c61935001919,0x20002f19195f0000,0x7002d19072e071b,0x311816c9c831c72e]) n51_cfg n51_l4 n51_len4 rfl (by decide +kernel)
def n51_d5_7 : List (List Nat) := [[w122,w243,w269,w323,w326,w368],[w45,w122,w243,w269,w326,w368],[w60,w122,w243,w269,w326,w368],[w122,w233,w243,w269,w368],[w19,w122,w243,w269,w326,w368],[w19,w122,w243,w269,w368],[w122,w242,w243,w269,w326,w368],[w67,w122,w243,w269,w326,w368],[w122,w243,w269,w326,w357,w368],[w22,w122,w243,w269,w326,w368],[w122,w243,w268,w269,w326,w368],[w57,w122,w243,w269,w326,w368]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_l5_7 : LevelN true n51_T 5 n51_d5_7 :=
  levelStep_fast (nl := 219) (nx := n51_x4) (hintWords 256 8 [0xcd31cccb2ecab62e,0x2e2e00002ece2ebc,0x2e06cdca2e2e072e,0xc2302d3f052e06cf,0xc80e31d10f2ed02e,0x2ed52ed4302ed3d2]) n51_cfg n51_l4 n51_len4 rfl (by decide +kernel)
def n51_d5_8 : List (List Nat) := [[w32,w122,w243,w269,w326,w368],[w45,w154,w222,w269,w326,w368],[w154,w220,w243,w269,w326,w368],[w154,w243,w269,w326,w348,w368],[w16,w154,w243,w269,w326,w368],[w71,w154,w243,w269,w326,w368],[w154,w221,w243,w269,w326,w368],[w73,w154,w243,w269,w326,w368],[w154,w222,w269,w323,w326,w368],[w154,w233,w269,w323,w326,w368],[w154,w242,w269,w323,w326,w368],[w154,w243,w323,w326,w357,w368]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_l5_8 : LevelN true n51_T 5 n51_d5_8 :=
  levelStep_fast (nl := 219) (nx := n51_x4) (hintWords 256 8 [0x2d00623a00301816,0xd661001963590019,0xdbdad9cad80064d7,0xdd34ae30dc48]) n51_cfg n51_l4 n51_len4 rfl (by decide +kernel)
def n51_d5_9 : List (List Nat) := [[w22,w154,w243,w323,w326,w368],[w154,w243,w268,w323,w326,w368],[w57,w154,w243,w323,w326,w368],[w154,w243,w269,w313,w326,w368],[w154,w243,w269,w313,w368],[w31,w154,w243,w269,w326,w368],[w31,w154,w243,w269,w368],[w154,w243,w269,w319,w326,w368],[w154,w243,w269,w319,w326],[w43,w154,w243,w269,w326,w368],[w154,w243,w269,w326,w328,w368],[w8,w154,w243,w269,w326,w368]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_l5_9 : LevelN true n51_T 5 n51_d5_9 :=
  levelStep_fast (nl := 219) (nx := n51_x4) (hintWords 256 8 [0x30dc37b0dfdaafde,0xdf342e362e00b135,0xdfe136e02e366536,0x4ae2dbcb4a2700b6,0x374ae34b4adb28,0xcc3838e466383837,0xe5300019592d0034]) n51_cfg n51_l4 n51_len4 rfl (by decide +kernel)
def n51_d5_10 : List (List Nat) := [[w154,w243,w269,w273,w326,w368],[w44,w154,w243,w269,w326,w368],[w154,w243,w269,w275,w326,w368],[w45,w60,w154,w269,w326,w368],[w45,w154,w233,w269,w326,w368],[w45,w65,w154,w269,w326,w368],[w45,w154,w242,w269,w326,w368],[w45,w67,w154,w269,w326,w368],[w154,w243,w269,w326,w331,w368],[w154,w243,w252,w269,w326,w368],[w154,w243,w255,w269,w326,w368],[w60,w154,w243,w326,w357,w368]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_l5_10 : LevelN true n51_T 5 n51_d5_10 :=
  levelStep_fast (nl := 219) (nx := n51_x4) (hintWords 256 8 [0xcd59d84d00640019,0xbc00cec1e74c67e6,0xb83b003b3a2e2e00,0xe8]) n51_cfg n51_l4 n51_len4 rfl (by decide +kernel)
def n51_d5_11 : List (List Nat) := [[w22,w60,w154,w243,w326,w368],[w60,w154,w243,w268,w326,w368],[w57,w60,w154,w243,w326,w368],[w19,w154,w233,w269,w326,w368],[w154,w233,w243,w317,w326,w368],[w154,w243,w269,w317,w326,w368],[w154,w243,w317,w326,w368],[w63,w154,w233,w243,w326,w368],[w63,w154,w243,w269,w326,w368],[w63,w154,w243,w326,w368],[w154,w232,w243,w269,w326,w368],[w69,w154,w243,w269,w326,w368]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_l5_11 : LevelN true n51_T 5 n51_d5_11 :=
  levelStep_fast (nl := 219) (nx := n51_x4) (hintWords 256 8 [0x4fbbe93b3dbab93a,0x4e003a2e50342e00,0xec34503430eb36ea,0xefeeeae134ed2e34,0xd95900482e513a34,0x2e3a513af1d93af0,0x64f4f300193af2,0x68]) n51_cfg n51_l4 n51_len4 rfl (by decide +kernel)
def n51_d5_12 : List (List Nat) := [[w154,w233,w269,w326,w353,w368],[w154,w233,w243,w258,w269,w368],[w22,w154,w233,w243,w269,w368],[w154,w233,w243,w269,w324,w368],[w32,w154,w233,w243,w269,w368],[w154,w243,w267,w269,w326,w368],[w56,w154,w243,w269,w326,w368],[w154,w243,w269,w326,w349,w368],[w19,w158,w243,w269,w326,w368],[w154,w243,w269,w270,w326,w368],[w154,w243,w261,w269,w326,w368],[w17,w154,w243,w269,w326,w368]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_l5_12 : LevelN true n51_T 5 n51_d5_12 :=
  levelStep_fast (nl := 219) (nx := n51_x4) (hintWords 256 8 [0x15daea28f636f52e,0x3f003f6818f869f7,0x5400194a074f00]) n51_cfg n51_l4 n51_len4 rfl (by decide +kernel)
def n51_d5_13 : List (List Nat) := [[w154,w243,w269,w326,w332,w368],[w19,w65,w154,w269,w326,w368],[w19,w154,w243,w258,w269,w368],[w19,w22,w154,w243,w269,w368],[w19,w154,w243,w269,w324,w368],[w19,w32,w154,w243,w269,w368],[w154,w243,w269,w274,w326,w368],[w154,w227,w243,w269,w326,w368],[w154,w243,w250,w269,w326,w368],[w154,w243,w250,w269,w326],[w154,w243,w269,w322,w326,w368],[w61,w154,w243,w269,w326,w368]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_l5_13 : LevelN true n51_T 5 n51_d5_13 :=
  levelStep_fast (nl := 219) (nx := n51_x4) (hintWords 256 8 [0x1528f94a2df50064,0x40275428fb186afa,0x4343fc5543434000,0x3b67382828e6282e,0xe7]) n51_cfg n51_l4 n51_len4 rfl (by decide +kernel)
def n51_d5_14 : List (List Nat) := [[w154,w243,w269,w326,w352,w368],[w66,w154,w243,w269,w326,w368],[w154,w242,w243,w268,w269,w326],[w32,w154,w242,w243,w269,w326],[w154,w243,w269,w276,w326,w368],[w154,w224,w243,w269,w326,w368],[w154,w243,w269,w326,w333,w368],[w154,w235,w243,w269,w326,w368],[w47,w154,w243,w269,w326,w368],[w22,w154,w243,w258,w326,w368],[w49,w154,w243,w258,w269,w368],[w154,w243,w257,w269,w326,w368]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_l5_14 : LevelN true n51_T 5 n51_d5_14 :=
  levelStep_fast (nl := 219) (nx := n51_x4) (hintWords 256 8 [0xfd39432d003f2d00,0xd0466b4443fedc38,0xff00002e2e00c200,0]) n51_cfg n51_l4 n51_len4 rfl (by decide +kernel)
def n51_d5_15 : List (List Nat) := [[w59,w154,w243,w269,w326,w368],[w154,w243,w258,w269,w357,w368],[w154,w243,w258,w326,w357,w368],[w131,w243,w269,w326,w357,w368],[w131,w243,w269,w326,w368],[w154,w241,w243,w269,w326,w368],[w22,w154,w243,w269,w357,w368],[w49,w154,w243,w326,w357,w368],[w154,w243,w269,w326,w354,w357],[w154,w243,w269,w326,w354,w368],[w154,w243,w269,w326,w354],[w6,w154,w243,w269,w326,w357]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_l5_15 : LevelN true n51_T 5 n51_d5_15 :=
  levelStep_fast (nl := 219) (nx := n51_x4) (hintWords 512 7 [0x40c0102809b40100,0xc06000000643304,0x40c4400000d03200,0x904422370020a6f,0x3744506688884422,0x821bc44e8]) n51_cfg n51_l4 n51_len4 rfl (by decide +kernel)
def n51_d5_16 : List (List Nat) := [[w9,w154,w243,w269,w326,w368],[w22,w161,w243,w269,w326,w368],[w161,w243,w269,w326,w368],[w22,w154,w249,w269,w326,w368],[w154,w249,w269,w326,w368],[w22,w154,w237,w269,w326,w368],[w154,w237,w243,w269,w326,w368],[w154,w237,w269,w326,w368],[w21,w154,w243,w269,w326,w368],[w154,w243,w269,w326,w329,w368],[w22,w49,w154,w243,w269,w368],[w22,w49,w154,w243,w326,w368]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_l5_16 : LevelN true n51_T 5 n51_d5_16 :=
  levelStep_fast (nl := 219) (nx := n51_x4) (hintWords 512 7 [0x6610ab000880107,0xc06000000644aab,0xa04e5913aadf2f6,0xa0502813c259027,0x1603200139661028,0x164b0592c965bc3a,0x3c5bc5985348b259,0x21a70860a0010b,0x20501]) n51_cfg n51_l4 n51_len4 rfl (by decide +kernel)
def n51_d5_17 : List (List Nat) := [[w154,w225,w243,w269,w326,w368],[w48,w154,w243,w269,w326,w368],[w154,w243,w269,w271,w326,w368],[w243,w268,w269,w298,w326,w368],[w243,w269,w298,w326,w368],[w46,w154,w243,w269,w326,w368],[w154,w243,w269,w326,w356,w368],[w50,w154,w243,w269,w326,w368],[w57,w154,w243,w268,w269,w326],[w154,w243,w268,w269,w324,w326],[w57,w177,w243,w269,w326,w368],[w177,w243,w269,w326,w368]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_l5_17 : LevelN true n51_T 5 n51_d5_17 :=
  levelStep_fast (nl := 219) (nx := n51_x4) (hintWords 512 7 [0x2210f140021c5a,0x1cdfa190c8440071,0xf43200000005c2e,0x1ba22006a3a49a5c,0x44c0112170b80022,0xb83219890004474,0x7589000002e]) n51_cfg n51_l4 n51_len4 rfl (by decide +kernel)
def n51_d5_18 : List (List Nat) := [[w154,w223,w243,w269,w326,w368],[w154,w243,w269,w326,w330,w368],[w154,w243,w260,w269,w326,w368],[w243,w269,w324,w326,w341,w368],[w243,w269,w326,w341,w368],[w20,w154,w243,w269,w326,w368],[w154,w243,w269,w326,w355,w368],[w23,w154,w243,w269,w326,w368],[w32,w154,w243,w269,w324,w326],[w32,w165,w243,w269,w326,w368],[w165,w243,w269,w326,w368],[w154,w234,w243,w269,w326,w368]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_l5_18 : LevelN true n51_T 5 n51_d5_18 :=
  levelStep_fast (nl := 219) (nx := n51_x4) (hintWords 512 7 [0xb80114000d43200,0x6432fa7b8562a00,0x542e150a854ef13,0x17c3200000022a77,0xed15004585022,0x6000180c8643018,0xc5fcfb7c0000000,0x1188b9a03200]) n51_cfg n51_l4 n51_len4 rfl (by decide +kernel)
def n51_d5_19 : List (List Nat) := [[w154,w243,w269,w272,w326,w368],[w154,w243,w259,w269,w326,w368],[w22,w95,w154,w258,w326,w368],[w49,w95,w154,w258,w269,w368],[w95,w154,w257,w269,w326,w368],[w59,w95,w154,w269,w326,w368],[w95,w154,w258,w269,w357,w368],[w95,w154,w258,w326,w357,w368],[w22,w95,w154,w269,w357,w368],[w49,w95,w154,w326,w357,w368],[w95,w154,w269,w326,w354,w357],[w95,w154,w269,w326,w354,w368]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_l5_19 : LevelN true n51_T 5 n51_d5_19 :=
  levelStep_fast (nl := 219) (nx := n51_x4) (hintWords 512 7 [0x46e34008c800006c,0x23c6f00474011c]) n51_cfg n51_l4 n51_len4 rfl (by decide +kernel)
def n51_d5_20 : List (List Nat) := [[w95,w154,w269,w326,w354],[w6,w95,w154,w269,w326,w357],[w9,w95,w154,w269,w326,w368],[w22,w102,w154,w269,w326,w368],[w102,w154,w269,w326,w368],[w22,w95,w161,w269,w326,w368],[w95,w161,w269,w326,w368],[w21,w95,w154,w269,w326,w368],[w95,w154,w269,w326,w329,w368],[w22,w49,w95,w154,w269,w368],[w22,w49,w95,w154,w326,w368],[w49,w95,w173,w269,w326,w368]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_l5_20 : LevelN true n51_T 5 n51_d5_20 :=
  levelStep_fast (nl := 219) (nx := n51_x4) (hintWords 512 7 [0x884824120904424,0x480b2221108a3e22,0x4884e2713c863827,0x9641248e09c4f23,0x944a2512aac4a00,0x46e491a004983325,0x4740127]) n51_cfg n51_l4 n51_len4 rfl (by decide +kernel)
def n51_d5_21 : List (List Nat) := [[w95,w173,w269,w326,w368],[w48,w95,w154,w269,w326,w368],[w95,w154,w269,w271,w326,w368],[w95,w268,w269,w298,w326,w368],[w95,w269,w298,w326,w368],[w95,w154,w269,w326,w356,w368],[w50,w95,w154,w269,w326,w368],[w57,w95,w154,w268,w269,w326],[w95,w154,w268,w269,w324,w326],[w95,w154,w269,w326,w330,w368],[w95,w154,w260,w269,w326,w368],[w95,w269,w324,w326,w341,w368]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_l5_21 : LevelN true n51_T 5 n51_d5_21 :=
  levelStep_fast (nl := 219) (nx := n51_x4) (hintWords 512 7 [0x4a24f1d3c9e4f279,0x1e8f47a000025219,0x2295000447a]) n51_cfg n51_l4 n51_len4 rfl (by decide +kernel)
def n51_d5_22 : List (List Nat) := [[w95,w269,w326,w341,w368],[w95,w154,w269,w326,w355,w368],[w23,w95,w154,w269,w326,w368],[w32,w95,w154,w269,w324,w326],[w95,w154,w269,w272,w326,w368],[w95,w154,w259,w269,w326,w368],[w169,w197,w269,w299,w326,w368],[w122,w197,w284,w299,w326,w368],[w122,w147,w197,w299,w326,w368],[w122,w161,w197,w269,w326,w368],[w161,w197,w269,w299,w326,w368],[w82,w122,w197,w269,w326,w368]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_l5_22 : LevelN true n51_T 5 n51_d5_22 :=
  levelStep_fast (nl := 219) (nx := n51_x4) (hintWords 512 7 [0x54f92a3d9ecf67b,0x4b000000ccac4415,0xc8]) n51_cfg n51_l4 n51_len4 rfl (by decide +kernel)
def n51_d5_23 : List (List Nat) := [[w122,w197,w299,w326,w357,w368],[w22,w122,w197,w299,w326,w368],[w122,w197,w268,w299,w326,w368],[w57,w122,w197,w299,w326,w368],[w122,w197,w269,w288,w299,w368],[w25,w122,w197,w269,w299,w368],[w82,w154,w197,w326,w357,w368],[w22,w82,w154,w197,w326,w368],[w82,w154,w197,w268,w326,w368],[w57,w82,w154,w197,w326,w368],[w128,w197,w269,w299,w326,w368],[w154,w197,w269,w295,w326,w368]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_l5_23 : LevelN true n51_T 5 n51_d5_23 :=
  levelStep_fast (nl := 219) (nx := n51_x4) (hintWords 512 7 [0x4c25e5b9703a5a0f,0x4a7d]) n51_cfg n51_l4 n51_len4 rfl (by decide +kernel)
def n51_d5_24 : List (List Nat) := [[w154,w189,w197,w299,w326,w368],[w154,w192,w197,w269,w326,w368],[w154,w197,w206,w269,w299,w326],[w186,w197,w269,w299,w326,w368],[w154,w191,w197,w269,w326,w368],[w154,w197,w299,w326,w354,w368],[w154,w197,w299,w326,w354],[w154,w202,w269,w299,w326,w368],[w22,w161,w197,w299,w326,w368],[w22,w154,w202,w299,w326,w368],[w22,w154,w194,w299,w326,w368],[w22,w154,w197,w290,w326,w368]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_l5_24 : LevelN true n51_T 5 n51_d5_24 :=
  levelStep_fast (nl := 219) (nx := n51_x4) (hintWords 512 7 [0x888c283d1105027,0x4c0412d110804422,0x4c4b227988004020]) n51_cfg n51_l4 n51_len4 rfl (by decide +kernel)
def n51_d5_25 : List (List Nat) := [[w21,w154,w197,w299,w326,w368],[w154,w197,w299,w326,w329,w368],[w154,w197,w299,w326,w356,w368],[w154,w197,w268,w299,w324,w326],[w154,w197,w299,w326,w330,w368],[w32,w154,w197,w269,w288,w368],[w154,w197,w269,w326,w359],[w154,w205,w269,w299,w326,w368],[w154,w205,w269,w326,w368],[w25,w154,w197,w269,w324,w368],[w197,w269,w299,w326,w341,w368],[w23,w154,w197,w299,w326,w368]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_l5_25 : LevelN true n51_T 5 n51_d5_25 :=
  levelStep_fast (nl := 219) (nx := n51_x4) (hintWords 512 7 [0x44749908a5e00,0x9c4e271108c4422,0xa050282589e662f,0x55042340cd26534]) n51_cfg n51_l4 n51_len4 rfl (by decide +kernel)
def n51_d5_26 : List (List Nat) := [[w26,w154,w197,w269,w326,w368],[w165,w197,w269,w299,w326,w368],[w154,w197,w269,w289,w326,w368],[w154,w197,w217,w326,w357,w368],[w22,w154,w197,w217,w326,w368],[w154,w197,w217,w268,w326,w368],[w57,w154,w197,w217,w326,w368],[w84,w154,w197,w269,w338,w368],[w154,w197,w269,w324,w338,w368],[w154,w198,w269,w326,w368],[w154,w169,w197,w269,w346,w368],[w32,w154,w169,w197,w269,w368]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_l5_26 : LevelN true n51_T 5 n51_d5_26 :=
  levelStep_fast (nl := 219) (nx := n51_x4) (hintWords 512 7 [0x2126a00418645000,0x2713cde6c1d]) n51_cfg n51_l4 n51_len4 rfl (by decide +kernel)
def n51_d5_27 : List (List Nat) := [[w112,w154,w197,w269,w306,w326],[w154,w170,w197,w269,w326,w368],[w138,w154,w197,w269,w326,w368],[w112,w184,w197,w269,w326,w368],[w112,w154,w197,w279,w326,w368],[w112,w154,w197,w206,w269,w326],[w139,w154,w197,w269,w326,w368],[w112,w154,w197,w269,w326,w354],[w154,w171,w197,w326,w357,w368],[w112,w154,w197,w326,w354,w357],[w112,w154,w197,w326,w354,w368],[w112,w154,w197,w326,w354]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_l5_27 : LevelN true n51_T 5 n51_d5_27 :=
  levelStep_fast (nl := 219) (nx := n51_x4) (hintWords 512 7 [0x80401e9b1105079,0x8a7022113126a22]) n51_cfg n51_l4 n51_len4 rfl (by decide +kernel)
def n51_d5_28 : List (List Nat) := [[w6,w112,w154,w197,w326,w357],[w9,w112,w154,w197,w326,w368],[w112,w154,w197,w326,w329,w368],[w112,w154,w197,w326,w356,w368],[w112,w154,w197,w268,w324,w326],[w112,w154,w197,w326,w330,w368],[w154,w197,w269,w326,w337,w368],[w112,w197,w269,w326,w341,w368],[w112,w154,w197,w326,w355,w368],[w114,w154,w197,w269,w326,w368],[w86,w122,w197,w269,w326,w368],[w52,w122,w197,w269,w326,w368]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_l5_28 : LevelN true n51_T 5 n51_d5_28 :=
  levelStep_fast (nl := 219) (nx := n51_x4) (hintWords 512 7 [0x4dc00229c8884422,0x8a7287]) n51_cfg n51_l4 n51_len4 rfl (by decide +kernel)
def n51_d5_29 : List (List Nat) := [[w120,w197,w269,w326,w342,w368],[w154,w197,w269,w304,w326,w368],[w154,w197,w269,w306,w326,w342],[w154,w197,w209,w269,w326,w368],[w154,w197,w206,w269,w326,w342],[w186,w197,w269,w326,w342,w368],[w154,w195,w197,w269,w326,w368],[w197,w269,w298,w326,w342,w368],[w50,w154,w197,w269,w342,w368],[w53,w154,w197,w269,w326,w368],[w177,w197,w269,w326,w342,w368],[w154,w197,w264,w269,w326,w368]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_l5_29 : LevelN true n51_T 5 n51_d5_29 :=
  levelStep_fast (nl := 219) (nx := n51_x4) (hintWords 256 8 [0x8789005b817b79]) n51_cfg n51_l4 n51_len4 rfl (by decide +kernel)
def n51_d5_30 : List (List Nat) := [[w122,w154,w197,w269,w282,w326],[w79,w154,w197,w284,w326,w368],[w154,w197,w269,w282,w326],[w122,w154,w231,w269,w326,w368],[w154,w231,w269,w326,w368],[w147,w154,w197,w308,w326,w368],[w149,w154,w197,w269,w326,w368],[w122,w154,w197,w269,w306,w326],[w140,w154,w197,w269,w326,w368],[w122,w181,w197,w269,w326,w368],[w142,w154,w197,w269,w326,w368],[w122,w154,w197,w269,w326,w354]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_l5_30 : LevelN true n51_T 5 n51_d5_30 :=
  levelStep_fast (nl := 219) (nx := n51_x4) (hintWords 512 7 [0x884422114ea58c7,0x9c4ec89d0804423,0x955827128645028,0x4b5a2ad]) n51_cfg n51_l4 n51_len4 rfl (by decide +kernel)
def n51_d5_31 : List (List Nat) := [[w122,w154,w202,w269,w326,w368],[w154,w197,w269,w283,w326,w368],[w122,w197,w269,w298,w326,w368],[w122,w154,w197,w269,w356,w368],[w136,w154,w197,w269,w326,w368],[w133,w154,w230,w269,w326,w368],[w154,w230,w269,w326,w368],[w150,w154,w197,w268,w269,w326],[w148,w154,w197,w269,w326,w368],[w133,w154,w197,w268,w308,w326],[w141,w154,w197,w269,w326,w368],[w79,w133,w154,w197,w268,w326]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_l5_31 : LevelN true n51_T 5 n51_d5_31 :=
  levelStep_fast (nl := 219) (nx := n51_x4) (hintWords 512 7 [0x3510622004b9a6c8,0x2305046230cdab2f,0x4ec733b47919188c]) n51_cfg n51_l4 n51_len4 rfl (by decide +kernel)
def n51_d5_32 : List (List Nat) := [[w152,w154,w197,w269,w326,w368],[w143,w154,w197,w269,w326,w368],[w154,w197,w269,w281,w326,w368],[w153,w154,w197,w269,w326,w368],[w135,w154,w197,w269,w326,w368],[w133,w161,w197,w269,w326,w368],[w133,w154,w202,w269,w326,w368],[w137,w154,w197,w269,w326,w368],[w133,w154,w197,w269,w326,w356],[w133,w154,w197,w259,w269,w326],[w79,w120,w154,w269,w326,w368],[w120,w154,w197,w269,w306,w326]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_l5_32 : LevelN true n51_T 5 n51_d5_32 :=
  levelStep_fast (nl := 219) (nx := n51_x4) (hintWords 512 7 [0x4f0001d00000de90,0x5038]) n51_cfg n51_l4 n51_len4 rfl (by decide +kernel)
def n51_d5_33 : List (List Nat) := [[w4,w120,w154,w197,w269,w326],[w60,w120,w154,w269,w326,w368],[w84,w120,w154,w269,w326,w368],[w88,w120,w154,w269,w326,w368],[w120,w154,w197,w326,w357,w368],[w22,w120,w154,w197,w326,w368],[w120,w154,w197,w268,w326,w368],[w57,w120,w154,w197,w326,w368],[w154,w181,w269,w308,w326,w368],[w154,w208,w269,w308,w326,w368],[w154,w214,w269,w308,w326,w368],[w154,w184,w269,w308,w326,w368]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_l5_33 : LevelN true n51_T 5 n51_d5_33 :=
  levelStep_fast (nl := 219) (nx := n51_x4) (hintWords 512 7 [0x4fa7a279e000508f,0x211601d57cfd5c46,0x9e7a1b0c80278b1]) n51_cfg n51_l4 n51_len4 rfl (by decide +kernel)
def n51_d5_34 : List (List Nat) := [[w154,w206,w269,w308,w326,w368],[w154,w206,w269,w308,w326],[w84,w154,w308,w326,w357,w368],[w22,w84,w154,w308,w326,w368],[w84,w154,w268,w308,w326,w368],[w57,w84,w154,w308,w326,w368],[w154,w186,w269,w308,w326,w368],[w154,w193,w269,w308,w326,w368],[w88,w154,w308,w326,w357,w368],[w22,w88,w154,w308,w326,w368],[w154,w197,w258,w269,w306,w326],[w154,w197,w308,w326,w354,w368]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_l5_34 : LevelN true n51_T 5 n51_d5_34 :=
  levelStep_fast (nl := 219) (nx := n51_x4) (hintWords 512 7 [0xa066339f0a06633,0x5004d41a01108828,0xa0674319d043f42,0x6624a20cc3646]) n51_cfg n51_l4 n51_len4 rfl (by decide +kernel)
def n51_d5_35 : List (List Nat) := [[w154,w197,w308,w326,w354],[w161,w197,w269,w308,w326,w368],[w22,w154,w197,w269,w306,w326],[w22,w161,w197,w308,w326,w368],[w22,w151,w197,w308,w326,w368],[w22,w154,w202,w308,w326,w368],[w22,w154,w197,w303,w326,w368],[w21,w154,w197,w308,w326,w368],[w154,w197,w308,w326,w329,w368],[w22,w154,w197,w306,w308,w326],[w4,w22,w154,w197,w308,w326],[w197,w269,w298,w308,w326,w368]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_l5_35 : LevelN true n51_T 5 n51_d5_35 :=
  levelStep_fast (nl := 219) (nx := n51_x4) (hintWords 512 7 [0x928d459f88048b4,0x24c7233125084820,0x9472281c51d0747,0x2483348a4d203258,0x5b3d24c7219]) n51_cfg n51_l4 n51_len4 rfl (by decide +kernel)
def n51_d5_36 : List (List Nat) := [[w197,w268,w298,w308,w326,w368],[w41,w197,w268,w308,w326,w368],[w154,w197,w308,w326,w356,w368],[w154,w197,w268,w308,w324,w326],[w154,w197,w308,w326,w330,w368],[w154,w197,w269,w301,w306,w326],[w4,w154,w197,w269,w301,w326],[w154,w197,w269,w314,w326,w368],[w132,w154,w197,w269,w326,w368],[w154,w197,w269,w326,w364],[w163,w197,w269,w308,w326,w368],[w27,w154,w197,w269,w306,w326]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_l5_36 : LevelN true n51_T 5 n51_d5_36 :=
  levelStep_fast (nl := 219) (nx := n51_x4) (hintWords 512 7 [0x912b433f170b67a,0x24c7219a5890734a,0x8c4828140006c20,0x5038a65369823]) n51_cfg n51_l4 n51_len4 rfl (by decide +kernel)
def n51_d5_37 : List (List Nat) := [[w4,w27,w154,w197,w269,w326],[w154,w163,w197,w269,w326,w368],[w163,w197,w269,w326,w368],[w154,w166,w197,w269,w326,w368],[w166,w197,w269,w326,w368],[w154,w197,w269,w309,w326],[w197,w269,w308,w320,w326,w368],[w197,w269,w306,w308,w320,w326],[w33,w197,w269,w306,w308,w326],[w154,w197,w269,w320,w326,w368],[w197,w269,w320,w326,w368],[w154,w197,w269,w306,w320,w326]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_l5_37 : LevelN true n51_T 5 n51_d5_37 :=
  levelStep_fast (nl := 219) (nx := n51_x4) (hintWords 512 7 [0x9c94255b0a51f4d,0xbc4a2f250969c4a,0x78407914000f228,0xdcf4373d1e92c28,0xe05e1e1c1e86e8f,0x2dc7023a853c6e7a,0xa9544707a]) n51_cfg n51_l4 n51_len4 rfl (by decide +kernel)
def n51_d5_38 : List (List Nat) := [[w197,w269,w306,w320,w326],[w33,w197,w269,w306,w326],[w154,w197,w269,w306,w326,w366],[w35,w154,w197,w269,w306,w326],[w154,w167,w197,w269,w326,w368],[w197,w269,w308,w326,w341,w368],[w23,w154,w197,w308,w326,w368],[w28,w154,w197,w269,w326,w368],[w154,w197,w269,w302,w326,w368],[w154,w181,w269,w323,w326,w368],[w154,w181,w197,w326,w357,w368],[w22,w154,w181,w197,w326,w368]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_l5_38 : LevelN true n51_T 5 n51_d5_38 :=
  levelStep_fast (nl := 219) (nx := n51_x4) (hintWords 512 7 [0xe2a9531c0e06e7a,0x507a1c0e07038,0x23c52230ca08474a,0x2e0013c47865314b,0x17355]) n51_cfg n51_l4 n51_len4 rfl (by decide +kernel)
def n51_d5_39 : List (List Nat) := [[w154,w181,w197,w268,w326,w368],[w57,w154,w181,w197,w326,w368],[w154,w179,w197,w269,w326,w368],[w154,w197,w216,w269,w326],[w125,w154,w197,w269,w326,w368],[w154,w156,w197,w269,w326,w368],[w156,w197,w269,w326,w368],[w154,w197,w253,w269,w326,w368],[w154,w180,w197,w269,w326,w368],[w180,w197,w269,w326,w368],[w154,w197,w256,w269,w326,w368],[w79,w154,w197,w269,w326,w354]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_l5_39 : LevelN true n51_T 5 n51_d5_39 :=
  levelStep_fast (nl := 219) (nx := n51_x4) (hintWords 256 8 [0x289a280028bb99ba,0x252800272528bc9a,0x7a287a28007a2879,0x203b]) n51_cfg n51_l4 n51_len4 rfl (by decide +kernel)
def n51_d5_40 : List (List Nat) := [[w154,w197,w210,w326,w357,w368],[w79,w154,w197,w326,w354,w357],[w79,w154,w197,w326,w354,w368],[w79,w154,w197,w326,w354],[w6,w79,w154,w197,w326,w357],[w9,w79,w154,w197,w326,w368],[w79,w154,w197,w326,w329,w368],[w79,w154,w197,w326,w356,w368],[w79,w154,w197,w268,w324,w326],[w79,w154,w197,w326,w330,w368],[w154,w197,w269,w326,w334,w368],[w79,w197,w269,w326,w341,w368]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_l5_40 : LevelN true n51_T 5 n51_d5_40 :=
  levelStep_fast (nl := 219) (nx := n51_x4) (hintWords 512 7 [0x55848bd120818955,0x564482412092b157,0x5644839]) n51_cfg n51_l4 n51_len4 rfl (by decide +kernel)
def n51_d5_41 : List (List Nat) := [[w79,w154,w197,w326,w355,w368],[w80,w154,w197,w269,w326,w368],[w84,w128,w154,w269,w326,w368],[w65,w128,w154,w269,w326,w368],[w154,w184,w269,w326,w346,w368],[w54,w84,w154,w269,w326,w368],[w154,w197,w269,w296,w326,w368],[w154,w175,w197,w269,w326,w368],[w197,w269,w298,w326,w346,w368],[w50,w154,w197,w269,w346,w368],[w55,w154,w197,w269,w326,w368],[w154,w197,w266,w269,w326,w368]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_l5_41 : LevelN true n51_T 5 n51_d5_41 :=
  levelStep_fast (nl := 219) (nx := n51_x4) (hintWords 512 7 [0x56ab400ad0003224,0xf200]) n51_cfg n51_l4 n51_len4 rfl (by decide +kernel)
def n51_d5_42 : List (List Nat) := [[w197,w269,w326,w341,w346,w368],[w197,w269,w326,w346,w350,w368],[w154,w197,w269,w326,w350,w368],[w197,w269,w326,w350,w368],[w154,w157,w197,w269,w326,w368],[w154,w184,w197,w269,w326,w369],[w154,w184,w197,w206,w269,w326],[w154,w184,w269,w326,w353,w368],[w154,w197,w269,w279,w326,w369],[w154,w197,w206,w269,w279,w326],[w115,w154,w197,w269,w326,w368],[w154,w189,w197,w269,w326,w369]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_l5_42 : LevelN true n51_T 5 n51_d5_42 :=
  levelStep_fast (nl := 219) (nx := n51_x4) (hintWords 512 7 [0x56c7e3f11854f63f,0x5688628480a00028,0x149105000]) n51_cfg n51_l4 n51_len4 rfl (by decide +kernel)
def n51_d5_43 : List (List Nat) := [[w154,w189,w197,w206,w269,w326],[w154,w197,w229,w269,w326,w368],[w154,w183,w197,w269,w326,w368],[w183,w197,w269,w326,w368],[w154,w197,w251,w269,w326,w368],[w154,w197,w206,w251,w269,w326],[w154,w197,w206,w269,w310,w326],[w77,w154,w197,w206,w269,w326],[w154,w197,w206,w269,w326,w357],[w22,w154,w197,w206,w269,w326],[w84,w154,w197,w269,w326,w354],[w84,w161,w197,w269,w326,w368]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_l5_43 : LevelN true n51_T 5 n51_d5_43 :=
  levelStep_fast (nl := 219) (nx := n51_x4) (hintWords 512 7 [0x1ec5027128a08828,0x60807b141ec5000,0x5008828509097e43,0x504882821d714492,0x15c41d092495]) n51_cfg n51_l4 n51_len4 rfl (by decide +kernel)
def n51_d5_44 : List (List Nat) := [[w154,w197,w269,w278,w326,w368],[w84,w197,w269,w298,w326,w368],[w84,w154,w197,w269,w356,w368],[w90,w154,w197,w269,w326,w368],[w116,w154,w197,w269,w326,w368],[w154,w197,w228,w269,w326,w368],[w126,w154,w197,w269,w326,w368],[w154,w197,w239,w269,w326,w368],[w154,w197,w269,w277,w326,w368],[w154,w196,w197,w269,w326,w368],[w89,w154,w197,w269,w326,w368],[w88,w161,w197,w269,w326,w368]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_l5_44 : LevelN true n51_T 5 n51_d5_44 :=
  levelStep_fast (nl := 219) (nx := n51_x4) (hintWords 512 7 [0x1bd84464850c4690,0x28859]) n51_cfg n51_l4 n51_len4 rfl (by decide +kernel)
def n51_d5_45 : List (List Nat) := [[w91,w154,w197,w269,w326,w368],[w22,w154,w197,w292,w326,w368],[w154,w197,w292,w326,w357,w368],[w22,w154,w197,w305,w326,w368],[w117,w154,w197,w269,w326,w368],[w154,w197,w305,w326,w357,w368],[w154,w197,w269,w291,w326,w368],[w197,w269,w291,w326,w368],[w154,w178,w197,w269,w326,w368],[w58,w154,w197,w269,w326,w368],[w154,w197,w258,w269,w326,w354],[w58,w154,w197,w269,w368]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_l5_45 : LevelN true n51_T 5 n51_d5_45 :=
  levelStep_fast (nl := 219) (nx := n51_x4) (hintWords 512 7 [0x40431008cbfc5000,0x11a]) n51_cfg n51_l4 n51_len4 rfl (by decide +kernel)
def n51_d5_46 : List (List Nat) := [[w58,w154,w197,w326,w368],[w131,w154,w197,w269,w326,w354],[w6,w131,w154,w197,w269,w326],[w87,w154,w197,w269,w326,w354],[w6,w87,w154,w197,w269,w326],[w154,w185,w197,w269,w326,w368],[w154,w173,w197,w326,w357,w368],[w154,w197,w212,w326,w357,w368],[w197,w269,w298,w326,w357,w368],[w197,w269,w326,w341,w357,w368],[w197,w269,w326,w357,w360,w368],[w197,w269,w326,w354,w357,w360]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_l5_46 : LevelN true n51_T 5 n51_d5_46 :=
  levelStep_fast (nl := 219) (nx := n51_x4) (hintWords 512 7 [0x9208208188a3702,0x8cb6238e8005020,0x3f9fc4682]) n51_cfg n51_l4 n51_len4 rfl (by decide +kernel)
def n51_d5_47 : List (List Nat) := [[w7,w197,w269,w326,w354,w357],[w154,w197,w269,w326,w360,w368],[w197,w269,w326,w360,w368],[w154,w197,w269,w326,w354,w360],[w197,w269,w326,w354,w360],[w7,w197,w269,w326,w354],[w154,w197,w269,w326,w354,w365],[w154,w155,w197,w269,w326,w368],[w154,w161,w202,w269,w326,w368],[w154,w161,w194,w269,w326,w368],[w161,w197,w202,w269,w326,w368],[w161,w202,w269,w326,w368]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_l5_47 : LevelN true n51_T 5 n51_d5_47 :=
  levelStep_fast (nl := 219) (nx := n51_x4) (hintWords 512 7 [0x8c44151147a0a6f,0x47e0c2211d74fe7f,0x8ead45178844538,0x8844221157ebc7f,0x562af46118884422,0x96c25913d815707,0x58c4aab41d88b227,0x164]) n51_cfg n51_l4 n51_len4 rfl (by decide +kernel)
def n51_d5_48 : List (List Nat) := [[w161,w194,w269,w326,w368],[w161,w197,w269,w326,w329,w368],[w22,w161,w249,w269,w326,w368],[w22,w93,w161,w269,w326,w368],[w154,w161,w249,w269,w326,w368],[w93,w154,w161,w269,w326,w368],[w161,w197,w249,w269,w326,w368],[w161,w249,w269,w326,w368],[w75,w161,w197,w269,w326,w368],[w93,w161,w269,w326,w368],[w159,w161,w197,w269,w326,w368],[w123,w161,w197,w269,w326,w368]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_l5_48 : LevelN true n51_T 5 n51_d5_48 :=
  levelStep_fast (nl := 219) (nx := n51_x4) (hintWords 512 7 [0x4821027128944aab,0x3144a27b0966c059,0x3204e2512a0eca2f,0x2aed76ab4da2cf66,0x4b6c128955625]) n51_cfg n51_l4 n51_len4 rfl (by decide +kernel)
def n51_d5_49 : List (List Nat) := [[w49,w161,w197,w269,w326,w368],[w57,w161,w197,w269,w326,w368],[w161,w197,w269,w324,w326,w368],[w151,w197,w202,w269,w326,w368],[w151,w202,w269,w326,w368],[w151,w194,w269,w326,w368],[w151,w197,w269,w326,w329,w368],[w22,w154,w197,w200,w269,w326],[w154,w202,w269,w326,w329,w368],[w22,w97,w154,w269,w326,w368],[w22,w154,w200,w202,w269,w326],[w2,w22,w154,w202,w269,w326]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_l5_49 : LevelN true n51_T 5 n51_d5_49 :=
  levelStep_fast (nl := 219) (nx := n51_x4) (hintWords 512 7 [0x9c4e2753db41e7f,0x6c376fb709c4e27,0x160b2592c964b259,0x9e9292145b6c458,0x525256eb189ec059,0x2a2df64]) n51_cfg n51_l4 n51_len4 rfl (by decide +kernel)
def n51_d5_50 : List (List Nat) := [[w97,w154,w197,w269,w326,w368],[w154,w197,w200,w269,w326],[w97,w154,w202,w269,w326,w368],[w97,w154,w269,w326,w368],[w154,w200,w202,w269,w326,w368],[w154,w200,w202,w269,w326],[w2,w154,w202,w269,w326],[w49,w154,w202,w269,w326,w368],[w57,w154,w202,w269,w326,w368],[w154,w202,w269,w324,w326,w368],[w154,w194,w269,w326,w329,w368],[w22,w154,w240,w269,w326,w368]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_l5_50 : LevelN true n51_T 5 n51_d5_50 :=
  levelStep_fast (nl := 219) (nx := n51_x4) (hintWords 512 7 [0x8c4692140a04e00,0x5c6e028490a12428,0x5d2e62913dc84e28,0xa52428148a6e028,0x9eeb71140a45228,0x2c89cb361]) n51_cfg n51_l4 n51_len4 rfl (by decide +kernel)
def n51_d5_51 : List (List Nat) := [[w154,w160,w197,w269,w326,w368],[w160,w197,w269,w326,w368],[w154,w201,w269,w326,w368],[w154,w197,w269,w326,w343,w368],[w22,w154,w173,w197,w326,w368],[w22,w154,w197,w212,w326,w368],[w22,w197,w269,w326,w341,w368],[w105,w154,w197,w269,w326,w368],[w154,w172,w197,w269,w326,w368],[w172,w197,w269,w326,w368],[w154,w211,w269,w326,w368],[w154,w197,w269,w300,w326,w368]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_l5_51 : LevelN true n51_T 5 n51_d5_51 :=
  levelStep_fast (nl := 219) (nx := n51_x4) (hintWords 512 7 [0xa2ef760c8a24d0b,0x5d64e1586a485178,0x4a61c2800054fe7b,0xa10e20bd5e43228,0x62217b]) n51_cfg n51_l4 n51_len4 rfl (by decide +kernel)
def n51_d5_52 : List (List Nat) := [[w49,w197,w269,w298,w326,w368],[w197,w269,w298,w307,w326,w368],[w197,w269,w298,w326,w356,w368],[w50,w197,w269,w298,w326,w368],[w197,w269,w298,w321,w326,w368],[w81,w197,w269,w298,w326,w368],[w197,w269,w287,w298,w326,w368],[w197,w269,w298,w326,w362,w368],[w24,w197,w269,w298,w326,w368],[w38,w197,w269,w298,w326,w368],[w41,w197,w269,w307,w326,w368],[w41,w197,w269,w326,w356,w368]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_l5_52 : LevelN true n51_T 5 n51_d5_52 :=
  levelStep_fast (nl := 219) (nx := n51_x4) (hintWords 512 7 [0x16c477dbe08c467a,0x44383d5f8b623]) n51_cfg n51_l4 n51_len4 rfl (by decide +kernel)
def n51_d5_53 : List (List Nat) := [[w41,w50,w197,w269,w326,w368],[w119,w154,w197,w269,w326,w368],[w130,w154,w197,w269,w326,w368],[w154,w174,w197,w269,w326,w368],[w154,w177,w197,w268,w269,w326],[w154,w197,w260,w268,w269,w326],[w154,w197,w268,w269,w326,w341],[w197,w268,w269,w326,w341],[w106,w154,w197,w269,w326,w368],[w124,w154,w197,w269,w326,w368],[w154,w197,w269,w294,w326,w368],[w32,w154,w197,w269,w326,w341]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_l5_53 : LevelN true n51_T 5 n51_d5_53 :=
  levelStep_fast (nl := 219) (nx := n51_x4) (hintWords 512 7 [0x4aa2620894445000,0x20ab34a3a1d27332,0x1d10580bf88c4682,0x768ac505000]) n51_cfg n51_l4 n51_len4 rfl (by decide +kernel)
def n51_d5_54 : List (List Nat) := [[w197,w269,w326,w341,w345,w368],[w197,w269,w326,w341,w355,w368],[w23,w197,w269,w326,w341,w368],[w197,w269,w326,w341,w351,w368],[w85,w197,w269,w326,w341,w368],[w197,w262,w269,w326,w341,w368],[w197,w269,w326,w341,w361,w368],[w13,w197,w269,w326,w341,w368],[w51,w197,w269,w326,w341,w368],[w15,w197,w269,w326,w345,w368],[w15,w197,w269,w326,w355,w368],[w15,w23,w197,w269,w326,w368]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_l5_54 : LevelN true n51_T 5 n51_d5_54 :=
  levelStep_fast (nl := 219) (nx := n51_x4) (hintWords 512 7 [0x8d047bc0a084623,0x208ff7f44319043f,0x20a6e7bc12084734,0x8912230a9ef0780,0xbf84]) n51_cfg n51_l4 n51_len4 rfl (by decide +kernel)
def n51_d5_55 : List (List Nat) := [[w127,w154,w197,w269,w326,w368],[w129,w154,w197,w269,w326,w368],[w154,w203,w269,w324,w326,w368],[w154,w162,w197,w269,w326,w368],[w154,w203,w269,w326,w368],[w154,w197,w259,w269,w324,w326],[w99,w154,w197,w269,w326,w368],[w113,w154,w197,w269,w326,w368],[w154,w197,w269,w293,w326,w368]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_l5_55 : LevelN true n51_T 5 n51_d5_55 :=
  levelStep_fast (nl := 219) (nx := n51_x4) (hintWords 512 7 [0x645033c26045000,0x5229148a30a28,40]) n51_cfg n51_l4 n51_len4 rfl (by decide +kernel)
def n51_d5 : List (List Nat) := (((((n51_d5_0 ++ (n51_d5_1 ++ n51_d5_2)) ++ ((n51_d5_3 ++ n51_d5_4) ++ (n51_d5_5 ++ n51_d5_6))) ++ ((n51_d5_7 ++ (n51_d5_8 ++ n51_d5_9)) ++ ((n51_d5_10 ++ n51_d5_11) ++ (n51_d5_12 ++ n51_d5_13)))) ++ (((n51_d5_14 ++ (n51_d5_15 ++ n51_d5_16)) ++ ((n51_d5_17 ++ n51_d5_18) ++ (n51_d5_19 ++ n51_d5_20))) ++ ((n51_d5_21 ++ (n51_d5_22 ++ n51_d5_23)) ++ ((n51_d5_24 ++ n51_d5_25) ++ (n51_d5_26 ++ n51_d5_27))))) ++ ((((n51_d5_28 ++ (n51_d5_29 ++ n51_d5_30)) ++ ((n51_d5_31 ++ n51_d5_32) ++ (n51_d5_33 ++ n51_d5_34))) ++ ((n51_d5_35 ++ (n51_d5_36 ++ n51_d5_37)) ++ ((n51_d5_38 ++ n51_d5_39) ++ (n51_d5_40 ++ n51_d5_41)))) ++ (((n51_d5_42 ++ (n51_d5_43 ++ n51_d5_44)) ++ ((n51_d5_45 ++ n51_d5_46) ++ (n51_d5_47 ++ n51_d5_48))) ++ ((n51_d5_49 ++ (n51_d5_50 ++ n51_d5_51)) ++ ((n51_d5_52 ++ n51_d5_53) ++ (n51_d5_54 ++ n51_d5_55))))))
theorem n51_l5 : LevelN true n51_T 5 n51_d5 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append n51_l5_0 (LevelN_append n51_l5_1 n51_l5_2)) (LevelN_append (LevelN_append n51_l5_3 n51_l5_4) (LevelN_append n51_l5_5 n51_l5_6))) (LevelN_append (LevelN_append n51_l5_7 (LevelN_append n51_l5_8 n51_l5_9)) (LevelN_append (LevelN_append n51_l5_10 n51_l5_11) (LevelN_append n51_l5_12 n51_l5_13)))) (LevelN_append (LevelN_append (LevelN_append n51_l5_14 (LevelN_append n51_l5_15 n51_l5_16)) (LevelN_append (LevelN_append n51_l5_17 n51_l5_18) (LevelN_append n51_l5_19 n51_l5_20))) (LevelN_append (LevelN_append n51_l5_21 (LevelN_append n51_l5_22 n51_l5_23)) (LevelN_append (LevelN_append n51_l5_24 n51_l5_25) (LevelN_append n51_l5_26 n51_l5_27))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append n51_l5_28 (LevelN_append n51_l5_29 n51_l5_30)) (LevelN_append (LevelN_append n51_l5_31 n51_l5_32) (LevelN_append n51_l5_33 n51_l5_34))) (LevelN_append (LevelN_append n51_l5_35 (LevelN_append n51_l5_36 n51_l5_37)) (LevelN_append (LevelN_append n51_l5_38 n51_l5_39) (LevelN_append n51_l5_40 n51_l5_41)))) (LevelN_append (LevelN_append (LevelN_append n51_l5_42 (LevelN_append n51_l5_43 n51_l5_44)) (LevelN_append (LevelN_append n51_l5_45 n51_l5_46) (LevelN_append n51_l5_47 n51_l5_48))) (LevelN_append (LevelN_append n51_l5_49 (LevelN_append n51_l5_50 n51_l5_51)) (LevelN_append (LevelN_append n51_l5_52 n51_l5_53) (LevelN_append n51_l5_54 n51_l5_55))))))
def n51_x5 := toC16 n51_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_len5 : 669 = n51_d5.length := by decide +kernel
def n51_d6_0 : List (List Nat) := [[w154,w197,w258,w269,w326,w368],[w154,w197,w269,w326,w357,w368],[w22,w154,w197,w269,w326,w368],[w49,w154,w197,w269,w326,w368],[w122,w197,w243,w269,w326,w368],[w154,w243,w269,w308,w326,w368],[w79,w154,w243,w269,w326,w368],[w154,w243,w269,w326,w346,w368],[w84,w154,w243,w269,w326,w368],[w88,w154,w243,w269,w326,w368],[w154,w197,w222,w243,w269,w326,w368],[w154,w197,w222,w269,w326,w368]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_l6_0 : LevelN true n51_T 6 n51_d6_0 :=
  levelStep_fast (nl := 669) (nx := n51_x5) (hintWords 256 8 [0x1a190d000d000d0d,0x1d1c101b0f1b1a19,0xe0e1b1b1e1b1c1d,0x1f1f0e000e000e0e,0x201b1e1b1f191f19,0x1dab21201b0f2010,0xac0f1b00211d1d21,0xad261b1900000f0f,0xe1b0d1b19192626,0xf0f0f0f2a1d1d2a,0x10001e1b1b1b2626,0xe20192b2b190010,0x10102c1d1d2c0d1b,0xae19192d1e1b201b,0x19192d2f19192d2e,0xaf2d000030300000,0x312d2e2db12db02d,0x2fb62fb5b4b3b22d,0x2802000202001902,0x281b280232af02b7,0x2804000200020028,0xbbba190328b928b8,0xc02828bf28bebdbc,0x28002830302830c1,0x22800000404c204,0xc328011900000404,0x1904c5303028c428,0x20282828043cb004,0xb1061906c9c8c7c6,0xca28060006000600,0x60028281e28063e,0x2828cb2808000600,0x283030cd1907cc,0x2800000808ce0828,0x28cf280000080806,0x30303028280519d0,0x412e081908d2d128,0x2f282828d32808,0xc0cd40c28,0xd52800000c0c0a1d,0x919d828d728d628,0xd9280c30b20c190c,0x30001471d301d28,0x101282803282800,0x1010101000100,0x471b470047030001,0x1b1e1b2f1b042847,0x231d1d]) n51_cfg n51_l5 n51_len5 rfl (by decide +kernel)
def n51_d6_1 : List (List Nat) := [[w154,w197,w269,w323,w326,w368],[w45,w154,w197,w243,w269,w326,w368],[w45,w154,w197,w269,w326,w368],[w60,w154,w197,w269,w326,w368],[w154,w197,w233,w243,w269,w326,w368],[w154,w197,w233,w269,w326,w368],[w154,w197,w269,w326,w353,w368],[w19,w154,w197,w243,w269,w326,w368],[w19,w154,w197,w269,w326,w368],[w65,w154,w197,w269,w326,w368],[w154,w197,w242,w243,w269,w326,w368],[w154,w197,w242,w269,w326,w368]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_l6_1 : LevelN true n51_T 6 n51_d6_1 :=
  levelStep_fast (nl := 669) (nx := n51_x5) (hintWords 256 8 [0x237b30228020202,0x2848284828042848,0x1e2820dbda202803,0x232828dd2f2828dc,0x3281d1d281dde,0x282828284c010100,0x30300030300,0x202f200228014c00,0x30303231d1d201e,0x4c4c4c034db40303,0x280428d94cd34c20,0x281e282f28012802,0xdf4e280404231d1d,0x5b519004fe01b1b,0xe2e1072828000700,0x500050005052828,0x4f07000500050505,0x1b4f4f1e4f4fb800,0x28e41b1e20e3201e,0x1ee51e231d1d1e08,0x3f28062f060606e6,0x28281b2808285206,0x19281d1d23280720,0xb653050500000700,0x1907530028282828,0x707000707,0x6281b20201b0553,0x7070707231d1d2f,0x2f53535307542f07,0x62808282fe82fe7,0x282805281b282028,0x808e923281d1d1d,0x300019562d282d28,0x300b2830000b0009,0x19560900090928,0x9090930090909,0x5656b900560b0009,0x1e1b20201b565630,0x3030230c281e2f2f,35]) n51_cfg n51_l5 n51_len5 rfl (by decide +kernel)
def n51_d6_2 : List (List Nat) := [[w67,w154,w197,w269,w326,w368],[w154,w197,w243,w258,w269,w326,w368],[w154,w197,w243,w269,w326,w357,w368],[w22,w154,w197,w243,w269,w326,w368],[w49,w154,w197,w243,w269,w326,w368],[w154,w197,w243,w268,w269,w326,w368],[w57,w154,w197,w243,w269,w326,w368],[w154,w197,w243,w269,w324,w326,w368],[w32,w154,w197,w243,w269,w326,w368],[w122,w243,w269,w326,w368],[w154,w222,w243,w269,w326,w368],[w154,w243,w269,w323,w326,w368]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_l6_2 : LevelN true n51_T 6 n51_d6_2 :=
  levelStep_fast (nl := 669) (nx := n51_x5) (hintWords 512 7 [0xa04028050a01828,0x24501e140bc501b,0xc0ae28060c0180c,0x6c5019140643457,0x3ee70f0a1d428,0xa032280cb1974eb,0x3b45020143b1be20,0x6450280c801dc30,0x31d7626778a0501b,0xa0501917b9436da,0xe456f0140a04019,0xa032280c8c000f1,0x3c8501b1c8e590bc,0x1e61d1186db628,0xa050200c8a05019,0x179c02064af4baf4,0xa032280c85400f5,0x3ddd01e143d8501e,0xa05e19140a03200,0x11088300c111f028,0x3e4322d0e88c5ee6,0x3f05cfb17065f42e,0x1806060170000000,0xba03007fbf9fa30,0xc60a2e8240df302,0x4245d08838ba0c31,0x42c6231174286231,0x48e01008000200,0xe180130bf80201,0x446210f874340828,0xa21913144486030,0x3fc04b7140089002,0x105028898a00437,0xa006288a8a22828,0x46e34288cc622f16,0x47850288ec705028,0x5030180a0611f]) n51_cfg n51_l5 n51_len5 rfl (by decide +kernel)
def n51_d6_3 : List (List Nat) := [[w45,w154,w243,w269,w326,w368],[w60,w154,w243,w269,w326,w368],[w154,w233,w243,w269,w326,w368],[w154,w243,w269,w326,w353,w368],[w19,w154,w243,w269,w326,w368],[w65,w154,w243,w269,w326,w368],[w154,w242,w243,w269,w326,w368],[w67,w154,w243,w269,w326,w368],[w154,w243,w258,w269,w326,w368],[w154,w243,w269,w326,w357,w368],[w22,w154,w243,w269,w326,w368],[w49,w154,w243,w269,w326,w368]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_l6_3 : LevelN true n51_T 6 n51_d6_3 :=
  levelStep_fast (nl := 669) (nx := n51_x5) (hintWords 512 7 [0xa0030c0000c0600,0xc24923914864002,0xc06032600e4a30,0x49850288600c9b00,0x3080828954a65127,0xa25628008a00428,0x138092d180c0512c,0xa05028020ee0204,0x140131984be5d26,0x14324f028000a00,0x1a2042e028140a4f,0x4d669338681e6405,0x4e410289c4de6d20,0x4ec51278a4e86030,0x1a7f3e9ecf05132,0xfd9428033e40c52,0xa01028144ec5006,0x5085007a08a05140,0x640f43000a06030,0x43c0b32000000e07,0xc28c06145164544,0x1c0e072981e8e30,0xa05132039520903,0x20514ca5d2a9348,0x538514d1401850ce,0xc06030140a00a28,0xb8102d045429e28,0xa05028940a01040,0x240019180240148,0x260a092b0241200,0x4441630048246030,0x5528d539cd4a4951,0xc0603094c541828,0x305156180c2aa28,0x56051571402860d4,0x301228ad0a2b228,0x4a8500c184181857,0x340d180c06028,0x34d82e06834000d,0x572933c1456c510d,0x57c6030af042ba0f,0x383e0eaed72c360,0x38000e0041c1c0e,0x4581c6eb1d881c00,0x586c028910a2c92e,0x59eca0fb3042cd65,0x5ac6030b50c2d368,0x1e0fb683ed800,0x5c0516f145ba1e00,0x5cc1d6506d72e571,0x3c1e2607dd06030,0x4f65f17079c2100f,0x400176bad96b94a,0x59aee28144800010,0x5e46030bc036ba0e,0x5742072170405610,0x5daeb66]) n51_cfg n51_l5 n51_len5 rfl (by decide +kernel)
def n51_d6_4 : List (List Nat) := [[w154,w243,w268,w269,w326,w368],[w57,w154,w243,w269,w326,w368],[w154,w243,w269,w324,w326,w368],[w32,w154,w243,w269,w326,w368],[w95,w154,w258,w269,w326,w368],[w95,w154,w269,w326,w357,w368],[w22,w95,w154,w269,w326,w368],[w49,w95,w154,w269,w326,w368],[w95,w154,w268,w269,w326,w368],[w57,w95,w154,w269,w326,w368],[w95,w154,w269,w324,w326,w368],[w32,w95,w154,w269,w326,w368]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_l6_4 : LevelN true n51_T 6 n51_d6_4 :=
  levelStep_fast (nl := 669) (nx := n51_x5) (hintWords 512 7 [0x2f77a088007211,0x4242211088440011,0xa22211088c06011,0xc0615598460517c,0x52ff7eb9df6bc13,0x6180bf8c06030,0x140a6082981,0x5e02430c18a05124,0x1742811bfe16d784,0x4642830850502814,0x1782a30180c2ff31,0x2a00c3e182a00,0xc05c150a8542a15,0x52e7c28c40a27215,0xc06180bc62b135e,0x62c6030180631617,0x3018c68631800,0x63ee78e140a28c00,0x602b8b0b0c3216b,0x6216180c0603044,0x55a993f0c0606030,0x343430180c31630,0x1a000d0643419,0x1e32610c903f220d,0x7f2591cb6572878,0x7c321f0f87c3e0e,0x1c00070383e19,0x6602198cbe5b2a0e,0x670f19bcd6672e0f,0x67c4d9e0ce74f078,0x3f40000c8644c26,0x3722000003c1fa1,0x9b46783c6881d97,0x65f220f078984c0f,0x322b158674ba4,0x100869c21a6,0x1e0f1a806e481d98,0x663242b1584057a9,0x647219088e74ba4,0x4400391c8e47239,0x4422000880357aa,0x6b326133c0442211,0x1e0f0780a6bb5ba2,0x64ba5d0c9e35fae,0x6a02478000502800,0x50ba11d76c73bb0,0x1e0f1ae0a050ba5d,0x178325e0c854bc78,0x367b20a800bc5e,0x6d326150a8540015,0x6d82e783c6bf51b5,0x11033b63c1e0f018,0x68800180c0003244,0x576c163c6e33bb7,0x608844221103044,0x1e0f078db0603018]) n51_cfg n51_l5 n51_len5 rfl (by decide +kernel)
def n51_d6_5 : List (List Nat) := [[w112,w197,w269,w299,w326,w368],[w122,w197,w269,w299,w326,w368],[w79,w154,w197,w269,w299,w326,w368],[w82,w154,w197,w269,w299,w326,w368],[w82,w154,w197,w269,w326,w368],[w154,w197,w269,w299,w326,w346,w368],[w84,w154,w197,w269,w299,w326,w368],[w88,w154,w197,w269,w299,w326,w368],[w154,w197,w258,w269,w299,w326,w368],[w154,w197,w299,w326,w357,w368],[w22,w154,w197,w269,w299,w326,w368],[w22,w154,w197,w299,w326,w368]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_l6_5 : LevelN true n51_T 6 n51_d6_5 :=
  levelStep_fast (nl := 669) (nx := n51_x5) (hintWords 512 7 [0x6e43600000000000,0x6c362000000b65b,0xbc361bddee83620,0x16cb600002b37bbc,0x70781bf000037cb3,0xa0022fe20bf87c2,0x100800240a00219,0x40000020085000,0x743a280f0a05e28,0x10fbbe020100823,0x391c7e37149028,0x72c4020140a395c9,0xa39a5be60a04028,0x73c5020140039c19,0x381e0f0d8003228,0x3801bf070801c0e,0x803c20e28804000,0x3c4000000380020,0x6f44020e8f404020,0x401b06923a400,0x75babd4000001fd3,0x3c1fd8eb838400d,0x7b8cdae003c360f,30]) n51_cfg n51_l5 n51_len5 rfl (by decide +kernel)
def n51_d6_6 : List (List Nat) := [[w154,w197,w268,w269,w299,w326,w368],[w154,w197,w268,w299,w326,w368],[w57,w154,w197,w299,w326,w368],[w154,w197,w269,w288,w299,w326,w368],[w154,w197,w269,w288,w326,w368],[w154,w197,w269,w326,w363,w368],[w25,w154,w197,w269,w299,w326,w368],[w25,w154,w197,w269,w326,w368],[w37,w154,w197,w269,w326,w368],[w154,w197,w269,w297,w299,w326,w368],[w154,w197,w269,w297,w326,w368],[w39,w154,w197,w269,w326,w368]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_l6_6 : LevelN true n51_T 6 n51_d6_6 :=
  levelStep_fast (nl := 669) (nx := n51_x5) (hintWords 512 7 [0x80b6132d86c005b,0xb60008844401d,0x4782110d8440011,0x1278edb08844b65b,0x5041d7ec84cfc49,0xb7da100743a5b,0x281d000002820,0x50281110083b600,0x80285be10504014,0x6c001d2d87441c8,0x80400f1003c01c3,0x341a00068001a0d,0x194ca280c8a0320d,0x3c0f00034000d,0x782020100783c20,0x381ddc0f08c3a1d,0x641c7f100385e0e,0x801e20080a03228,0x743a200ef744620,0x1e48ef0037a20,0xbc002010083880d,0xbc32000783d580f,0x3c3219178a3be28,0x745e0e100340000,0x3c1e0f0783c461d,0x80404b2583d002f,0xa05019080805fe0,0x74400d100384019,0x16c3c2008040461d,0x16c262000044b600,0x16cb611000442220,0x44225b088442200,0x44cc66140645019,0xbc3c202d8002600,0x80b6230a0803c2f,0x484019140a03214,0x5022200f0805e20,0x5b10050b614]) n51_cfg n51_l5 n51_len5 rfl (by decide +kernel)
def n51_d6_7 : List (List Nat) := [[w154,w197,w269,w299,w324,w326,w368],[w32,w154,w197,w269,w299,w326,w368],[w112,w154,w197,w217,w269,w326,w368],[w154,w197,w217,w269,w326,w368],[w110,w154,w197,w269,w326,w368],[w112,w154,w197,w269,w326,w338,w368],[w154,w197,w269,w326,w338,w368],[w12,w154,w197,w269,w326,w368],[w112,w154,w169,w197,w269,w326,w368],[w154,w169,w197,w269,w326,w368],[w111,w154,w197,w269,w326,w368],[w112,w154,w176,w197,w269,w326,w368]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_l6_7 : LevelN true n51_T 6 n51_d6_7 :=
  levelStep_fast (nl := 669) (nx := n51_x5) (hintWords 512 7 [0x7bb5e21005401e1,0x7447e00f083c620,0x80402f1075c01e4,0xc504e17f7031e5,0x100400010000402,0xa09c28270a09c28,0xbc501e0000c0400,0x79fcc280e8744628,0xa050190686fd3e8,0x7436100d83c3619,0x781a1b06834461d,0x1c1b0806c361b,0x1c00070381c0e,0xa032280cfa85e0e,0x3c200007000361b,0xbc3a1d118bfd61b,0x7b0501b0cab01e1b,0x6c1a1b0c8643628,0x3c1e230e874360e,0x6c000e0d86c1db9,0x6e42010080002000,0x6450280c8402010,0x10080383c00,0x7b4461d0e8781a1b,0x7b83c1e0d878361e,0x6450280c96c221b,0x6c3c1b1786c261b,0x10a1b090442214,0x3614]) n51_cfg n51_l5 n51_len5 rfl (by decide +kernel)
def n51_d6_8 : List (List Nat) := [[w154,w176,w197,w269,w326,w368],[w112,w154,w197,w269,w308,w326,w368],[w112,w154,w197,w269,w326,w346,w368],[w84,w112,w154,w197,w269,w326,w368],[w88,w112,w154,w197,w269,w326,w368],[w112,w154,w197,w269,w326,w357,w368],[w112,w154,w197,w326,w357,w368],[w22,w112,w154,w197,w326,w368],[w49,w112,w154,w197,w269,w326,w368],[w112,w154,w197,w268,w326,w368],[w57,w112,w154,w197,w269,w326,w368],[w57,w112,w154,w197,w326,w368]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_l6_8 : LevelN true n51_T 6 n51_d6_8 :=
  levelStep_fast (nl := 669) (nx := n51_x5) (hintWords 1024 6 [0x50140500005000,0x64280a01905014,0xbc1e0001404800,0x2141b0441b0782f,0xbc857bc030a019,0xa1f00a02806ded,0x7cc007c81b0a1f1,0x7a8190a1f42141b,0xa01b0a1f50a01e,0x215f606c2004019,0x781e37de603820,0x380e7dc10,0x7edfa7e5f806c0f,0x6c000000003dfc,0x6c1b0000f06c00,0x3c1b7f41b0381b,0x781b06c1b06de7,0x441b0380e03c0f,0x74000440006de8,0x441b0741d21400,0x44110001b00011,0x6c1b7f88421011,0x6c20048857fc14,0x7f2000000004886,0x381e9050200441b,0x50140741d]) n51_cfg n51_l5 n51_len5 rfl (by decide +kernel)
def n51_d6_9 : List (List Nat) := [[w112,w154,w197,w269,w324,w326,w368],[w32,w112,w154,w197,w269,w326,w368],[w122,w197,w269,w326,w342,w368],[w154,w197,w269,w308,w326,w342,w368],[w79,w154,w197,w269,w326,w342,w368],[w84,w154,w197,w269,w326,w342,w368],[w86,w154,w197,w269,w326,w342,w368],[w86,w154,w197,w269,w326,w368],[w88,w154,w197,w269,w326,w342,w368],[w154,w197,w258,w269,w326,w342,w368],[w49,w154,w197,w269,w326,w342,w368],[w154,w197,w263,w269,w326,w342,w368]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_l6_9 : LevelN true n51_T 6 n51_d6_9 :=
  levelStep_fast (nl := 669) (nx := n51_x5) (hintWords 1024 6 [0x79eb0781b8041b,0x6dff06e0300202,0xbdfc06c1b0be04,0x1ee,0x8182f8142f20882,0xa01981c0000000,0x20a090a02f0a208,0x20805828280bc28,0xa205014190a20b,0xa0000200800052,0x201b0a0200a006,0x741d0a00500000,0x222050200802023,0x830520a0520a008,0x420d0a02f0a000,0x6c2f0400d]) n51_cfg n51_l5 n51_len5 rfl (by decide +kernel)
def n51_d6_10 : List (List Nat) := [[w154,w197,w263,w269,w326,w368],[w52,w154,w197,w269,w326,w342,w368],[w52,w154,w197,w269,w326,w368],[w154,w197,w268,w269,w326,w342,w368],[w57,w154,w197,w269,w326,w342,w368],[w154,w197,w269,w324,w326,w342,w368],[w154,w197,w269,w326,w340,w342,w368],[w154,w197,w269,w326,w340,w368],[w14,w154,w197,w269,w326,w368],[w122,w154,w197,w218,w269,w326,w368],[w154,w197,w218,w269,w326,w368],[w122,w154,w197,w269,w284,w326,w368]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_l6_10 : LevelN true n51_T 6 n51_d6_10 :=
  levelStep_fast (nl := 669) (nx := n51_x5) (hintWords 1024 6 [0x3400034000340d,0xa0190a0190340d,0x40000000d03c1b,0x6c2f08c1d0741b,0x40000bc208180d,0x64280a01900010,0x34000001003820,0x401008c1d07420,0x40898181004010,0xbc820020e0bc20,0x8e1006c2f06e0f,0x802f080008441d,0x2081505c0020a12,0xbc8205c1520800,0x54000541505415,0x54150540020882,0x64280641505482,0x8c2006c2006c28,0x2080005c0005482,0x64180bc180bc2f,0x802006c190a028,0x60150bc160bc1b,0xb4182081806018,0x18000bcae01c28,0x20060000600006,0x802806c280b428,0x8c0001c0600028,0x3c20078280741d,0x22a130002f6e8fb]) n51_cfg n51_l5 n51_len5 rfl (by decide +kernel)
def n51_d6_11 : List (List Nat) := [[w154,w197,w269,w284,w326,w368],[w122,w147,w154,w197,w269,w326,w368],[w147,w154,w197,w269,w326,w368],[w121,w154,w197,w269,w326,w368],[w122,w154,w164,w197,w269,w326,w368],[w154,w164,w197,w269,w326,w368],[w122,w154,w197,w269,w308,w326,w368],[w79,w122,w154,w197,w269,w326,w368],[w122,w154,w197,w269,w326,w346,w368],[w88,w122,w154,w197,w269,w326,w368],[w122,w154,w197,w269,w326,w357,w368],[w22,w122,w154,w197,w269,w326,w368]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_l6_11 : LevelN true n51_T 6 n51_d6_11 :=
  levelStep_fast (nl := 669) (nx := n51_x5) (hintWords 1024 6 [0x38000380e0380e,0xa0198502003800,0x801e080100a019,0x8c200000f03800,0x801d0742007615,0x858006f01e06c0e,0x3c1b001bb3f02d,0x6c190000f03cac,0x641906c2885c28,0xf038000341b,0x3c0f08c1d0741b,0x6e1803c0f06c0f,0x64820541e0781b,0x802006c190a028,0x5418078170781b,0x2288a08c1505415,0x3f48a078180581e,0x60180600006000,0xa0190601806018,0x6c200801b06428,0x541e0001805800,0xa0192281e15455,0x864280a01e86020,0xa08a868002ccaf,0x850008701e0a21b,0x2c4070a0192c01b,0x7828874280002f,0x6fd0703c20078b2,0x6f00e22a1e0002f,0x4201e06c2d87c00,0x1c0]) n51_cfg n51_l5 n51_len5 rfl (by decide +kernel)
def n51_d6_12 : List (List Nat) := [[w122,w154,w197,w268,w269,w326,w368],[w57,w122,w154,w197,w269,w326,w368],[w32,w122,w154,w197,w269,w326,w368],[w133,w154,w197,w219,w269,w326,w368],[w154,w197,w219,w269,w326,w368],[w133,w154,w197,w269,w285,w326,w368],[w154,w197,w269,w285,w326,w368],[w133,w146,w154,w197,w269,w326,w368],[w146,w154,w197,w269,w326,w368],[w133,w154,w197,w269,w326,w339,w368],[w154,w197,w269,w326,w339,w368],[w133,w150,w154,w197,w269,w326,w368]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_l6_12 : LevelN true n51_T 6 n51_d6_12 :=
  levelStep_fast (nl := 669) (nx := n51_x5) (hintWords 1024 6 [0x742306c1e8801b,0x7a227040088509,0x7090a0782088c20,0x22d0b0741e06016,0xa0280b0a057,0x300a22c0a0000a,0x802806c8b15c28,0x280bc2807828,0x80231f80002c0a,0x481204c0008c13,0x48000480004812,0xa0190a0190487e,0x1f87e1f82008014,0x120802f0801e,0x480004c7e04800,0x4c0015e2408c1b,0x640004c1300023,0x641b0a2250a01b,0x6c2f06c1106c19,0x4c0004c120001e,0x234862181304c13,0x1608c170bc23,0x58000581605816,0xa0190588d05800,0x801b0801b0a019,0x58002348d0bc18,0x58230781600017,0x8c00]) n51_cfg n51_l5 n51_len5 rfl (by decide +kernel)
def n51_d6_13 : List (List Nat) := [[w150,w154,w197,w269,w326,w368],[w133,w154,w197,w269,w308,w326,w368],[w79,w133,w154,w197,w269,w326,w368],[w133,w154,w197,w269,w326,w346,w368],[w84,w133,w154,w197,w269,w326,w368],[w133,w154,w197,w258,w269,w326,w368],[w133,w154,w197,w269,w326,w357,w368],[w22,w133,w154,w197,w269,w326,w368],[w49,w133,w154,w197,w269,w326,w368],[w133,w154,w197,w268,w269,w326],[w32,w133,w154,w197,w269,w326],[w120,w154,w197,w269,w308,w326,w368]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_l6_13 : LevelN true n51_T 6 n51_d6_13 :=
  levelStep_fast (nl := 669) (nx := n51_x5) (hintWords 1024 6 [0xa0190001705c00,0x6c200801b06428,0x5c16238000541e,0x5c1705c0000017,0x788e2388e89817,0xa02808c280648e,0x8a428074238a227,0xa02808e2a08c28,0x74230a22c0a22b,0x741b08e2d06c23,0x8e2e0802008c23,0x8c02306e2f06c1d,0x801d08c578c400,0x74230742308232,0x11000390e411,0x8c200802300020,0x8c000441189823,0x8aa280441104400,0x1808e3304c1d,0x60230001e00000,0x74160763408c00,0x8c230784411018,0x818060180601e,0x8d4020a02800028,0x8de36]) n51_cfg n51_l5 n51_len5 rfl (by decide +kernel)
def n51_d6_14 : List (List Nat) := [[w120,w154,w197,w269,w326,w368],[w79,w154,w269,w308,w326,w368],[w84,w154,w269,w308,w326,w368],[w88,w154,w269,w308,w326,w368],[w154,w197,w258,w269,w308,w326,w368],[w154,w197,w308,w326,w357,w368],[w22,w154,w197,w269,w308,w326,w368],[w22,w154,w197,w308,w326,w368],[w154,w197,w268,w269,w308,w326,w368],[w154,w197,w268,w308,w326,w368],[w57,w154,w197,w308,w326,w368],[w154,w197,w269,w301,w308,w326,w368]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_l6_14 : LevelN true n51_T 6 n51_d6_14 :=
  levelStep_fast (nl := 669) (nx := n51_x5) (hintWords 1024 6 [0x8000000200828,0xc020000001238,0x8c1e0bc2f07800,0x2dc4e008230741d,0xa070082000802,0x8e84e8e44e8d44e,0xa23f8fa3d8f23b,0xa0000080406419,0x66350a2410a240,0xa02006c1b08019,0xa0280a02890828,0x2b4280a0280a01b,0x90c280a02806419,0x91419066390a244,0xa0280a24891e46,0xa028924280a02f,0x741d0a01b0a028,0x64199282807491,0x9324b064198e828,0x74910742824491,0x724d098260a019,0x801f8ec2007cba,0x801907c199141f,0x80200782092c1f,0x80200641907c19,0x93e4e0802009820,0x642800a5008020,0x9482a9442006c1a,0x641909a5406653,0x95e5607c2006a55,0x6c268f0da098bb,0x781e9302691826,0xa01900a5a96658,0xe42024c3906c39,0x36e5c96c392f01d,0x6439066282463d,0xe6470e41b0e41b,0x24c94244390e439,0x74391742095a5d,0x64919781d07491,0x1741d0641917420,0xe4200825f06419,0x805d8f820174bd,0x74202445d9205d,0x64280a01907491,0x980280a02608026,0x261]) n51_cfg n51_l5 n51_len5 rfl (by decide +kernel)
def n51_d6_15 : List (List Nat) := [[w154,w197,w269,w301,w326,w368],[w154,w197,w269,w326,w367,w368],[w27,w154,w197,w269,w308,w326,w368],[w27,w154,w197,w269,w326,w368],[w34,w154,w197,w269,w326,w368],[w154,w197,w269,w306,w308,w326,w368],[w154,w197,w269,w306,w308,w326],[w154,w197,w269,w306,w326,w368],[w154,w197,w269,w306,w326],[w4,w154,w197,w269,w308,w326],[w36,w154,w197,w269,w326,w368],[w154,w197,w269,w308,w324,w326,w368]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_l6_15 : LevelN true n51_T 6 n51_d6_15 :=
  levelStep_fast (nl := 669) (nx := n51_x5) (hintWords 1024 6 [0x780098800068be,0x6807068050d836,0x641a0640d0681a,0x781e080190780f,0x741d0782b0a020,0x280001f0a023,0xac2807c2807e63,0x990230a02809828,0x994280741d0a01d,0x6819098190a002,0x99e660a02808028,0xbc2f9a6680bc00,0x2b4260bc0700000,0x641903c0509826,0x741d0bc1f0a00d,0x984a128262fc23,0x200802f09826,0x280a26b9a828,0xa01f0a02b0a000,0x741d074280a01a,0x802b0a26c08c28,0xe428064029b41e,0x24c200e4190e428,0x9b8390a02824491,0xe6360e0280e26f,0xe4280e4280e439,0xe4390e4280e428,0x24c932465808039,0xe4c00a2660a260,0x8c009c4239c000,0x8c382443808c00,0xe4390e40b0e409,0x6413064110e439,0xbc1e0809124439,0x24423174280782f,0xe0c10e43808c91,0x7bc38080380e439,0x8e740e2739c838,0xe4398683882438,0xe4390e4390e439,0xe4390e4390e439,0x82510824d0e491,0x24c919d8239d423,0xa0390e49124493,0x24e3723c2823c93,0x24c2824c2824c93,0x986590809324c28,0xa2770002899c28,0xa0970a05d0a000,0xe4390a01e0a02f,0xa01900a7817428,0x9e82807a5e9e420,0x1d08c28]) n51_cfg n51_l5 n51_len5 rfl (by decide +kernel)
def n51_d6_16 : List (List Nat) := [[w32,w154,w197,w269,w308,w326,w368],[w79,w154,w181,w197,w269,w326,w368],[w154,w181,w197,w269,w326,w368],[w76,w154,w197,w269,w326,w368],[w79,w154,w197,w269,w326,w335,w368],[w154,w197,w269,w326,w335,w368],[w10,w154,w197,w269,w326,w368],[w79,w154,w197,w208,w269,w326,w368],[w154,w197,w208,w269,w326,w368],[w78,w154,w197,w269,w326,w368],[w79,w154,w197,w214,w269,w326,w368],[w154,w197,w214,w269,w326,w368]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_l6_16 : LevelN true n51_T 6 n51_d6_16 :=
  levelStep_fast (nl := 669) (nx := n51_x5) (hintWords 1024 6 [0xa02f0825606428,0x101d08c449ec28,0x10280a23f00028,0x10c2120040a004,0x2661c0101b01004,0x100400a7c00004,0x4000000400000,0x74230782f0bc1e,0x9fa7d1223f08c1d,0x28a0400a027f,0xac280982806828,0xa01d0741d0a028,0x682806828a0823,0x6c2b0a02806c1e,0xbc0007cc30641f,0x7c0507c1fa0c00,0x381906c1b07c07,0x74230a02604019,0xa16840a0000bc1d,0x9828000000a028,0xa01f0a01a0a0ad,0x900260a0230741d,0x6c1907c280a01f,0x7800a18000acc4,0xae400ac070ac05,0x400e078190ac2b,0x781a0a0190642b,0x6c1e06c230741d,0xa288a1c280001e,0xa0390a00000028,0xa01e0a02f0a093,0xe4390a0390a05d,0x649b0a09790439,0xa2400174c506c5d,0x1740b1740908c00,0x48191745d17641,0x782f0bc1e06414,0x8c9b26c1b0e428]) n51_cfg n51_l5 n51_len5 rfl (by decide +kernel)
def n51_d6_17 : List (List Nat) := [[w79,w154,w197,w269,w326,w357,w368],[w79,w154,w197,w326,w357,w368],[w22,w79,w154,w197,w326,w368],[w49,w79,w154,w197,w269,w326,w368],[w79,w154,w197,w268,w326,w368],[w57,w79,w154,w197,w269,w326,w368],[w57,w79,w154,w197,w326,w368],[w79,w154,w197,w269,w324,w326,w368],[w32,w79,w154,w197,w269,w326,w368],[w128,w154,w197,w269,w326,w346,w368],[w128,w154,w197,w269,w326,w368],[w84,w154,w269,w326,w346,w368]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_l6_17 : LevelN true n51_T 6 n51_d6_17 :=
  levelStep_fast (nl := 669) (nx := n51_x5) (hintWords 1024 6 [0x9f49ba281b0802b,0xac1e0781f080df,0x98190641f31a8b,0xa428fa3a8da301b,0x6c1b0641906426,0x6c190981b0641b,0x6c1b9fa9106c1f,0x31c1e06c1b06c26,0x6c1b9fc1f07c26,0x641d0643906439,0xe4c806c1d0749b,0x6c198a89b06c1b,0x6e920e4390e419,0x809726e931741b,0xa5019064972701b,0x80e0a003906e90,0xa05d3241d0745d,0xa004a581e0a295,0xa6028a4c1ba5c19,0x8c1da401b0a02f,0x18280a0000a006,0x18060a299,0x801b00008a6806,0x70180006c20,0xb40608c1d07423,0xbc0672406018ca,0x6428a6e990b406,0xa0280000602019,0x6419a7028a6428]) n51_cfg n51_l5 n51_len5 rfl (by decide +kernel)
def n51_d6_18 : List (List Nat) := [[w154,w197,w258,w269,w326,w346,w368],[w49,w154,w197,w269,w326,w346,w368],[w154,w197,w265,w269,w326,w346,w368],[w154,w197,w265,w269,w326,w368],[w54,w154,w197,w269,w326,w346,w368],[w54,w154,w197,w269,w326,w368],[w154,w197,w268,w269,w326,w346,w368],[w57,w154,w197,w269,w326,w346,w368],[w154,w197,w269,w324,w326,w346,w368],[w154,w197,w269,w326,w344,w346,w368],[w154,w197,w269,w326,w344,w368],[w11,w154,w197,w269,w326,w368]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_l6_18 : LevelN true n51_T 6 n51_d6_18 :=
  levelStep_fast (nl := 669) (nx := n51_x5) (hintWords 1024 6 [0x32c280a02b0682b,0x41b0029d0001a,0xa01a0681a00c1a,0x6c100641903426,0x681b0bc230741d,0x829e000280a29c,0xa0010ac2b00c00,0x800d064190401f,0xac2b330230741d,0xa7c2f0829c0ac2b,0xa02806ea00bc06,0x80190a01d08ea1,0x27806a8ea20a028,0x334282749e01aa4,0x2a608ea50005e,0x2c5e0242300023,0x6c2006c5e1785e,0x5c190549d08c20,0x440a02f27419,0xa0440a0000a2a7,0xa09f0a01b0a020,0x44110440a05e]) n51_cfg n51_l5 n51_len5 rfl (by decide +kernel)
def n51_d6_19 : List (List Nat) := [[w84,w154,w184,w197,w269,w326,w368],[w154,w184,w197,w269,w326,w368],[w84,w154,w197,w269,w279,w326,w368],[w154,w197,w269,w279,w326,w368],[w84,w154,w189,w197,w269,w326,w368],[w154,w189,w197,w269,w326,w368],[w83,w154,w197,w269,w326,w368],[w84,w154,w197,w269,w326,w369],[w84,w154,w197,w206,w269,w326,w368],[w84,w154,w197,w206,w269,w326],[w154,w197,w206,w269,w326,w368],[w154,w197,w206,w269,w326]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_l6_19 : LevelN true n51_T 6 n51_d6_19 :=
  levelStep_fast (nl := 669) (nx := n51_x5) (hintWords 1024 6 [0xaa6a8a6c000a008,0x2028020080a028,0x7c8080200833852,0xaa800020a007808,0x6c000000802006,0x201b08020,0x908230741d08c05,0x98280a052a6c52,0x33c190a028ab2ab,0x20001f30801f,0xc1f0041f07ead,0x6420078280ac1f,0x741d08c1903c0e,0xabeae0a02807c20,0x2b00002806428,0x41b72c263401b,0xc26098ad0981b,0x640f0381906828,0x6c2608c1d0741b,0xa0000781b09826,0xa028acab1,0x6c280802817828,0xa0441102827828,0xa2a82405e0a05e,0xa2ab0a09f0a090,0x110a11109f27eae,0xa09f27c2827c28,0x284a10a09f27c9f,0x1102810c28aa443,0xa2ac0a09f2849f,0xa0440a044112af,0x344441102811044,0x10c23002b300044,0x2c440242310ca1,0x110441104490c44,0x641b0802006c44,0x8c5e0a01906016,0x284a107823284a1,0x110433484410c44,0x10c2310eb410c44,0x10e0b10df410dcd,0x11044110441101e,0x110441104491044,0x8eb508c4411044,0x7844110a1112b6,0x1eae2b7]) n51_cfg n51_l5 n51_len5 rfl (by decide +kernel)
def n51_d6_20 : List (List Nat) := [[w84,w154,w197,w269,w326,w357,w368],[w22,w84,w154,w197,w269,w326,w368],[w84,w154,w197,w268,w269,w326,w368],[w57,w84,w154,w197,w269,w326,w368],[w32,w84,w154,w197,w269,w326,w368],[w88,w154,w186,w197,w269,w326,w368],[w154,w186,w197,w269,w326,w368],[w88,w154,w197,w269,w280,w326,w368],[w154,w197,w269,w280,w326,w368],[w88,w154,w188,w197,w269,w326,w368],[w154,w188,w197,w269,w326,w368],[w88,w154,w197,w269,w326,w336,w368]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_l6_20 : LevelN true n51_T 6 n51_d6_20 :=
  levelStep_fast (nl := 669) (nx := n51_x5) (hintWords 1024 6 [0x916b7084260801e,0xae81f286b906428,0xa81e06c190a008,0x6c28aec2891ab8,0x6428022bc08c1d,0x82be0a01eaf647,0x749f9202307428,0xa0780002803044,0x1900c0a00c0301d,0x8300c7380c030d4,0x2878000780300c,0x801b000000300c,0x782f0bc1e06c20,0x19249024000000c,0xa0930a02819078,0x800025cd50641d,0x25c0125c97afc00,0x250940a05d25c03,0x48190802f0801e,0x24c280a09706413,0x2c0000280641d,0x24c9c004933581b,0xe42800c9324c1d,0x48190781b0bc1b,0x24c9306c9306413,0xa0282709c24c93,0x27c9e]) n51_cfg n51_l5 n51_len5 rfl (by decide +kernel)
def n51_d6_21 : List (List Nat) := [[w154,w197,w269,w326,w336,w368],[w88,w154,w193,w197,w269,w326,w368],[w154,w193,w197,w269,w326,w368],[w88,w154,w197,w258,w269,w326,w368],[w88,w154,w197,w269,w326,w357,w368],[w22,w88,w154,w197,w269,w326,w368],[w49,w88,w154,w197,w269,w326,w368],[w154,w197,w258,w269,w292,w326,w368],[w154,w197,w269,w292,w326,w368],[w154,w197,w258,w269,w305,w326,w368],[w154,w197,w269,w305,w326,w368],[w22,w154,w197,w258,w326,w368]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_l6_21 : LevelN true n51_T 6 n51_d6_21 :=
  levelStep_fast (nl := 669) (nx := n51_x5) (hintWords 1024 6 [0xb04000bc0027cd7,0x27c0727c0527c9f,0x801b0801b27c9f,0x581928ca30a044,0x280a09f06417,0x149e3601e002c2,0x802006c072789e,0x5c160645e0a01b,0x2909e2789e92819,0xa01b0a2c30a0a4,0x92ec40a0200a019,0xa01bb142807423,0xa24c06428032c6,0xb201b03428082c7,0x341b0340d03400,0x640d2041e0341b,0x3c000342806428,0x36c8b2400,0x68230741d08c10,0x1a0a019b2828,0x682806acb00028,0x68280682806828,0x6acab300309802,0x741d08c2b01c06,0x3c1b06c1b06c28,0x6455c0781b0000d,0x781b06eca06ec8]) n51_cfg n51_l5 n51_len5 rfl (by decide +kernel)
def n51_d6_22 : List (List Nat) := [[w49,w154,w197,w258,w269,w368],[w154,w197,w257,w269,w326,w368],[w59,w154,w197,w258,w269,w326,w368],[w59,w154,w197,w269,w326,w368],[w154,w197,w258,w269,w326,w357,w368],[w154,w197,w258,w269,w357,w368],[w154,w197,w258,w326,w357,w368],[w57,w154,w197,w258,w269,w326,w368],[w32,w154,w197,w258,w269,w326,w368],[w131,w154,w197,w269,w326,w357,w368],[w131,w154,w197,w269,w326,w368],[w87,w154,w197,w269,w326,w357,w368]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_l6_22 : LevelN true n51_T 6 n51_d6_22 :=
  levelStep_fast (nl := 669) (nx := n51_x5) (hintWords 1024 6 [0x5741b0800003410,0x1935781b06d92,0x1b002ce06ecd,0x6c28064280641b,0x741c06c2c06c2a,0x23b3c000701b,0x482a064280a019,0x70180582c07014,0x8c1c6515f0701b,0x701e0701b2689a,0x5801cb442006ed0,0xb482006c1b06d95,0x8020294a50801b,0x7acc07ac965961,0x6ed30bc1e08020,0xa82f0bca52941b,0x8162000200382c,0x3820b56d403820,0x3800064280a019,0xf0380000010,0x3ac0e08c1d07423,0xbc0e0800e03963,0xa0200642007c0e,0x2d7b581f]) n51_cfg n51_l5 n51_len5 rfl (by decide +kernel)
def n51_d6_23 : List (List Nat) := [[w87,w154,w197,w269,w326,w368],[w22,w154,w197,w269,w357,w368],[w49,w154,w197,w326,w357,w368],[w154,w197,w268,w269,w326,w357,w368],[w154,w197,w269,w324,w326,w357,w368],[w154,w197,w269,w326,w354,w357,w368],[w154,w197,w269,w326,w354,w357],[w154,w197,w269,w326,w354,w368],[w154,w197,w269,w326,w354],[w6,w154,w197,w269,w326,w357],[w9,w154,w197,w269,w326,w368],[w22,w154,w161,w197,w269,w326,w368]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_l6_23 : LevelN true n51_T 6 n51_d6_23 :=
  levelStep_fast (nl := 669) (nx := n51_x5) (hintWords 1024 6 [0x7c2800028b6000,0x7c080042b07c04,0x8c1d0742801426,0x7c2807c2807c28,0x6c1b06c1b06c1b,0x8197594000380f,0x802006c1b0801b,0x8020b6820b6420,0x661660000e0401e,0x3adb080200801e,0xa80eb701d08c2c,0x841d03add07423,0x7e0206656708021,0xb502208022b7ede,0xb582408024a3020,0x8020080200bc20,0x5a01d084210802f,0x8ee0001f97419a,0x882300023002e1,0x668d9382308821,0x90210902806428,0x8c2c04c2104423,0x5c210542008421,0x802f0842108c2a,0x90225a4ed08821,0x7d822744200899b,0x8a1e0882f089fa,0x9023b9022b8ee2,0x928ea282493c20,0x92e5092b90902f,0x8c200bc20b4423,0x842f08c2008420,0x6716a2ac200842f,0xb546f0806f7ec20,0xb5ca6080a6a3c20,0x802c080200bc20,0x20b98000802a,0xb020064280a019,0x5acab084200a820,0x3e90081fc0819d,0x5b2e8b9c0003c1b,0x3c265b81b74da0,27]) n51_cfg n51_l5 n51_len5 rfl (by decide +kernel)
def n51_d6_24 : List (List Nat) := [[w22,w161,w197,w269,w326,w368],[w154,w161,w197,w269,w326,w368],[w161,w197,w269,w326,w368],[w22,w151,w197,w269,w326,w368],[w22,w154,w197,w202,w269,w326,w368],[w22,w154,w202,w269,w326,w368],[w154,w197,w202,w269,w326,w368],[w154,w202,w269,w326,w368],[w22,w154,w194,w269,w326,w368],[w21,w154,w197,w269,w326,w368],[w22,w154,w197,w269,w326,w329,w368],[w154,w197,w269,w326,w329,w368]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_l6_24 : LevelN true n51_T 6 n51_d6_24 :=
  levelStep_fast (nl := 669) (nx := n51_x5) (hintWords 1024 6 [0xba41b0940003c0f,0x6eeb0941b06eea,0x20c8306c2f06c1b,0x9481b74eeebb6ec,0x3c2f06c1b06c1b,0x3d6d3b80f03c1b,0x3dbd03da10940f,0x3dbc03c2f03c1b,0xa2ef0663003c83,0x3c19066f00a16f,0x3c0e0000d00000,0x94230741d08c00,0x6ef4096f3bcaf1,0xbc2f03c1b03dbd,0x96f620c83bd5bc,0x942f0941b09650,0x6ec609483096ba,0x20c8306ef706c2f,0x6c2f20c83be6f8,0xbeefa06c582b00f,0x341bbf05806c1b,0xbf4a729c1b0381b,0x3c0f03c0f03c0f,0xbc1b06c1b06e53,0x64260a026beae9,0xaafe06c2606e54,0x6c1bbaae706c27,0x6c1909826bec27,0xa42906c2f06c1b,0x9501b753005baff,0x6c1b06f02c041b,0x2609c2809c2f,0x982809b0300028,0x98280982809828,0x98280982909828,0x981f0141a00c02,0xa01dc10230a008,0x5bc2809c280741d,0x9dd209f06c1427,0x9e1f09c2f09c1b,0x982806e3109c29,0xc1c280bc2809828,0x6c28c24290a708,0xa42906f0a06c2f,0x1642f0a429c330b,0x1641b06eebba01b,0x681b2b42606efc,0xc34a92a41b07c1b,0x982606dd509b0e,0x6c000bc1b06c1b,0x6c1bc430f,0x6c28c442806c19,0x841b0701b06419,0x6dd7689730a81b,0x2489206e5608c2a,0xc36ffbf6ec0a82f,0x761a35d02a06c1d,0x95c2300312001fd,0x70280642806691,0x542a06c140a812,0x6c2f0a82105c2a,42]) n51_cfg n51_l5 n51_len5 rfl (by decide +kernel)
def n51_d6_25 : List (List Nat) := [[w22,w49,w154,w197,w269,w326,w368],[w22,w49,w154,w197,w269,w368],[w22,w49,w154,w197,w326,w368],[w22,w57,w154,w197,w269,w326,w368],[w22,w154,w197,w269,w324,w326,w368],[w49,w154,w173,w197,w269,w326,w368],[w154,w173,w197,w269,w326,w368],[w49,w154,w197,w212,w269,w326,w368],[w154,w197,w212,w269,w326,w368],[w48,w154,w197,w269,w326,w368],[w49,w154,w197,w269,w271,w326,w368],[w154,w197,w269,w271,w326,w368]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_l6_25 : LevelN true n51_T 6 n51_d6_25 :=
  levelStep_fast (nl := 669) (nx := n51_x5) (hintWords 1024 6 [0x6c2bc2810bded0,0x6c1bb482006c20,0x6c2006c1b06c1b,0xbed30782f69175,0xc4c200802f0bc2f,0x5d81b06c1ec501e,0x1770b052f8071a5,0xbc2117b0c056f9,0x200400fc541d,0x40100801069ad9,0x4010081a71e410,0xa0280641021c1e,0x40000400e00019,0x741d08c0d00000,0x64280af13b6423,0x280002b0a2da,0xac2b0a0280af16,0xac1f0042b2a828,0x8c1a01c060ac04,0x314b68280741d,0x2008318c5c20,0xa3190a02006400,0x80210801906420,0x81a85e02c0801c,0x6a5790b0200742c,0x8c2c08c00c6800,0x258960a0190a019,0x802c084130b011,0xb0200b0180581c,0xb01e]) n51_cfg n51_l5 n51_len5 rfl (by decide +kernel)
def n51_d6_26 : List (List Nat) := [[w49,w154,w197,w268,w269,w326,w368],[w32,w49,w154,w197,w269,w326,w368],[w154,w197,w268,w269,w298,w326,w368],[w154,w197,w269,w298,w326,w368],[w197,w268,w269,w298,w326,w368],[w197,w269,w298,w326,w368],[w41,w197,w268,w269,w326,w368],[w154,w197,w268,w269,w307,w326,w368],[w154,w197,w269,w307,w326,w368],[w154,w197,w268,w269,w326,w356,w368],[w154,w197,w269,w326,w356,w368],[w50,w154,w197,w268,w269,w326,w368]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_l6_26 : LevelN true n51_T 6 n51_d6_26 :=
  levelStep_fast (nl := 669) (nx := n51_x5) (hintWords 1024 6 [0x7010c6c1d08021,0x16c1b044116a97a,0x74110002316c1b,0x5ecf10441108011,0x16c116ac7a04411,0x8381106c1106c11,0x16c1116c1188411,0x110a0190a019,0x782f0bc1e00013,0xc707a0500000011,0x1e87a06e5b06c7a,0x6c000441116c5b,0x16c5b06f1e06f1d,0x16c1b16c5b16c5b,0x1ea5a1e85b08c23,0x1eb201eb1f1e81b,0x1e85b1eabc1ea9f,0x6c1116c5b16c5b,0x16c5b16f1b06edb,0x16f24c8f22c845b,0x16c5b16c5b0445b,0x16c5b044110445b,0xc945c0441104411,0x1705c06e5c06c5c,0xc9c1bc981b04c7e,0x6c7e1f87e0501b,0xa039c971c1f823,0xe41d0e4190e41b,0x28000390a039,0xe4280e4280e728,0xe4910e4390e428,0xbc280780324c02,0xe40a0e4390e428,0x6c1bc9b1d1740b,0x6b17d0742308c2c,0xbc008882f7f9d9,0xa4a5d8cc21ca400,0xa0190a019af42f,0x381d06c1b25495,0x842f06c2a0401d,0x58ab0842f08421,0x74200842105c21,0x2306c1bc9f1e]) n51_cfg n51_l5 n51_len5 rfl (by decide +kernel)
def n51_d6_27 : List (List Nat) := [[w50,w154,w197,w269,w326,w368],[w57,w154,w197,w268,w269,w326],[w154,w197,w268,w269,w324,w326],[w57,w154,w177,w197,w269,w326,w368],[w154,w177,w197,w269,w326,w368],[w57,w154,w197,w215,w269,w326,w368],[w154,w197,w215,w269,w326,w368],[w57,w154,w197,w269,w326,w330,w368],[w154,w197,w269,w326,w330,w368],[w57,w154,w197,w260,w269,w326,w368],[w154,w197,w260,w269,w326,w368],[w154,w197,w269,w324,w326,w341,w368]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_l6_27 : LevelN true n51_T 6 n51_d6_27 :=
  levelStep_fast (nl := 669) (nx := n51_x5) (hintWords 1024 6 [0xa0190001eca800,0x74100381d06428,0xb0170582c0701b,0x7aa007a0f6b57e,0x832b0b02c06c1b,0x7400044140e439,0x6dae5ff2c0801d,0x741b0801b0801b,0x7682308daf6001d,0x8c23cb823cb5ff,0xe439a4e5e1d074,0xbcab08c230741d,0x80230bc2f08c20,0x501d0742008c23,0x74206072b00020,0x608f30502005014,0x52110502005014,0x64280a01921414,0xbc1e0001404800,0x4400000140782f,0x80190a05d2172b,0xa000174281741d,0x174280a05dcbc00,0x25c0126c5d17428,0xa02f0a01e0105d,0x80200e40b0285d,0x20076db06101c,0x669497f300002f,0x34200802806428,0xa8200841d03c1d,0xa82a05c160a82a,0x1b16172c08020,0x64280641e00331,0x800f0741d03428,0x801c05c160702c,0x6181c0701ccb020,0x541507815055b2,0x5415cc800]) n51_cfg n51_l5 n51_len5 rfl (by decide +kernel)
def n51_d6_28 : List (List Nat) := [[w154,w197,w269,w326,w341,w368],[w197,w269,w324,w326,w341,w368],[w197,w269,w326,w341,w368],[w15,w197,w269,w324,w326,w368],[w154,w197,w269,w324,w326,w345,w368],[w154,w197,w269,w326,w345,w368],[w154,w197,w269,w324,w326,w355,w368],[w154,w197,w269,w326,w355,w368],[w23,w154,w197,w269,w324,w326,w368],[w23,w154,w197,w269,w326,w368],[w32,w154,w197,w269,w324,w326],[w32,w154,w165,w197,w269,w326,w368]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_l6_28 : LevelN true n51_T 6 n51_d6_28 :=
  levelStep_fast (nl := 669) (nx := n51_x5) (hintWords 1024 6 [0x541561cf505415,0x80815784156cc7b,0x54150548205415,0x54820541e0541e,0x6c280642806482,0x5482cb42006c20,0x540005c0005415,0x600000015cc882,0xcd01e0787bccc7b,0x208822082307b35,0x208820780005415,0x1ec1e2088220815,0x1eea31ee961ee78,0x1ef371ef361ec1e,0xc56dc078821ec82,0x20b3bceb39ce01e,0x208822088220b2e,0x208150548220882,0x54822088220882,0x208820541505482,0x785fcf05f05415,0x2342307b3ecf41e,0x2348d0601e05c8d,0xa05ecf3330788d,0x280005e0a019,0x178281782817b3f,0xa02806c9d17828,0x178072780617820,0x7b3dcd04402c0a,0x6241d08c2a08c20,0x2000203081b4,0x64280669708340,0x80200b02007828,0x740e0742108421,0x84122ac210800f,0xbc2117b4108413,0x8c1e06f3ecd41d,0x6c190001bd0800,0x641906c28d0c28,0x740f0381d0701b,0x6d58a0a8130482a,0x781b06e7906de2,0x5418d102f0a82a,0xcc9b662c1d07400,0x110761d81e0781e,0x2f0601d07444,0x6018060230618c,30]) n51_cfg n51_l5 n51_len5 rfl (by decide +kernel)
def n51_d6_29 : List (List Nat) := [[w154,w165,w197,w269,w326,w368],[w32,w154,w197,w207,w269,w326,w368],[w154,w197,w207,w269,w326,w368],[w32,w154,w197,w269,w272,w326,w368],[w154,w197,w269,w272,w326,w368],[w32,w154,w197,w259,w269,w326,w368],[w154,w197,w259,w269,w326,w368]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_l6_29 : LevelN true n51_T 6 n51_d6_29 :=
  levelStep_fast (nl := 669) (nx := n51_x5) (hintWords 1024 6 [0x618d3dc180bc18,0x602f0601879018,0xa0280648a06018,0x601b0802006c19,0x180601805800,0xa0440540000018,0x110281104411019,0xa044d14000a000,0x110441102811028,0xa0200a01b28444,0x110440204427c05,0xbc5e02c4402844,0x80006dd8f07020,0xa0190a019d1800,0xb02c0bc2008021,0x482c0401d0740d,0xd102f06c2c0b013,0x6c00d1c006e190,0xa0190a0198d01c,0x740d0a81b26098,0x70130481c0401d,0x73440701c06c2f]) n51_cfg n51_l5 n51_len5 rfl (by decide +kernel)
def n51_d6 : List (List Nat) := ((((n51_d6_0 ++ (n51_d6_1 ++ n51_d6_2)) ++ ((n51_d6_3 ++ n51_d6_4) ++ (n51_d6_5 ++ n51_d6_6))) ++ (((n51_d6_7 ++ n51_d6_8) ++ (n51_d6_9 ++ n51_d6_10)) ++ ((n51_d6_11 ++ n51_d6_12) ++ (n51_d6_13 ++ n51_d6_14)))) ++ (((n51_d6_15 ++ (n51_d6_16 ++ n51_d6_17)) ++ ((n51_d6_18 ++ n51_d6_19) ++ (n51_d6_20 ++ n51_d6_21))) ++ (((n51_d6_22 ++ n51_d6_23) ++ (n51_d6_24 ++ n51_d6_25)) ++ ((n51_d6_26 ++ n51_d6_27) ++ (n51_d6_28 ++ n51_d6_29)))))
theorem n51_l6 : LevelN true n51_T 6 n51_d6 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append n51_l6_0 (LevelN_append n51_l6_1 n51_l6_2)) (LevelN_append (LevelN_append n51_l6_3 n51_l6_4) (LevelN_append n51_l6_5 n51_l6_6))) (LevelN_append (LevelN_append (LevelN_append n51_l6_7 n51_l6_8) (LevelN_append n51_l6_9 n51_l6_10)) (LevelN_append (LevelN_append n51_l6_11 n51_l6_12) (LevelN_append n51_l6_13 n51_l6_14)))) (LevelN_append (LevelN_append (LevelN_append n51_l6_15 (LevelN_append n51_l6_16 n51_l6_17)) (LevelN_append (LevelN_append n51_l6_18 n51_l6_19) (LevelN_append n51_l6_20 n51_l6_21))) (LevelN_append (LevelN_append (LevelN_append n51_l6_22 n51_l6_23) (LevelN_append n51_l6_24 n51_l6_25)) (LevelN_append (LevelN_append n51_l6_26 n51_l6_27) (LevelN_append n51_l6_28 n51_l6_29)))))
def n51_x6 := toC16 n51_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_len6 : 355 = n51_d6.length := by decide +kernel
def n51_d7_0 : List (List Nat) := [[w154,w197,w243,w269,w326,w368],[w154,w243,w269,w326,w368],[w95,w154,w269,w326,w368],[w154,w197,w269,w299,w326,w368],[w112,w154,w197,w269,w326,w368],[w154,w197,w269,w326,w342,w368],[w122,w154,w197,w269,w326,w368],[w133,w154,w197,w269,w326,w368],[w154,w197,w269,w308,w326,w368],[w79,w154,w197,w269,w326,w368],[w154,w197,w269,w326,w346,w368],[w84,w154,w197,w269,w326,w368]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_l7_0 : LevelN true n51_T 7 n51_d7_0 :=
  levelStep_fast (nl := 355) (nx := n51_x6) (hintWords 512 7 [0,0x19000003219,0,0x1800000af,0x2c032190c8000000,0x643219588643219,0x6432b30c86432b2,0x2d568190c8646019,0x2e850b95c2dc50b6,0xa17ebe5e8a178bb,0x74601d1830982c0,0x3218ec662b118628,0x32c6030653246030,0x640000,0x19800000000000,0x3399a00000006000,0x355a8d369345a0cf,0x369b2d86bb586030,0xc060dd6e0c060db,0x6432190006400de,0x6432190c8643219,0x3219,0,0x1e0f0e371385c0df,0xe63c1e1cae4,0,0x39c0000738000000,0x1d000000000000,0x80900000000b600,0x1216e200c921d248,0x3b490ec243add419,0x77120b648,0x3cc40f278bc040ef,0x3ddecf51016cb6f4,0x3f1f6207d3e5f020,0x3f8401d2d874b6fd,0x1ce008016cb6ff,0x139741b81404324e,0x412061b000000019,0x424370883c183705,0x2170a0ea143a85,0,0x1ce00,0x1380000000000000,0x4389d0d2706c9d0c,0x446201b879390a4e,0x2150b140dc4e241b,0x2308542c5e2d15,0,0,0x119000023200,0x14a3452000000082,0x64a51c290bca51b,0x14a3d1d0c9497a2f,0x4845e2f9047ca482,0x4920c2f7c0be4722,0x1274120a4d25,0x4aa522f4120a5000,0x2562f0ea083a82,0x7a5b2c0c8b40119,0x4be5d030f0645ac0,0x98cc1f61e,0x4cc3a8a0ea2a641e,0x198af000000134,0x1d000000000000,0x23200000000000,0xb40000000000000,0x785b3716cd85b35,0x4ea721e9c0b5142d,0x2283d3c4522a761e,0x64ae000e8027a8a,0x8c32576188e7f3e,0x50e84fe11d068109,0x51a5623a2d126423,0x147,0,0,0x15e905700000001d,0x74af4b2bd28af49,0x769f4ea6d303a57,0x743a1d0e8743b50,0x2c03202a88743a1d,0x4300420010643202,0x54800025b8a00002,0x2440535014680553,0x6432190c8669002,0x6433540c866a819,0x643219aa8643219,0x55c32190cd583219,0x572b620ad566b020,0xa2bf5eae8812291,0x596c9631458ac360,0x76d0910ea46cf66,0x5ad2291b55a4501d,0x117428b6db00004,0x6432190cd503200,0x5cae228b85bedc28,0x75361d4ddd05173,0x6408b10c812ed75,0x46c081b023a40819,0x6692044d8126c04,0x6432190cd503219,0x6432190c8643219,0x6ef5790dde2ee1b,0x26efd7dbe26d377b,0x640cb20c81afe9b,0xbc0d0d033b00c19,0x197a280001a6e06,0x5280c9d036070000,0x6432190c8643219,0x6083219c10643219,0xbc5f830c8643219,0x5c451601461b0b84,0x67149d4ee271187,0x6305e9d4ee2c3219,0x638501d4e8753b8d,0x218028c863c0008,0x646dc280ce083200,0x643394c9d8c5192,0x743b9650e545019,0x233599cc65c3aa1,0x3b410190c8216619,0x203c088e0221c08,0x66aa190cd2c10a1,0x6704190c8643219,0x7832190c8643219,0x67942a1ce87b399b,0xcfa85421e]) n51_cfg n51_l6 n51_len6 rfl (by decide +kernel)
def n51_d7_1 : List (List Nat) := [[w88,w154,w197,w269,w326,w368],[w154,w197,w258,w269,w326,w368],[w154,w197,w269,w326,w357,w368],[w22,w154,w197,w269,w326,w368],[w49,w154,w197,w269,w326,w368],[w154,w197,w268,w269,w326,w368],[w57,w154,w197,w269,w326,w368],[w154,w197,w269,w324,w326,w368],[w32,w154,w197,w269,w326,w368]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_l7_1 : LevelN true n51_T 7 n51_d7_1 :=
  levelStep_fast (nl := 355) (nx := n51_x6) (hintWords 1024 6 [0x30c28685a00000c,0xa019074190000c,0x691690a1a368974,0xa1a7699950a1a5,0x6419065a96a18e,0x6419030b40640c,0x47c0c43c0c3b80c,0x740c0740c4e00c,0x64190655606419,0x64190641906419,0x6a8190641907419,0x741d075ad6b1ab,0x341d0741d0741d,0x34df0680d35cc4,0x6c00035af6b800,0x341b034ef03503,0x341c0341e03520,0x69b16c0190694c,0x69570696e06c19,0x681e069830681b,0x2b5b206daa0681c,0x71b406cae6cc1e,0x6ddb66d41d0701d,0x6cc1e6c81b6e5b8,0x701e6e81c0701b,0x38d83140e6ec1c,0x38f00800e3801f,0x4e40e0bc0e44510,0xe3e0200000e,0x5340e0840e6f5bc,0x5e17707d580801f,0x641f66c1f0bc1f,0x6fdbe0641f58020,0x6e1b76ac1f0841f,0x81c1081c00bdb9,0x8021085c2704ae,0x842170dc02b42f,0x85c7719c57102f,0x801d075c80841d,0x731cb7280003dc9,0x1ce03d0606dcd,0x745d073c1909800,0x65d30997106dd2,0x7002f2adb206c19,0xa81d0a9d406cac,0x364c603dd67541d,0x3c8f103ce10980f,0x3c2f03d1206c0f,0x994e03c2a03d3a,0x997906c2656959,0x982a0999c0982f,0x75dc00bdb206dac,0x7682a0a81b765d8,0x100bc2a0a9db,0x103ec20775dc,0x58c2077dde0642b,0x78ac704200642b,0x742c780202adb3,0x31c10789e10742c,0x80103882b040da,0x78104841044c10,0x802b53c100b010,0x782b6102b5e82b,0x6cc1e6b42b0b02b,0x78dd9761d770420,0xb02c078200b02c,0xe41136cc8045e4,0x79de679400044e3,0x6c007a400045e8,0x6c113d0f304509,0x453b0452604514,0xe550074110741d,0x6c190e5eb7a819,0x6c395715b0e574,0xe59d0e5890e57b,0x741d0e43907439,0x7b5ec6d01b0741d,0x7c01d7bdee7501b,0x75e306dc206c1d,0x7c01d0741d0741d,0x741d0741d7c41d,0x3f8207cdf200014,0x7d5f40645d00014,0x741d0645d5a420,0x81f77d9e00801d,0x75f0075f97e1c9,0x3905d050dc32414,0x45915050f508014,0x74144f01449c14,0x1755d0805d07414,0x6785d6285d5f57c,0x81ba0745d0745d,0x741d7c01d081da,0x741d0741d0741d,0x17815374ca0541d,0x5517054ff054e5,0x55fd7f1fb7e800,0x5532078007f800,0x541e054154a015,0x1796a1781d0541d,0x17a007fc191797e,0x1798b1799507819,0x781d1781d1781e,0x7a0480e02805b4,0x741e76dc3079e0,0x741d0741d075f1,0x741d8141d0741d,0x8141d0741d0741d,0x4ac2f81e0600018,0x826080644400018,0x7502f064446382f,0x8360c7242f82e0a,0x76050741d0741d,0x39844060de32c18,0x60184601840018,0x74184f4180602f,0x5ac445441d0601d,0x67c440bc445fc44,0x74441101d11044,0x741d7902f0bdbb,0x741d8141d0741d,0x1d0741d]) n51_cfg n51_l6 n51_len6 rfl (by decide +kernel)
def n51_d7 : List (List Nat) := (n51_d7_0 ++ n51_d7_1)
theorem n51_l7 : LevelN true n51_T 7 n51_d7 := (LevelN_append n51_l7_0 n51_l7_1)
def n51_x7 := toC16 n51_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_len7 : 21 = n51_d7.length := by decide +kernel
def n51_d8_0 : List (List Nat) := [[w154,w197,w269,w326,w368]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_l8_0 : LevelN true n51_T 8 n51_d8_0 :=
  levelStep_fast (nl := 21) (nx := n51_x7) (hintWords 256 8 [0xae00ad1900acab00,0x1d00b100b000af00,0xb519b419b319b200,0xb9b8b7191d19b619,0x1dbebd1d1dbcbbba,0xbf1d]) n51_cfg n51_l7 n51_len7 rfl (by decide +kernel)
def n51_d8 : List (List Nat) := n51_d8_0
theorem n51_l8 : LevelN true n51_T 8 n51_d8 := n51_l8_0
def n51_x8 := toC16 n51_d8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_len8 : 1 = n51_d8.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_L : LowN true n51_R n51_T 9 :=
  lowSearch n51_B n51_l8 (by decide +kernel)

def n61_T : Nat := 0x100e00ee5f4effee
def n61_R : List Nat := [0,1,2,3,4,5]
def n61_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,17,21),(3,0,8),(4,5,21),(5,8,40)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_B : baseOK n61_T n61_R n61_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_s0 : SliceProp true n61_R n61_T (0xf0f0f0f0f0f0f0f0,9,[0,1,3,4,5],false) :=
  mkSlice (w := 4) n61_B n51_B n51_L (by decide +kernel)
def n61_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0,9,[0,1,3,4,5],false)]
theorem n61_Z_ok : ∀ s ∈ n61_Z, SliceProp true n61_R n61_T s := by
  simp only [n61_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n61_s0
def n61_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,1)]),(0,[(3,0,1)]),(0,[(1,0,2)]),(0,[(2,0,2)]),(0,[(3,0,2)]),(0,[(1,0,4)]),(0,[(3,0,4)]),(0,[(1,1,2)]),(0,[(2,1,2)]),(0,[(3,1,2)]),(0,[(1,2,4)]),(0,[(2,2,4)]),(0,[(0,0,1)]),(0,[(2,0,1)]),(0,[(0,0,2)]),(0,[(0,0,3)]),(0,[(1,0,3)]),(0,[(2,0,3)]),(0,[(3,0,3)]),(0,[(0,0,4)]),(0,[(2,0,4)]),(0,[(0,1,2)]),(0,[(0,1,3)]),(0,[(1,1,3)]),(0,[(2,1,3)]),(0,[(3,1,3)]),(0,[(0,1,4)]),(0,[(1,1,4)]),(0,[(2,1,4)]),(0,[(3,1,4)]),(0,[(0,2,3)]),(0,[(1,2,3)]),(0,[(2,2,3)]),(0,[(3,2,3)]),(0,[(0,2,4)]),(0,[(3,2,4)]),(0,[(0,3,4)]),(0,[(1,3,4)]),(0,[(2,3,4)]),(0,[(3,3,4)])]
def n61_t : Tabs := (n61_C.map (mkCut true n61_Z),[],[],[1,2,5,8,12,13,15,17,22,24,25,37,38,49,50,60],[0,4,16,20,21,23,29,31,32,36,40,41,42,43,44,54])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_tp : TabsP true n61_R n61_T n61_t :=
  mkTabsP (cutsGood n61_Z_ok (by decide +kernel)) (by decide +kernel)
def n61_PM : List Nat := [2,4,32,0x100,0x1000,0x2000,0x8000,0x20000,0x400000,0x1000000,0x2000000,0x2000000000,0x4000000000,0x2000000000000,0x4000000000000,0x1000000000000000]
def n61_QM : List Nat := [1,16,0x10000,0x100000,0x200000,0x800000,0x20000000,0x80000000,0x100000000,0x1000000000,0x10000000000,0x20000000000,0x40000000000,0x80000000000,0x100000000000,0x40000000000000]
def n61_C16 := toC16 n61_t.cuts
def n61_K16 := toC16 (n61_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_cfg : DagCfg true n61_R n61_T n61_E n61_t 41 41 65535 16 16 65536 0x1000100010001000100010001000100010001000100010001000100010001 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n61_PM n61_QM n61_C16 n61_K16 := mkDagCfg n61_B n61_tp (by decide +kernel)
def n61_d9_0 : List (List Nat) := [[w154,w197,w269,w326,w368,w372]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_l9_0 : LevelN true n61_T 9 n61_d9_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 64 10 [0x8238104d,0x4501451040c30cf,0x1c75461944d2,0x28a249208216000,0x79d71b699617,0,0x8e28607c0000000,0x289e696430c2cb]) n61_cfg (LevelN_nil true n61_T 8) rfl rfl (by decide +kernel)
def n61_d9 : List (List Nat) := n61_d9_0
theorem n61_l9 : LevelN true n61_T 9 n61_d9 := n61_l9_0
def n61_x9 := toC16 n61_d9
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_len9 : 1 = n61_d9.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_L : LowN true n61_R n61_T 10 :=
  lowSearch n61_B n61_l9 (by decide +kernel)


def raw : Nat := 17289880895627526161
def wit : Circuit := ⟨[⟨.and, [4, 2]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [0, 5]⟩, ⟨.and, [6, 8]⟩, ⟨.and, [9, 7]⟩, ⟨.not, [6]⟩, ⟨.and, [3, 5]⟩, ⟨.or, [3, 7]⟩, ⟨.not, [13]⟩, ⟨.and, [12, 11]⟩, ⟨.or, [15, 10]⟩, ⟨.or, [14, 16]⟩], 17⟩
theorem legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) 12 :=
  ⟨wit, legal, by decide, witOK_sound legal (by decide +kernel)⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) t) : 12 ≤ t := by
  by_contra! hlt
  exact tooSmall_two_not (T := raw) (Tp := n61_T) (V := 12) (p0 := 0) (p1 := 8) (p2 := 40) (p3 := 60)
    (by decide +kernel) (by decide +kernel) n61_B n61_L h hlt

end PEqualNP.Outside.V_meta_127600__k12

theorem PEqualNP.Outside.V_meta_127600__k12 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17289880895627526161 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17289880895627526161 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127600__k12.upper, PEqualNP.Outside.V_meta_127600__k12.lower⟩
