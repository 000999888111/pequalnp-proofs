import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127163__k12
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

def w0 : Nat := 0xaa000000aa00

def w1 : Nat := 0xaaaa0000aaaa

def w2 : Nat := 0xbaaa0000baaa

def w3 : Nat := 0xbbaa0000bbaa

def w4 : Nat := 0xcccc0000cccc

def w5 : Nat := 0xf0000000f000

def w6 : Nat := 0xf0f00000f0f0

def w7 : Nat := 0xfaaa0000faaa

def w8 : Nat := 0xff000000ff00

def w9 : Nat := 0xaa22aa00aa22aa

def w10 : Nat := 0xaa88aa00aa88aa

def w11 : Nat := 0xaaa0aa00aaa0aa

def w12 : Nat := 0x700070007000700

def w13 : Nat := 0xa0a0a0a0a0a0a0a

def w14 : Nat := 0xa0a2a2a0a0a2a2a

def w15 : Nat := 0xa0a8a8a0a0a8a8a

def w16 : Nat := 0xa0aaa0a0a0aaa0a

def w17 : Nat := 0xaaa0aaa0aaa0aaa

def w18 : Nat := 0xc0c0c0c0c0c0c0c

def w19 : Nat := 0xccc0ccc0ccc0ccc

def w20 : Nat := 0xe0e0e0e0e0e0e0e

def w21 : Nat := 0xeee0eee0eee0eee

def w22 : Nat := 0xf000f000f000f00

def w23 : Nat := 0xf003f000f003f00

def w24 : Nat := 0xf005f000f005f00

def w25 : Nat := 0xf00af000f00af00

def w26 : Nat := 0xf00cf000f00cf00

def w27 : Nat := 0xfff0aaa0fff0aaa

def w28 : Nat := 0xfff0ccc0fff0ccc

def w29 : Nat := 0x1050105010501050

def w30 : Nat := 0x1f001f001f001f00

def w31 : Nat := 0x20a020a020a020a0

def w32 : Nat := 0x20aa20aa20aa20aa

def w33 : Nat := 0x2200220022002200

def w34 : Nat := 0x2222222222222222

def w35 : Nat := 0x2222f2f22222f2f2

def w36 : Nat := 0x2222ff222222ff22

def w37 : Nat := 0x22aa22aa22aa22aa

def w38 : Nat := 0x22aa32fa22aa32fa

def w39 : Nat := 0x2a002a002a002a00

def w40 : Nat := 0x2a0a2a0a2a0a2a0a

def w41 : Nat := 0x2a2a2a2a2a2a2a2a

def w42 : Nat := 0x2aaa2aaa2aaa2aaa

def w43 : Nat := 0x2f002f002f002f00

def w44 : Nat := 0x3000300030003000

def w45 : Nat := 0x3000705030007050

def w46 : Nat := 0x3030303030303030

def w47 : Nat := 0x3030baba3030baba

def w48 : Nat := 0x3030ff303030ff30

def w49 : Nat := 0x30f030f030f030f0

def w50 : Nat := 0x30ff000030ff0000

def w51 : Nat := 0x3200320032003200

def w52 : Nat := 0x3222322232223222

def w53 : Nat := 0x3300330033003300

def w54 : Nat := 0x3300bbaa3300bbaa

def w55 : Nat := 0x3300f3f03300f3f0

def w56 : Nat := 0x33ff000033ff0000

def w57 : Nat := 0x33ff22aa33ff22aa

def w58 : Nat := 0x3f003f003f003f00

def w59 : Nat := 0x3f3f2a2a3f3f2a2a

def w60 : Nat := 0x4050405040504050

def w61 : Nat := 0x4444444444444444

def w62 : Nat := 0x4444f4f44444f4f4

def w63 : Nat := 0x4444ff444444ff44

def w64 : Nat := 0x44cc44cc44cc44cc

def w65 : Nat := 0x4c4c4c4c4c4c4c4c

def w66 : Nat := 0x4f004f004f004f00

def w67 : Nat := 0x5000500050005000

def w68 : Nat := 0x5050505050505050

def w69 : Nat := 0x5050707050507070

def w70 : Nat := 0x505070f0505070f0

def w71 : Nat := 0x5050dcdc5050dcdc

def w72 : Nat := 0x5050f0505050f050

def w73 : Nat := 0x5050ff505050ff50

def w74 : Nat := 0x50aa50aa50aa50aa

def w75 : Nat := 0x50f050f050f050f0

def w76 : Nat := 0x5444544454445444

def w77 : Nat := 0x5500550055005500

def w78 : Nat := 0x5500770055007700

def w79 : Nat := 0x5500dd005500dd00

def w80 : Nat := 0x5500ddcc5500ddcc

def w81 : Nat := 0x5500f5005500f500

def w82 : Nat := 0x5500f5f05500f5f0

def w83 : Nat := 0x5555110055551100

def w84 : Nat := 0x5555440055554400

def w85 : Nat := 0x5555444455554444

def w86 : Nat := 0x5555500055555000

def w87 : Nat := 0x55ff44cc55ff44cc

def w88 : Nat := 0x5aaa5aaa5aaa5aaa

def w89 : Nat := 0x5f005f005f005f00

def w90 : Nat := 0x5f5f4c4c5f5f4c4c

def w91 : Nat := 0x6600660066006600

def w92 : Nat := 0x6666666666666666

def w93 : Nat := 0x66cc66cc66cc66cc

def w94 : Nat := 0x7000700070007000

def w95 : Nat := 0x7030703070307030

def w96 : Nat := 0x7050705070507050

def w97 : Nat := 0x7070707070707070

def w98 : Nat := 0x70f070f070f070f0

def w99 : Nat := 0x70ff000070ff0000

def w100 : Nat := 0x7350735073507350

def w101 : Nat := 0x7500750075007500

def w102 : Nat := 0x7530753075307530

def w103 : Nat := 0x7700770077007700

def w104 : Nat := 0x80a080a080a080a0

def w105 : Nat := 0x80aa80aa80aa80aa

def w106 : Nat := 0x8800880088008800

def w107 : Nat := 0x8888888888888888

def w108 : Nat := 0x8888f8f88888f8f8

def w109 : Nat := 0x8888ff888888ff88

def w110 : Nat := 0x88aa88aa88aa88aa

def w111 : Nat := 0x88aac8fa88aac8fa

def w112 : Nat := 0x88cc88cc88cc88cc

def w113 : Nat := 0x8a008a008a008a00

def w114 : Nat := 0x8a0a8a0a8a0a8a0a

def w115 : Nat := 0x8a8a8a8a8a8a8a8a

def w116 : Nat := 0x8aaa8aaa8aaa8aaa

def w117 : Nat := 0x8c8c8c8c8c8c8c8c

def w118 : Nat := 0x8f008f008f008f00

def w119 : Nat := 0x8f888f888f888f88

def w120 : Nat := 0x9900990099009900

def w121 : Nat := 0xa000a000a000a000

def w122 : Nat := 0xa0a0a0a0a0a0a0a0

def w123 : Nat := 0xa0a0ececa0a0ecec

def w124 : Nat := 0xa0a0ffa0a0a0ffa0

def w125 : Nat := 0xa0f0a0f0a0f0a0f0

def w126 : Nat := 0xa222a222a222a222

def w127 : Nat := 0xa888a888a888a888

def w128 : Nat := 0xa8a8a8a8a8a8a8a8

def w129 : Nat := 0xaa000a00aa000a00

def w130 : Nat := 0xaa002200aa002200

def w131 : Nat := 0xaa008800aa008800

def w132 : Nat := 0xaa00aa00aa00aa00

def w133 : Nat := 0xaa00bb00aa00bb00

def w134 : Nat := 0xaa00ee00aa00ee00

def w135 : Nat := 0xaa00eeccaa00eecc

def w136 : Nat := 0xaa00fa00aa00fa00

def w137 : Nat := 0xaa00faf0aa00faf0

def w138 : Nat := 0xaaaa00aaaaaa00aa

def w139 : Nat := 0xaaaa0a0aaaaa0a0a

def w140 : Nat := 0xaaaa0aaaaaaa0aaa

def w141 : Nat := 0xaaaa2200aaaa2200

def w142 : Nat := 0xaaaa2222aaaa2222

def w143 : Nat := 0xaaaa8800aaaa8800

def w144 : Nat := 0xaaaa8888aaaa8888

def w145 : Nat := 0xaaaaa000aaaaa000

def w146 : Nat := 0xaaaaaaaaaaaaaaaa

def w147 : Nat := 0xaaaaeeeeaaaaeeee

def w148 : Nat := 0xaaaafaaaaaaafaaa

def w149 : Nat := 0xaaaafafaaaaafafa

def w150 : Nat := 0xaaaaffaaaaaaffaa

def w151 : Nat := 0xaaff88ccaaff88cc

def w152 : Nat := 0xaeaeaeaeaeaeaeae

def w153 : Nat := 0xaeeeaeeeaeeeaeee

def w154 : Nat := 0xaf008f00af008f00

def w155 : Nat := 0xaf00af00af00af00

def w156 : Nat := 0xafaa8f88afaa8f88

def w157 : Nat := 0xafaf8c8cafaf8c8c

def w158 : Nat := 0xb0a0b0a0b0a0b0a0

def w159 : Nat := 0xb0b0b0b0b0b0b0b0

def w160 : Nat := 0xb3a0b3a0b3a0b3a0

def w161 : Nat := 0xba00ba00ba00ba00

def w162 : Nat := 0xba30ba30ba30ba30

def w163 : Nat := 0xbaaa0000baaa0000

def w164 : Nat := 0xbaaabaaabaaabaaa

def w165 : Nat := 0xbabababababababa

def w166 : Nat := 0xbafabafabafabafa

def w167 : Nat := 0xbb00bb00bb00bb00

def w168 : Nat := 0xbbaa0000bbaa0000

def w169 : Nat := 0xbbaabbaabbaabbaa

def w170 : Nat := 0xc000c000c000c000

def w171 : Nat := 0xc0c0c0c0c0c0c0c0

def w172 : Nat := 0xc0c0eaeac0c0eaea

def w173 : Nat := 0xc0c0ffc0c0c0ffc0

def w174 : Nat := 0xc0f0c0f0c0f0c0f0

def w175 : Nat := 0xc800c800c800c800

def w176 : Nat := 0xc888c888c888c888

def w177 : Nat := 0xc8c8c8c8c8c8c8c8

def w178 : Nat := 0xcc00cc00cc00cc00

def w179 : Nat := 0xcc00eeaacc00eeaa

def w180 : Nat := 0xcc00fcf0cc00fcf0

def w181 : Nat := 0xcccccccccccccccc

def w182 : Nat := 0xccff88aaccff88aa

def w183 : Nat := 0xcececececececece

def w184 : Nat := 0xcf00cf00cf00cf00

def w185 : Nat := 0xcfcf8a8acfcf8a8a

def w186 : Nat := 0xd050d050d050d050

def w187 : Nat := 0xd0d0d0d0d0d0d0d0

def w188 : Nat := 0xd500d500d500d500

def w189 : Nat := 0xd5c0d5c0d5c0d5c0

def w190 : Nat := 0xdc50dc50dc50dc50

def w191 : Nat := 0xdcdcdcdcdcdcdcdc

def w192 : Nat := 0xdd00dd00dd00dd00

def w193 : Nat := 0xddccddccddccddcc

def w194 : Nat := 0xe0a0e0a0e0a0e0a0

def w195 : Nat := 0xe0e0e0e0e0e0e0e0

def w196 : Nat := 0xea00ea00ea00ea00

def w197 : Nat := 0xeaaaeaaaeaaaeaaa

def w198 : Nat := 0xeac0eac0eac0eac0

def w199 : Nat := 0xeaeaeaeaeaeaeaea

def w200 : Nat := 0xeafaeafaeafaeafa

def w201 : Nat := 0xeca0eca0eca0eca0

def w202 : Nat := 0xecececececececec

def w203 : Nat := 0xee00ee00ee00ee00

def w204 : Nat := 0xeeaaeeaaeeaaeeaa

def w205 : Nat := 0xeecceecceecceecc

def w206 : Nat := 0xeeee00eeeeee00ee

def w207 : Nat := 0xeeee0e0eeeee0e0e

def w208 : Nat := 0xeeeeeeeeeeeeeeee

def w209 : Nat := 0xf000f000f000f000

def w210 : Nat := 0xf000faaaf000faaa

def w211 : Nat := 0xf000fcccf000fccc

def w212 : Nat := 0xf0f000f0f0f000f0

def w213 : Nat := 0xf0f03000f0f03000

def w214 : Nat := 0xf0f03030f0f03030

def w215 : Nat := 0xf0f05050f0f05050

def w216 : Nat := 0xf0f0a0a0f0f0a0a0

def w217 : Nat := 0xf0f0c000f0f0c000

def w218 : Nat := 0xf0f0c0c0f0f0c0c0

def w219 : Nat := 0xf0f0f0f0f0f0f0f0

def w220 : Nat := 0xf222f222f222f222

def w221 : Nat := 0xf444f444f444f444

def w222 : Nat := 0xf800f800f800f800

def w223 : Nat := 0xf888f888f888f888

def w224 : Nat := 0xf8f8f8f8f8f8f8f8

def w225 : Nat := 0xf8faf8faf8faf8fa

def w226 : Nat := 0xfa00fa00fa00fa00

def w227 : Nat := 0xfaaa0000faaa0000

def w228 : Nat := 0xfaaaf888faaaf888

def w229 : Nat := 0xfaaafaaafaaafaaa

def w230 : Nat := 0xfafaf0fafafaf0fa

def w231 : Nat := 0xfafaf8f8fafaf8f8

def w232 : Nat := 0xfcccfcccfcccfccc

def w233 : Nat := 0xfcfcfcfcfcfcfcfc

def w234 : Nat := 0xff000f00ff000f00

def w235 : Nat := 0xff003300ff003300

def w236 : Nat := 0xff005500ff005500

def w237 : Nat := 0xff00aa00ff00aa00

def w238 : Nat := 0xff00cc00ff00cc00

def w239 : Nat := 0xff00ff00ff00ff00

def w240 : Nat := 0xffff0000ffff0000

def w241 : Nat := 0xffff3300ffff3300

def w242 : Nat := 0xffff4444ffff4444

def w243 : Nat := 0xffff5050ffff5050

def w244 : Nat := 0xffff5500ffff5500

def w245 : Nat := 0xffff7070ffff7070

def w246 : Nat := 0xffff8800ffff8800

def w247 : Nat := 0xffff8f00ffff8f00

def w248 : Nat := 0xffffa0a0ffffa0a0

def w249 : Nat := 0xffffaa00ffffaa00

def w250 : Nat := 0xffffaaaaffffaaaa

def w251 : Nat := 0xffffc000ffffc000

def w252 : Nat := 0xffffcc00ffffcc00

def w253 : Nat := 0xffffccccffffcccc

def w254 : Nat := 0xffffcf00ffffcf00

def w255 : Nat := 0xfffff000fffff000

def w256 : Nat := 0xffffffff00000000

def n0_T : Nat := 0x8888888888888888
def n0_R : List Nat := [0,1]
def n0_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_B : baseOK n0_T n0_R n0_E = true := by decide +kernel
theorem n0_L : LowN true n0_R n0_T 1 := lowCount n0_B (by decide)

def n14_T : Nat := 0xe2e2e2e2e2e2e2e2
def n14_R : List Nat := [0,1,2]
def n14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,2,6)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_B : baseOK n14_T n14_R n14_E = true := by decide +kernel
def n14_Z : List SliceD := []
theorem n14_Z_ok : ∀ s ∈ n14_Z, SliceProp true n14_R n14_T s := by simp [n14_Z]
def n14_C : List (Nat × List (Nat × Nat × Nat)) := []
def n14_t : Tabs := (n14_C.map (mkCut true n14_Z),[],[],[1,5,6,7],[0,2,3,4])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_tp : TabsP true n14_R n14_T n14_t :=
  mkTabsP (cutsGood n14_Z_ok (by decide +kernel)) (by decide +kernel)
def n14_PM : List Nat := [2,32,64,0x80]
def n14_QM : List Nat := [1,4,8,16]
def n14_C16 := toC16 n14_t.cuts
def n14_K16 := toC16 (n14_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_cfg : DagCfg true n14_R n14_T n14_E n14_t 0 0 15 4 4 16 0x1111 0xffff n14_PM n14_QM n14_C16 n14_K16 := mkDagCfg n14_B n14_tp (by decide +kernel)
def n14_d2_0 : List (List Nat) := [[w146,w181,w219]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_l2_0 : LevelN true n14_T 2 n14_d2_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n14_cfg (LevelN_nil true n14_T 1) rfl rfl (by decide +kernel)
def n14_d2 : List (List Nat) := n14_d2_0
theorem n14_l2 : LevelN true n14_T 2 n14_d2 := n14_l2_0
def n14_x2 := toC16 n14_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_len2 : 1 = n14_d2.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_L : LowN true n14_R n14_T 3 :=
  lowSearch n14_B n14_l2 (by decide +kernel)

def n17_T : Nat := 0xea20ea20ea20ea20
def n17_R : List Nat := [0,1,2,3]
def n17_E : List (Nat × Nat × Nat) := [(0,4,5),(1,5,7),(2,1,5),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_B : baseOK n17_T n17_R n17_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_s0 : SliceProp true n17_R n17_T (0xf0f0,3,[0,1,3],false) :=
  mkSlice (w := 4) n17_B n14_B n14_L (by decide +kernel)
def n17_Z : List SliceD := [(0xf0f0,3,[0,1,3],false)]
theorem n17_Z_ok : ∀ s ∈ n17_Z, SliceProp true n17_R n17_T s := by
  simp only [n17_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n17_s0
def n17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n17_t : Tabs := (n17_C.map (mkCut true n17_Z),[],[],[5,9,11,13,14,15],[0,1,2,3,4,6,7,8,10,12])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_tp : TabsP true n17_R n17_T n17_t :=
  mkTabsP (cutsGood n17_Z_ok (by decide +kernel)) (by decide +kernel)
def n17_PM : List Nat := [32,0x200,0x800,0x2000,0x4000,0x8000]
def n17_QM : List Nat := [1,2,4,8,16,64,0x80,0x100,0x400,0x1000]
def n17_C16 := toC16 n17_t.cuts
def n17_K16 := toC16 (n17_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_cfg : DagCfg true n17_R n17_T n17_E n17_t 1 1 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n17_PM n17_QM n17_C16 n17_K16 := mkDagCfg n17_B n17_tp (by decide +kernel)
def n17_d4_0 : List (List Nat) := [[w146,w181,w219,w239]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_l4_0 : LevelN true n17_T 4 n17_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 [0]) n17_cfg (LevelN_nil true n17_T 3) rfl rfl (by decide +kernel)
def n17_d4 : List (List Nat) := n17_d4_0
theorem n17_l4 : LevelN true n17_T 4 n17_d4 := n17_l4_0
def n17_x4 := toC16 n17_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_len4 : 1 = n17_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_L : LowN true n17_R n17_T 5 :=
  lowSearch n17_B n17_l4 (by decide +kernel)

def n25_T : Nat := 0x7474747474747474
def n25_R : List Nat := [0,1,2]
def n25_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_B : baseOK n25_T n25_R n25_E = true := by decide +kernel
def n25_Z : List SliceD := []
theorem n25_Z_ok : ∀ s ∈ n25_Z, SliceProp true n25_R n25_T s := by simp [n25_Z]
def n25_C : List (Nat × List (Nat × Nat × Nat)) := []
def n25_t : Tabs := (n25_C.map (mkCut true n25_Z),[],[],[2,4,5,6],[0,1,3,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_tp : TabsP true n25_R n25_T n25_t :=
  mkTabsP (cutsGood n25_Z_ok (by decide +kernel)) (by decide +kernel)
def n25_PM : List Nat := [4,16,32,64]
def n25_QM : List Nat := [1,2,8,0x80]
def n25_C16 := toC16 n25_t.cuts
def n25_K16 := toC16 (n25_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_cfg : DagCfg true n25_R n25_T n25_E n25_t 0 0 15 4 4 16 0x1111 0xffff n25_PM n25_QM n25_C16 n25_K16 := mkDagCfg n25_B n25_tp (by decide +kernel)
def n25_d2_0 : List (List Nat) := [[w146,w181,w219]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_l2_0 : LevelN true n25_T 2 n25_d2_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n25_cfg (LevelN_nil true n25_T 1) rfl rfl (by decide +kernel)
def n25_d2 : List (List Nat) := n25_d2_0
theorem n25_l2 : LevelN true n25_T 2 n25_d2 := n25_l2_0
def n25_x2 := toC16 n25_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_len2 : 1 = n25_d2.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_L : LowN true n25_R n25_T 3 :=
  lowSearch n25_B n25_l2 (by decide +kernel)

def n29_T : Nat := 0x5f105f105f105f10
def n29_R : List Nat := [0,1,2,3]
def n29_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,0,4),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_B : baseOK n29_T n29_R n29_E = true := by decide +kernel
def n29_Z : List SliceD := []
theorem n29_Z_ok : ∀ s ∈ n29_Z, SliceProp true n29_R n29_T s := by simp [n29_Z]
def n29_C : List (Nat × List (Nat × Nat × Nat)) := []
def n29_t : Tabs := (n29_C.map (mkCut true n29_Z),[],[],[4,8,9,10,11,12,14],[0,1,2,3,5,6,7,13,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_tp : TabsP true n29_R n29_T n29_t :=
  mkTabsP (cutsGood n29_Z_ok (by decide +kernel)) (by decide +kernel)
def n29_PM : List Nat := [16,0x100,0x200,0x400,0x800,0x1000,0x4000]
def n29_QM : List Nat := [1,2,4,8,32,64,0x80,0x2000,0x8000]
def n29_C16 := toC16 n29_t.cuts
def n29_K16 := toC16 (n29_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_cfg : DagCfg true n29_R n29_T n29_E n29_t 0 0 511 7 9 512 0x40201008040201 0x7fffffffffffffff n29_PM n29_QM n29_C16 n29_K16 := mkDagCfg n29_B n29_tp (by decide +kernel)
def n29_d3_0 : List (List Nat) := [[w146,w181,w219,w239]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l3_0 : LevelN true n29_T 3 n29_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n29_cfg (LevelN_nil true n29_T 2) rfl rfl (by decide +kernel)
def n29_d3 : List (List Nat) := n29_d3_0
theorem n29_l3 : LevelN true n29_T 3 n29_d3 := n29_l3_0
def n29_x3 := toC16 n29_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_len3 : 1 = n29_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_L : LowN true n29_R n29_T 4 :=
  lowSearch n29_B n29_l3 (by decide +kernel)

def n31_T : Nat := 0x6464646464646464
def n31_R : List Nat := [0,1,2]
def n31_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_B : baseOK n31_T n31_R n31_E = true := by decide +kernel
def n31_Z : List SliceD := []
theorem n31_Z_ok : ∀ s ∈ n31_Z, SliceProp true n31_R n31_T s := by simp [n31_Z]
def n31_C : List (Nat × List (Nat × Nat × Nat)) := []
def n31_t : Tabs := (n31_C.map (mkCut true n31_Z),[],[[]],[2,5,6],[0,1,3,4,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_tp : TabsP true n31_R n31_T n31_t :=
  mkTabsP (cutsGood n31_Z_ok (by decide +kernel)) (by decide +kernel)
def n31_PM : List Nat := [4,32,64]
def n31_QM : List Nat := [1,2,8,16,0x80]
def n31_C16 := toC16 n31_t.cuts
def n31_K16 := toC16 (n31_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_cfg : DagCfg true n31_R n31_T n31_E n31_t 0 0 31 3 5 32 0x421 0x7fff n31_PM n31_QM n31_C16 n31_K16 := mkDagCfg n31_B n31_tp (by decide +kernel)
def n31_d1_0 : List (List Nat) := [[w146,w183],[w128,w181]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_l1_0 : LevelN true n31_T 1 n31_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n31_cfg (LevelN_nil true n31_T 0) rfl rfl (by decide +kernel)
def n31_d1 : List (List Nat) := n31_d1_0
theorem n31_l1 : LevelN true n31_T 1 n31_d1 := n31_l1_0
def n31_x1 := toC16 n31_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_len1 : 2 = n31_d1.length := by decide +kernel
def n31_d2_0 : List (List Nat) := [[w122,w146,w181],[w13,w146,w181],[w146,w181,w233],[w46,w146,w181]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_l2_0 : LevelN true n31_T 2 n31_d2_0 :=
  levelStep_fast (nl := 2) (nx := n31_x1) (hintWords 2 64 [2]) n31_cfg n31_l1 n31_len1 rfl (by decide +kernel)
def n31_d2 : List (List Nat) := n31_d2_0
theorem n31_l2 : LevelN true n31_T 2 n31_d2 := n31_l2_0
def n31_x2 := toC16 n31_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_len2 : 4 = n31_d2.length := by decide +kernel
def n31_d3_0 : List (List Nat) := [[w146,w181,w219]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_l3_0 : LevelN true n31_T 3 n31_d3_0 :=
  levelStep_fast (nl := 4) (nx := n31_x2) (hintWords 4 32 [0xe4]) n31_cfg n31_l2 n31_len2 rfl (by decide +kernel)
def n31_d3 : List (List Nat) := n31_d3_0
theorem n31_l3 : LevelN true n31_T 3 n31_d3 := n31_l3_0
def n31_x3 := toC16 n31_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_len3 : 1 = n31_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_L : LowN true n31_R n31_T 4 :=
  lowSearch n31_B n31_l3 (by decide +kernel)

def n33_T : Nat := 0x4a4a4a4a4a4a4a4a
def n33_R : List Nat := [0,1,2]
def n33_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_B : baseOK n33_T n33_R n33_E = true := by decide +kernel
def n33_Z : List SliceD := []
theorem n33_Z_ok : ∀ s ∈ n33_Z, SliceProp true n33_R n33_T s := by simp [n33_Z]
def n33_C : List (Nat × List (Nat × Nat × Nat)) := []
def n33_t : Tabs := (n33_C.map (mkCut true n33_Z),[],[[]],[1,3,6],[0,2,4,5,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_tp : TabsP true n33_R n33_T n33_t :=
  mkTabsP (cutsGood n33_Z_ok (by decide +kernel)) (by decide +kernel)
def n33_PM : List Nat := [2,8,64]
def n33_QM : List Nat := [1,4,16,32,0x80]
def n33_C16 := toC16 n33_t.cuts
def n33_K16 := toC16 (n33_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_cfg : DagCfg true n33_R n33_T n33_E n33_t 0 0 31 3 5 32 0x421 0x7fff n33_PM n33_QM n33_C16 n33_K16 := mkDagCfg n33_B n33_tp (by decide +kernel)
def n33_d1_0 : List (List Nat) := [[w146,w195],[w165,w219]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_l1_0 : LevelN true n33_T 1 n33_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n33_cfg (LevelN_nil true n33_T 0) rfl rfl (by decide +kernel)
def n33_d1 : List (List Nat) := n33_d1_0
theorem n33_l1 : LevelN true n33_T 1 n33_d1 := n33_l1_0
def n33_x1 := toC16 n33_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_len1 : 2 = n33_d1.length := by decide +kernel
def n33_d2_0 : List (List Nat) := [[w146,w208,w219],[w61,w146,w219],[w146,w171,w219],[w46,w146,w219]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_l2_0 : LevelN true n33_T 2 n33_d2_0 :=
  levelStep_fast (nl := 2) (nx := n33_x1) (hintWords 2 64 [2]) n33_cfg n33_l1 n33_len1 rfl (by decide +kernel)
def n33_d2 : List (List Nat) := n33_d2_0
theorem n33_l2 : LevelN true n33_T 2 n33_d2 := n33_l2_0
def n33_x2 := toC16 n33_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_len2 : 4 = n33_d2.length := by decide +kernel
def n33_d3_0 : List (List Nat) := [[w146,w181,w219]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_l3_0 : LevelN true n33_T 3 n33_d3_0 :=
  levelStep_fast (nl := 4) (nx := n33_x2) (hintWords 4 32 [0xe4]) n33_cfg n33_l2 n33_len2 rfl (by decide +kernel)
def n33_d3 : List (List Nat) := n33_d3_0
theorem n33_l3 : LevelN true n33_T 3 n33_d3 := n33_l3_0
def n33_x3 := toC16 n33_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_len3 : 1 = n33_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_L : LowN true n33_R n33_T 4 :=
  lowSearch n33_B n33_l3 (by decide +kernel)

def n34_T : Nat := 0x4a404a404a404a40
def n34_R : List Nat := [0,1,2,3]
def n34_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,2,6),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_B : baseOK n34_T n34_R n34_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_s0 : SliceProp true n34_R n34_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n34_B n31_B n31_L (by decide +kernel)
def n34_Z : List SliceD := [(0xcccc,4,[0,2,3],false)]
theorem n34_Z_ok : ∀ s ∈ n34_Z, SliceProp true n34_R n34_T s := by
  simp only [n34_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n34_s0
def n34_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,0,2)]),(0,[(2,0,2)]),(0,[(1,1,2)]),(0,[(3,1,2)])]
def n34_t : Tabs := (n34_C.map (mkCut true n34_Z),[],[],[6,9,11,14],[0,1,2,3,4,5,7,8,10,12,13,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_tp : TabsP true n34_R n34_T n34_t :=
  mkTabsP (cutsGood n34_Z_ok (by decide +kernel)) (by decide +kernel)
def n34_PM : List Nat := [64,0x200,0x800,0x4000]
def n34_QM : List Nat := [1,2,4,8,16,32,0x80,0x100,0x400,0x1000,0x2000,0x8000]
def n34_C16 := toC16 n34_t.cuts
def n34_K16 := toC16 (n34_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_cfg : DagCfg true n34_R n34_T n34_E n34_t 5 5 4095 4 12 4096 0x1001001001 0xffffffffffff n34_PM n34_QM n34_C16 n34_K16 := mkDagCfg n34_B n34_tp (by decide +kernel)
def n34_d4_0 : List (List Nat) := [[w146,w181,w219,w239]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_l4_0 : LevelN true n34_T 4 n34_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x8c0440]) n34_cfg (LevelN_nil true n34_T 3) rfl rfl (by decide +kernel)
def n34_d4 : List (List Nat) := n34_d4_0
theorem n34_l4 : LevelN true n34_T 4 n34_d4 := n34_l4_0
def n34_x4 := toC16 n34_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_len4 : 1 = n34_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_L : LowN true n34_R n34_T 5 :=
  lowSearch n34_B n34_l4 (by decide +kernel)

def n36_T : Nat := 0x2a202a202a202a20
def n36_R : List Nat := [0,1,2,3]
def n36_E : List (Nat × Nat × Nat) := [(0,4,5),(1,5,7),(2,1,5),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_B : baseOK n36_T n36_R n36_E = true := by decide +kernel
def n36_Z : List SliceD := []
theorem n36_Z_ok : ∀ s ∈ n36_Z, SliceProp true n36_R n36_T s := by simp [n36_Z]
def n36_C : List (Nat × List (Nat × Nat × Nat)) := []
def n36_t : Tabs := (n36_C.map (mkCut true n36_Z),[],[],[5,9,11,13],[0,1,2,3,4,6,7,8,10,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_tp : TabsP true n36_R n36_T n36_t :=
  mkTabsP (cutsGood n36_Z_ok (by decide +kernel)) (by decide +kernel)
def n36_PM : List Nat := [32,0x200,0x800,0x2000]
def n36_QM : List Nat := [1,2,4,8,16,64,0x80,0x100,0x400,0x1000,0x4000,0x8000]
def n36_C16 := toC16 n36_t.cuts
def n36_K16 := toC16 (n36_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_cfg : DagCfg true n36_R n36_T n36_E n36_t 0 0 4095 4 12 4096 0x1001001001 0xffffffffffff n36_PM n36_QM n36_C16 n36_K16 := mkDagCfg n36_B n36_tp (by decide +kernel)
def n36_d3_0 : List (List Nat) := [[w146,w181,w219,w239]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l3_0 : LevelN true n36_T 3 n36_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n36_cfg (LevelN_nil true n36_T 2) rfl rfl (by decide +kernel)
def n36_d3 : List (List Nat) := n36_d3_0
theorem n36_l3 : LevelN true n36_T 3 n36_d3 := n36_l3_0
def n36_x3 := toC16 n36_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_len3 : 1 = n36_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_L : LowN true n36_R n36_T 4 :=
  lowSearch n36_B n36_l3 (by decide +kernel)

def n37_T : Nat := 0x7a7a7a7a7a7a7a7a
def n37_R : List Nat := [0,1,2]
def n37_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_B : baseOK n37_T n37_R n37_E = true := by decide +kernel
def n37_Z : List SliceD := []
theorem n37_Z_ok : ∀ s ∈ n37_Z, SliceProp true n37_R n37_T s := by simp [n37_Z]
def n37_C : List (Nat × List (Nat × Nat × Nat)) := []
def n37_t : Tabs := (n37_C.map (mkCut true n37_Z),[],[[],[1,0,1]],[1,3,4,5,6],[0,2,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_tp : TabsP true n37_R n37_T n37_t :=
  mkTabsP (cutsGood n37_Z_ok (by decide +kernel)) (by decide +kernel)
def n37_PM : List Nat := [2,8,16,32,64]
def n37_QM : List Nat := [1,4,0x80]
def n37_C16 := toC16 n37_t.cuts
def n37_K16 := toC16 (n37_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_cfg : DagCfg true n37_R n37_T n37_E n37_t 0 0 7 5 3 8 0x1249 0x7fff n37_PM n37_QM n37_C16 n37_K16 := mkDagCfg n37_B n37_tp (by decide +kernel)
def n37_d1_0 : List (List Nat) := [[w115,w219]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l1_0 : LevelN true n37_T 1 n37_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n37_cfg (LevelN_nil true n37_T 0) rfl rfl (by decide +kernel)
def n37_d1 : List (List Nat) := n37_d1_0
theorem n37_l1 : LevelN true n37_T 1 n37_d1 := n37_l1_0
def n37_x1 := toC16 n37_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_len1 : 1 = n37_d1.length := by decide +kernel
def n37_d2_0 : List (List Nat) := [[w107,w146,w219],[w34,w146,w219]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l2_0 : LevelN true n37_T 2 n37_d2_0 :=
  levelStep_fast (nl := 1) (nx := n37_x1) (hintWords 2 64 [1]) n37_cfg n37_l1 n37_len1 rfl (by decide +kernel)
def n37_d2 : List (List Nat) := n37_d2_0
theorem n37_l2 : LevelN true n37_T 2 n37_d2 := n37_l2_0
def n37_x2 := toC16 n37_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_len2 : 2 = n37_d2.length := by decide +kernel
def n37_d3_0 : List (List Nat) := [[w146,w181,w219]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l3_0 : LevelN true n37_T 3 n37_d3_0 :=
  levelStep_fast (nl := 2) (nx := n37_x2) (hintWords 4 32 [0xe4]) n37_cfg n37_l2 n37_len2 rfl (by decide +kernel)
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

def n38_T : Nat := 0x7a407a407a407a40
def n38_R : List Nat := [0,1,2,3]
def n38_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,2,6),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_B : baseOK n38_T n38_R n38_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_s0 : SliceProp true n38_R n38_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n38_B n31_B n31_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_s1 : SliceProp true n38_R n38_T (0xf0f0,3,[0,1,3],false) :=
  mkSlice (w := 4) n38_B n25_B n25_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_s2 : SliceProp true n38_R n38_T (0xff00,4,[0,1,2],false) :=
  mkSlice (w := 8) n38_B n37_B n37_L (by decide +kernel)
def n38_Z : List SliceD := [(0xcccc,4,[0,2,3],false),(0xf0f0,3,[0,1,3],false),(0xff00,4,[0,1,2],false)]
theorem n38_Z_ok : ∀ s ∈ n38_Z, SliceProp true n38_R n38_T s := by
  simp only [n38_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl
  · exact n38_s0
  · exact n38_s1
  · exact n38_s2
def n38_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(2,[(0,1,2)])]
def n38_t : Tabs := (n38_C.map (mkCut true n38_Z),[],[[]],[6,9,11,12,13,14],[0,1,2,3,4,5,7,8,10,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_tp : TabsP true n38_R n38_T n38_t :=
  mkTabsP (cutsGood n38_Z_ok (by decide +kernel)) (by decide +kernel)
def n38_PM : List Nat := [64,0x200,0x800,0x1000,0x2000,0x4000]
def n38_QM : List Nat := [1,2,4,8,16,32,0x80,0x100,0x400,0x8000]
def n38_C16 := toC16 n38_t.cuts
def n38_K16 := toC16 (n38_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_cfg : DagCfg true n38_R n38_T n38_E n38_t 4 4 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n38_PM n38_QM n38_C16 n38_K16 := mkDagCfg n38_B n38_tp (by decide +kernel)
def n38_d3_0 : List (List Nat) := [[w68,w146,w171,w239],[w58,w146,w171,w219]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_l3_0 : LevelN true n38_T 3 n38_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n38_cfg (LevelN_nil true n38_T 2) rfl rfl (by decide +kernel)
def n38_d3 : List (List Nat) := n38_d3_0
theorem n38_l3 : LevelN true n38_T 3 n38_d3 := n38_l3_0
def n38_x3 := toC16 n38_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_len3 : 2 = n38_d3.length := by decide +kernel
def n38_d4_0 : List (List Nat) := [[w122,w146,w181,w219,w239],[w68,w146,w181,w219,w239],[w146,w171,w219,w239]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_l4_0 : LevelN true n38_T 4 n38_d4_0 :=
  levelStep_fast (nl := 2) (nx := n38_x3) (hintWords 8 21 [0x375810c]) n38_cfg n38_l3 n38_len3 rfl (by decide +kernel)
def n38_d4 : List (List Nat) := n38_d4_0
theorem n38_l4 : LevelN true n38_T 4 n38_d4 := n38_l4_0
def n38_x4 := toC16 n38_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_len4 : 3 = n38_d4.length := by decide +kernel
def n38_d5_0 : List (List Nat) := [[w146,w181,w219,w239]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_l5_0 : LevelN true n38_T 5 n38_d5_0 :=
  levelStep_fast (nl := 3) (nx := n38_x4) (hintWords 8 21 [0x30492a4c000,0x2490]) n38_cfg n38_l4 n38_len4 rfl (by decide +kernel)
def n38_d5 : List (List Nat) := n38_d5_0
theorem n38_l5 : LevelN true n38_T 5 n38_d5 := n38_l5_0
def n38_x5 := toC16 n38_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_len5 : 1 = n38_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_L : LowN true n38_R n38_T 6 :=
  lowSearch n38_B n38_l5 (by decide +kernel)

def n39_T : Nat := 0x4242424242424242
def n39_R : List Nat := [0,1,2]
def n39_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_B : baseOK n39_T n39_R n39_E = true := by decide +kernel
def n39_Z : List SliceD := []
theorem n39_Z_ok : ∀ s ∈ n39_Z, SliceProp true n39_R n39_T s := by simp [n39_Z]
def n39_C : List (Nat × List (Nat × Nat × Nat)) := []
def n39_t : Tabs := (n39_C.map (mkCut true n39_Z),[],[[],[1]],[1,6],[0,2,3,4,5,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_tp : TabsP true n39_R n39_T n39_t :=
  mkTabsP (cutsGood n39_Z_ok (by decide +kernel)) (by decide +kernel)
def n39_PM : List Nat := [2,64]
def n39_QM : List Nat := [1,4,8,16,32,0x80]
def n39_C16 := toC16 n39_t.cuts
def n39_K16 := toC16 (n39_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_cfg : DagCfg true n39_R n39_T n39_E n39_t 0 0 63 2 6 64 65 0xfff n39_PM n39_QM n39_C16 n39_K16 := mkDagCfg n39_B n39_tp (by decide +kernel)
def n39_d2_0 : List (List Nat) := [[w146,w181,w224],[w65,w146,w219],[w146,w177,w219],[w20,w146,w181],[w13,w68,w181],[w146,w171,w233],[w152,w181,w219],[w115,w181,w219]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_l2_0 : LevelN true n39_T 2 n39_d2_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n39_cfg (LevelN_nil true n39_T 1) rfl rfl (by decide +kernel)
def n39_d2 : List (List Nat) := n39_d2_0
theorem n39_l2 : LevelN true n39_T 2 n39_d2 := n39_l2_0
def n39_x2 := toC16 n39_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_len2 : 8 = n39_d2.length := by decide +kernel
def n39_d3_0 : List (List Nat) := [[w107,w146,w181,w219],[w146,w181,w208,w219],[w13,w146,w181,w219],[w61,w146,w181,w219],[w146,w171,w181,w219],[w146,w181,w219,w233],[w18,w146,w181,w219]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_l3_0 : LevelN true n39_T 3 n39_d3_0 :=
  levelStep_fast (nl := 8) (nx := n39_x2) (hintWords 16 16 [0xf655c43a90]) n39_cfg n39_l2 n39_len2 rfl (by decide +kernel)
def n39_d3 : List (List Nat) := n39_d3_0
theorem n39_l3 : LevelN true n39_T 3 n39_d3 := n39_l3_0
def n39_x3 := toC16 n39_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_len3 : 7 = n39_d3.length := by decide +kernel
def n39_d4_0 : List (List Nat) := [[w146,w181,w219]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_l4_0 : LevelN true n39_T 4 n39_d4_0 :=
  levelStep_fast (nl := 7) (nx := n39_x3) (hintWords 16 16 [0xd654a2873910]) n39_cfg n39_l3 n39_len3 rfl (by decide +kernel)
def n39_d4 : List (List Nat) := n39_d4_0
theorem n39_l4 : LevelN true n39_T 4 n39_d4 := n39_l4_0
def n39_x4 := toC16 n39_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_len4 : 1 = n39_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_L : LowN true n39_R n39_T 5 :=
  lowSearch n39_B n39_l4 (by decide +kernel)

def n41_T : Nat := 0x7242724272427242
def n41_R : List Nat := [0,1,2,3]
def n41_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5),(3,4,12)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_B : baseOK n41_T n41_R n41_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_s0 : SliceProp true n41_R n41_T (0xff,5,[0,1,2],false) :=
  mkSlice (w := 0) n41_B n39_B n39_L (by decide +kernel)
def n41_Z : List SliceD := [(0xff,5,[0,1,2],false)]
theorem n41_Z_ok : ∀ s ∈ n41_Z, SliceProp true n41_R n41_T s := by
  simp only [n41_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n41_s0
def n41_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,0,1)]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(3,0,1)]),(0,[(0,0,2)]),(0,[(1,0,2)]),(0,[(2,0,2)]),(0,[(3,0,2)]),(0,[(0,1,2)]),(0,[(1,1,2)]),(0,[(2,1,2)]),(0,[(3,1,2)])]
def n41_t : Tabs := (n41_C.map (mkCut true n41_Z),[],[],[1,6,9,12,13,14],[0,2,3,4,5,7,8,10,11,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_tp : TabsP true n41_R n41_T n41_t :=
  mkTabsP (cutsGood n41_Z_ok (by decide +kernel)) (by decide +kernel)
def n41_PM : List Nat := [2,64,0x200,0x1000,0x2000,0x4000]
def n41_QM : List Nat := [1,4,8,16,32,0x80,0x100,0x400,0x800,0x8000]
def n41_C16 := toC16 n41_t.cuts
def n41_K16 := toC16 (n41_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_cfg : DagCfg true n41_R n41_T n41_E n41_t 13 13 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n41_PM n41_QM n41_C16 n41_K16 := mkDagCfg n41_B n41_tp (by decide +kernel)
def n41_d5_0 : List (List Nat) := [[w146,w181,w219,w239]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l5_0 : LevelN true n41_T 5 n41_d5_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 16 [0xcba9000087654321,0]) n41_cfg (LevelN_nil true n41_T 4) rfl rfl (by decide +kernel)
def n41_d5 : List (List Nat) := n41_d5_0
theorem n41_l5 : LevelN true n41_T 5 n41_d5 := n41_l5_0
def n41_x5 := toC16 n41_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_len5 : 1 = n41_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_L : LowN true n41_R n41_T 6 :=
  lowSearch n41_B n41_l5 (by decide +kernel)

def n42_T : Nat := 0x4200420042004200
def n42_R : List Nat := [0,1,2,3]
def n42_E : List (Nat × Nat × Nat) := [(0,8,9),(1,9,11),(2,9,13),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_B : baseOK n42_T n42_R n42_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_s0 : SliceProp true n42_R n42_T (0xff00,5,[0,1,2],false) :=
  mkSlice (w := 8) n42_B n39_B n39_L (by decide +kernel)
def n42_Z : List SliceD := [(0xff00,5,[0,1,2],false)]
theorem n42_Z_ok : ∀ s ∈ n42_Z, SliceProp true n42_R n42_T s := by
  simp only [n42_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n42_s0
def n42_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,0,1)]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(3,0,1)]),(0,[(0,0,2)]),(0,[(1,0,2)]),(0,[(2,0,2)]),(0,[(3,0,2)]),(0,[(0,1,2)]),(0,[(1,1,2)]),(0,[(2,1,2)]),(0,[(3,1,2)])]
def n42_t : Tabs := (n42_C.map (mkCut true n42_Z),[],[],[9,14],[0,1,2,3,4,5,6,7,8,10,11,12,13,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_tp : TabsP true n42_R n42_T n42_t :=
  mkTabsP (cutsGood n42_Z_ok (by decide +kernel)) (by decide +kernel)
def n42_PM : List Nat := [0x200,0x4000]
def n42_QM : List Nat := [1,2,4,8,16,32,64,0x80,0x100,0x400,0x800,0x1000,0x2000,0x8000]
def n42_C16 := toC16 n42_t.cuts
def n42_K16 := toC16 (n42_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_cfg : DagCfg true n42_R n42_T n42_E n42_t 13 13 16383 2 14 16384 0x4001 0xfffffff n42_PM n42_QM n42_C16 n42_K16 := mkDagCfg n42_B n42_tp (by decide +kernel)
def n42_d5_0 : List (List Nat) := [[w146,w181,w219,w239]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_l5_0 : LevelN true n42_T 5 n42_d5_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 16 [0xa900000087654321,0xcb]) n42_cfg (LevelN_nil true n42_T 4) rfl rfl (by decide +kernel)
def n42_d5 : List (List Nat) := n42_d5_0
theorem n42_l5 : LevelN true n42_T 5 n42_d5 := n42_l5_0
def n42_x5 := toC16 n42_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_len5 : 1 = n42_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_L : LowN true n42_R n42_T 6 :=
  lowSearch n42_B n42_l5 (by decide +kernel)

def n43_T : Nat := 0x72aa72aa72aa72aa
def n43_R : List Nat := [0,1,2,3]
def n43_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,8,12),(3,3,11)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_B : baseOK n43_T n43_R n43_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_s0 : SliceProp true n43_R n43_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n43_B n33_B n33_L (by decide +kernel)
def n43_Z : List SliceD := [(0xcccc,4,[0,2,3],false)]
theorem n43_Z_ok : ∀ s ∈ n43_Z, SliceProp true n43_R n43_T s := by
  simp only [n43_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n43_s0
def n43_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,1)]),(0,[(3,0,1)]),(0,[(0,1,2)]),(0,[(3,1,2)])]
def n43_t : Tabs := (n43_C.map (mkCut true n43_Z),[],[],[1,3,5,7,9,12,13,14],[0,2,4,6,8,10,11,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_tp : TabsP true n43_R n43_T n43_t :=
  mkTabsP (cutsGood n43_Z_ok (by decide +kernel)) (by decide +kernel)
def n43_PM : List Nat := [2,8,32,0x80,0x200,0x1000,0x2000,0x4000]
def n43_QM : List Nat := [1,4,16,64,0x100,0x400,0x800,0x8000]
def n43_C16 := toC16 n43_t.cuts
def n43_K16 := toC16 (n43_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_cfg : DagCfg true n43_R n43_T n43_E n43_t 5 5 255 8 8 256 0x101010101010101 0xffffffffffffffff n43_PM n43_QM n43_C16 n43_K16 := mkDagCfg n43_B n43_tp (by decide +kernel)
def n43_d4_0 : List (List Nat) := [[w146,w181,w219,w239]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_l4_0 : LevelN true n43_T 4 n43_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x8c0440]) n43_cfg (LevelN_nil true n43_T 3) rfl rfl (by decide +kernel)
def n43_d4 : List (List Nat) := n43_d4_0
theorem n43_l4 : LevelN true n43_T 4 n43_d4 := n43_l4_0
def n43_x4 := toC16 n43_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_len4 : 1 = n43_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_L : LowN true n43_R n43_T 5 :=
  lowSearch n43_B n43_l4 (by decide +kernel)

def n44_T : Nat := 0x72aa420072aa4200
def n44_R : List Nat := [0,1,2,3,4]
def n44_E : List (Nat × Nat × Nat) := [(0,8,9),(1,9,11),(2,9,13),(3,1,9),(4,1,17)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_B : baseOK n44_T n44_R n44_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_s0 : SliceProp true n44_R n44_T (0xaaaaaaaa,4,[1,2,3,4],false) :=
  mkSlice (w := 1) n44_B n29_B n29_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_s1 : SliceProp true n44_R n44_T (0x33333333,5,[0,2,3,4],false) :=
  mkSlice (w := 0) n44_B n17_B n17_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_s2 : SliceProp true n44_R n44_T (0xcccccccc,5,[0,2,3,4],false) :=
  mkSlice (w := 2) n44_B n34_B n34_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_s3 : SliceProp true n44_R n44_T (0xf0f0f0f,4,[0,1,3,4],false) :=
  mkSlice (w := 0) n44_B n36_B n36_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_s4 : SliceProp true n44_R n44_T (0xf0f0f0f0,6,[0,1,3,4],false) :=
  mkSlice (w := 4) n44_B n38_B n38_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_s5 : SliceProp true n44_R n44_T (0x30003,1,[0,4],false) :=
  mkSlice (w := 0) n44_B n0_B n0_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_s6 : SliceProp true n44_R n44_T (0xff00ff00,6,[0,1,2,4],false) :=
  mkSlice (w := 8) n44_B n41_B n41_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_s7 : SliceProp true n44_R n44_T (0xffff,6,[0,1,2,3],false) :=
  mkSlice (w := 0) n44_B n42_B n42_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_s8 : SliceProp true n44_R n44_T (0xffff0000,5,[0,1,2,3],false) :=
  mkSlice (w := 16) n44_B n43_B n43_L (by decide +kernel)
def n44_Z : List SliceD := [(0xaaaaaaaa,4,[1,2,3,4],false),(0x33333333,5,[0,2,3,4],false),(0xcccccccc,5,[0,2,3,4],false),(0xf0f0f0f,4,[0,1,3,4],false),(0xf0f0f0f0,6,[0,1,3,4],false),(0x30003,1,[0,4],false),(0xff00ff00,6,[0,1,2,4],false),(0xffff,6,[0,1,2,3],false),(0xffff0000,5,[0,1,2,3],false)]
theorem n44_Z_ok : ∀ s ∈ n44_Z, SliceProp true n44_R n44_T s := by
  simp only [n44_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact n44_s0
  · exact n44_s1
  · exact n44_s2
  · exact n44_s3
  · exact n44_s4
  · exact n44_s5
  · exact n44_s6
  · exact n44_s7
  · exact n44_s8
def n44_C : List (Nat × List (Nat × Nat × Nat)) := [(4,[(0,1,2)]),(4,[(3,1,2)]),(4,[]),(4,[(0,0,1)]),(4,[(1,0,1)]),(4,[(2,0,1)]),(4,[(3,0,1)]),(4,[(0,0,2)]),(4,[(1,0,2)]),(4,[(2,0,2)]),(4,[(3,0,2)]),(4,[(0,0,3)]),(4,[(1,0,3)]),(4,[(2,0,3)]),(4,[(3,0,3)]),(4,[(1,1,2)]),(4,[(2,1,2)]),(4,[(0,1,3)]),(4,[(1,1,3)]),(4,[(2,1,3)]),(4,[(3,1,3)]),(4,[(0,2,3)]),(4,[(1,2,3)]),(4,[(2,2,3)]),(4,[(3,2,3)]),(1,[]),(2,[]),(6,[]),(7,[]),(3,[]),(6,[(0,0,1),(2,2,4)]),(8,[]),(7,[(0,0,1),(2,2,4)]),(2,[(3,0,1)]),(6,[(0,0,1)]),(6,[(2,0,1)]),(6,[(3,0,1)]),(1,[(3,1,2)]),(1,[(0,1,2)]),(6,[(0,0,1),(1,1,3)]),(7,[(0,0,1),(2,3,4)]),(7,[(0,0,1)]),(8,[(0,0,1)]),(7,[(2,0,1)]),(0,[]),(7,[(3,1,3)]),(8,[(3,1,3)]),(7,[(3,0,1)]),(4,[(1,0,2),(0,1,4)]),(4,[(3,1,2),(2,0,4)]),(6,[(1,0,2),(0,1,4)]),(6,[(0,0,1),(1,2,4)]),(7,[(0,2,3)]),(8,[(0,2,3)]),(2,[(0,1,2)]),(6,[(3,1,2),(2,0,4)]),(7,[(3,2,3)]),(8,[(3,2,3)]),(4,[(3,0,3),(2,1,4)]),(4,[(1,1,3),(0,0,4)]),(6,[(3,0,3),(2,1,4)]),(2,[(0,0,1)]),(5,[]),(6,[(1,0,1)]),(7,[(1,0,1)]),(2,[(2,0,3)]),(4,[(2,0,2),(2,1,4)]),(7,[(0,1,3)]),(8,[(0,1,3)]),(7,[(1,0,1),(0,2,4)]),(7,[(1,0,1),(0,3,4)]),(2,[(3,1,2)]),(2,[(2,1,3)]),(4,[(2,0,1),(2,2,4)]),(8,[(2,0,1)]),(7,[(2,0,1),(3,0,1)]),(3,[(2,0,1)]),(6,[(1,1,3),(0,0,1)]),(6,[(1,1,3),(2,0,1)]),(6,[(2,0,1),(1,1,3)]),(4,[(1,0,2),(3,1,4)]),(4,[(2,0,1),(1,2,4)]),(6,[(1,0,2),(3,1,4)]),(4,[(3,0,3),(1,1,4)]),(6,[(3,0,3),(1,1,4)]),(4,[(3,0,1),(1,3,4)]),(6,[(3,0,1),(1,3,4)]),(7,[(0,0,2)]),(7,[(0,0,3)]),(7,[(0,0,3),(0,2,3)]),(4,[(2,0,2),(1,1,4)]),(6,[(3,1,2),(1,0,4)]),(4,[(3,0,1),(2,3,4)]),(8,[(3,0,2)]),(6,[(0,0,2)]),(4,[(0,1,2),(1,0,2)]),(7,[(0,0,2),(2,3,4)]),(4,[(0,1,2),(3,0,2)]),(4,[(3,0,2),(0,1,2)]),(6,[(2,0,2)]),(7,[(3,0,3)]),(6,[(1,1,3)]),(6,[(3,1,3)]),(6,[(3,0,2)]),(6,[(0,0,3),(2,2,4)]),(7,[(3,0,2)]),(6,[(1,0,2)]),(8,[(3,1,2)]),(2,[(1,2,3)]),(8,[(1,0,2)]),(6,[(2,2,3),(3,0,2)]),(7,[(3,0,3),(0,0,3)]),(6,[(3,0,3)]),(6,[(0,0,3)]),(6,[(2,0,3)]),(6,[(0,0,1),(1,3,4)]),(7,[(0,0,3),(0,1,3)]),(7,[(0,2,3),(0,0,3)]),(6,[(0,0,3),(1,2,4)]),(6,[(1,0,2),(0,3,4)]),(4,[(1,2,3),(0,0,4)]),(4,[(2,0,3),(2,2,4)]),(7,[(3,0,3),(3,2,3)]),(6,[(1,0,3)]),(4,[(0,1,2),(2,3,4)]),(7,[(0,1,3),(0,0,3)]),(7,[(3,1,3),(3,0,3)]),(7,[(3,2,3),(3,0,3)]),(4,[(1,0,2),(3,3,4)]),(4,[(2,0,3),(1,2,4)]),(6,[(1,0,2),(3,3,4)]),(6,[(0,1,2)]),(7,[(0,1,2)]),(6,[(2,1,2)]),(6,[(3,1,2)]),(7,[(3,1,2),(1,0,4)]),(4,[(3,1,2),(1,0,4)]),(7,[(3,1,2),(2,0,4)]),(4,[(0,1,2),(1,3,4)]),(2,[(3,2,3)]),(6,[(0,1,3),(2,2,4)]),(7,[(3,1,2),(2,3,4)]),(7,[(3,1,2)]),(6,[(1,1,2)]),(4,[(0,1,2),(3,1,2)]),(7,[(0,1,3),(3,1,3)]),(4,[(3,1,2),(0,1,2)]),(7,[(3,1,3),(0,1,3)]),(7,[(2,1,3)]),(6,[(2,1,3)]),(4,[(3,2,3),(2,1,4)]),(4,[(1,1,3),(0,2,4)]),(4,[(0,1,2),(0,2,3)]),(4,[(0,1,2),(3,2,3)]),(6,[(2,2,3)]),(7,[(0,1,3),(3,2,3)]),(4,[(0,2,3),(0,1,2)]),(7,[(3,2,3),(0,1,3)]),(7,[(1,1,3)]),(6,[(0,1,3)]),(4,[(3,2,3),(1,1,4)]),(6,[(3,0,1),(2,3,4)]),(4,[(1,1,3),(3,0,4)]),(4,[(1,1,3),(3,2,4)]),(6,[(1,1,3),(0,2,4)]),(7,[(0,2,3),(3,1,3)]),(6,[(0,2,3)]),(7,[(0,2,3),(3,2,3)]),(7,[(3,2,3),(0,2,3)]),(6,[(0,1,2),(1,3,4)]),(6,[(0,1,3),(1,2,4)]),(6,[(2,1,2),(1,0,4)]),(6,[(2,1,2),(2,0,4)]),(6,[(1,2,3)]),(6,[(3,2,3)]),(7,[(1,0,2)]),(7,[(2,0,2)]),(7,[(1,0,3)]),(7,[(2,0,3),(0,2,3)]),(7,[(2,0,3)]),(7,[(2,2,3)])]
def n44_t : Tabs := (n44_C.map (mkCut true n44_Z),[],[[]],[9,14,17,19,21,23,25,28,29,30],[1,3,5,6,7,8,10,11,12,13,15,20,22,24,27,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_tp : TabsP true n44_R n44_T n44_t :=
  mkTabsP (cutsGood n44_Z_ok (by decide +kernel)) (by decide +kernel)
def n44_PM : List Nat := [0x200,0x4000,0x20000,0x80000,0x200000,0x800000,0x2000000,0x10000000,0x20000000,0x40000000]
def n44_QM : List Nat := [2,8,32,64,0x80,0x100,0x400,0x800,0x1000,0x2000,0x8000,0x100000,0x400000,0x1000000,0x8000000,0x80000000]
def n44_C16 := toC16 n44_t.cuts
def n44_K16 := toC16 (n44_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_cfg : DagCfg true n44_R n44_T n44_E n44_t 181 181 65535 10 16 65536 0x1000100010001000100010001000100010001 0xffffffffffffffffffffffffffffffffffffffff n44_PM n44_QM n44_C16 n44_K16 := mkDagCfg n44_B n44_tp (by decide +kernel)
def n44_d3_0 : List (List Nat) := [[w146,w184,w223,w240],[w107,w184,w229,w240],[w22,w146,w192,w242],[w37,w89,w219,w252],[w52,w74,w209,w240],[w132,w176,w209,w227],[w52,w132,w209,w227],[w37,w70,w239,w252],[w37,w78,w219,w252],[w161,w163,w181,w209]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l3_0 : LevelN true n44_T 3 n44_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n44_cfg (LevelN_nil true n44_T 2) rfl rfl (by decide +kernel)
def n44_d3 : List (List Nat) := n44_d3_0
theorem n44_l3 : LevelN true n44_T 3 n44_d3 := n44_l3_0
def n44_x3 := toC16 n44_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_len3 : 10 = n44_d3.length := by decide +kernel
def n44_d4_0 : List (List Nat) := [[w94,w132,w146,w181,w240],[w97,w146,w181,w239,w247],[w118,w146,w181,w239,w247],[w99,w118,w146,w181,w239],[w77,w118,w146,w181,w240],[w91,w146,w219,w239,w240],[w103,w146,w203,w219,w240],[w103,w146,w184,w219,w240],[w103,w146,w219,w238,w240],[w120,w146,w219,w239,w240],[w92,w146,w209,w239,w240],[w22,w92,w146,w239,w240]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l4_0 : LevelN true n44_T 4 n44_d4_0 :=
  levelStep_fast (nl := 10) (nx := n44_x3) (hintWords 2 64 []) n44_cfg n44_l3 n44_len3 rfl (by decide +kernel)
def n44_d4_1 : List (List Nat) := [[w107,w146,w203,w209,w240],[w132,w146,w181,w223,w240],[w107,w146,w184,w209,w240],[w46,w146,w223,w239,w240],[w46,w107,w229,w239,w240],[w22,w107,w146,w238,w240],[w44,w146,w223,w239,w240],[w44,w107,w229,w239,w240],[w107,w164,w209,w239,w240],[w68,w181,w207,w239,w240],[w30,w146,w178,w219,w240],[w146,w167,w192,w219,w240]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l4_1 : LevelN true n44_T 4 n44_d4_1 :=
  levelStep_fast (nl := 10) (nx := n44_x3) (hintWords 256 8 [0xb6b5b6b5b6b5]) n44_cfg n44_l3 n44_len3 rfl (by decide +kernel)
def n44_d4_2 : List (List Nat) := [[w146,w192,w219,w239,w242],[w22,w61,w146,w192,w240],[w58,w146,w192,w219,w240],[w146,w192,w219,w235,w240],[w4,w22,w146,w192,w240],[w34,w146,w167,w209,w240],[w34,w122,w219,w239,w242],[w34,w146,w209,w239,w242],[w22,w34,w146,w239,w242],[w34,w122,w219,w239,w252],[w34,w68,w219,w239,w252],[w34,w58,w146,w209,w240]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l4_2 : LevelN true n44_T 4 n44_d4_2 :=
  levelStep_fast (nl := 10) (nx := n44_x3) (hintWords 256 8 [0xb7b7b7]) n44_cfg n44_l3 n44_len3 rfl (by decide +kernel)
def n44_d4_3 : List (List Nat) := [[w34,w146,w209,w235,w240],[w34,w146,w209,w239,w251],[w167,w181,w209,w229,w240],[w17,w167,w181,w209,w240],[w132,w146,w181,w209,w242],[w110,w146,w219,w239,w242],[w89,w146,w155,w181,w240],[w68,w89,w146,w178,w240],[w67,w89,w146,w178,w240],[w37,w89,w181,w219,w240],[w89,w178,w204,w219,w240],[w37,w89,w178,w219,w240]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l4_3 : LevelN true n44_T 4 n44_d4_3 :=
  levelStep_fast (nl := 10) (nx := n44_x3) (hintWords 256 8 [0xb8]) n44_cfg n44_l3 n44_len3 rfl (by decide +kernel)
def n44_d4_4 : List (List Nat) := [[w89,w146,w178,w219,w252],[w56,w89,w146,w178,w219],[w146,w160,w178,w219,w240],[w56,w146,w201,w219,w239],[w37,w122,w219,w239,w252],[w139,w155,w181,w239,w240],[w37,w46,w68,w239,w240],[w146,w190,w219,w239,w252],[w37,w49,w68,w239,w240],[w37,w68,w219,w239,w252],[w68,w139,w178,w239,w240],[w68,w146,w178,w234,w240]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l4_4 : LevelN true n44_T 4 n44_d4_4 :=
  levelStep_fast (nl := 10) (nx := n44_x3) (hintWords 256 8 [0xb8b8]) n44_cfg n44_l3 n44_len3 rfl (by decide +kernel)
def n44_d4_5 : List (List Nat) := [[w53,w68,w139,w239,w240],[w132,w146,w181,w209,w246],[w93,w146,w219,w239,w240],[w39,w146,w181,w209,w240],[w113,w146,w181,w209,w240],[w132,w144,w181,w209,w240],[w85,w132,w181,w209,w240],[w135,w146,w181,w209,w240],[w130,w146,w181,w209,w240],[w132,w147,w181,w209,w240],[w132,w142,w181,w209,w240],[w129,w146,w181,w209,w240]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l4_5 : LevelN true n44_T 4 n44_d4_5 :=
  levelStep_fast (nl := 10) (nx := n44_x3) (hintWords 2 64 []) n44_cfg n44_l3 n44_len3 rfl (by decide +kernel)
def n44_d4_6 : List (List Nat) := [[w132,w149,w181,w209,w240],[w132,w139,w181,w209,w240],[w17,w132,w181,w226,w240],[w132,w146,w175,w209,w240],[w51,w132,w146,w209,w240],[w17,w67,w132,w181,w240],[w17,w132,w181,w229,w240],[w132,w146,w176,w209,w240],[w52,w132,w146,w209,w240],[w7,w132,w146,w181,w209],[w74,w181,w209,w229,w240],[w132,w176,w209,w229,w240]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l4_6 : LevelN true n44_T 4 n44_d4_6 :=
  levelStep_fast (nl := 10) (nx := n44_x3) (hintWords 256 8 [0xbab9]) n44_cfg n44_l3 n44_len3 rfl (by decide +kernel)
def n44_d4_7 : List (List Nat) := [[w52,w132,w209,w229,w240],[w132,w181,w229,w240,w255],[w5,w132,w181,w229,w240],[w132,w181,w209,w227,w229],[w7,w132,w181,w209,w229],[w146,w181,w196,w209,w240],[w132,w181,w197,w209,w240],[w42,w132,w181,w209,w240],[w132,w146,w181,w209,w251],[w146,w161,w181,w209,w240],[w132,w164,w181,w209,w240],[w116,w132,w181,w209,w240]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l4_7 : LevelN true n44_T 4 n44_d4_7 :=
  levelStep_fast (nl := 10) (nx := n44_x3) (hintWords 256 8 [0x5977bbba7576bbb9,49]) n44_cfg n44_l3 n44_len3 rfl (by decide +kernel)
def n44_d4_8 : List (List Nat) := [[w132,w145,w181,w209,w240],[w86,w132,w181,w209,w240],[w136,w146,w181,w209,w240],[w132,w148,w181,w209,w240],[w132,w140,w181,w209,w240],[w32,w77,w181,w219,w240],[w146,w178,w182,w219,w240],[w45,w53,w146,w239,w240],[w53,w146,w179,w219,w240],[w53,w146,w196,w219,w240],[w105,w146,w181,w209,w240],[w146,w161,w178,w219,w240]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l4_8 : LevelN true n44_T 4 n44_d4_8 :=
  levelStep_fast (nl := 10) (nx := n44_x3) (hintWords 128 9 [0x76]) n44_cfg n44_l3 n44_len3 rfl (by decide +kernel)
def n44_d4_9 : List (List Nat) := [[w115,w181,w229,w239,w240],[w32,w146,w181,w209,w240],[w146,w181,w184,w209,w254],[w50,w146,w181,w184,w209],[w146,w181,w184,w229,w240],[w146,w181,w184,w234,w240],[w46,w146,w178,w234,w240],[w37,w85,w219,w239,w240],[w55,w146,w178,w219,w240],[w69,w146,w178,w239,w240],[w78,w146,w178,w219,w240],[w37,w84,w219,w239,w240]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l4_9 : LevelN true n44_T 4 n44_d4_9 :=
  levelStep_fast (nl := 10) (nx := n44_x3) (hintWords 256 8 [0xb68a]) n44_cfg n44_l3 n44_len3 rfl (by decide +kernel)
def n44_d4_10 : List (List Nat) := [[w37,w143,w219,w239,w252],[w37,w84,w219,w239,w252],[w49,w146,w178,w234,w240],[w70,w146,w178,w239,w240],[w70,w146,w178,w239,w252],[w78,w146,w178,w219,w252],[w38,w146,w219,w239,w240],[w110,w146,w181,w222,w240],[w3,w110,w146,w219,w239],[w53,w110,w146,w222,w240],[w111,w146,w219,w239,w240],[w146,w154,w181,w239,w240]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l4_10 : LevelN true n44_T 4 n44_d4_10 :=
  levelStep_fast (nl := 10) (nx := n44_x3) (hintWords 256 8 [0x5abd43bcbdbc]) n44_cfg n44_l3 n44_len3 rfl (by decide +kernel)
def n44_d4_11 : List (List Nat) := [[w146,w181,w228,w239,w240],[w146,w156,w181,w239,w240],[w133,w146,w181,w209,w240],[w134,w146,w181,w209,w240],[w10,w146,w181,w209,w240],[w146,w181,w229,w234,w240],[w11,w146,w181,w209,w240],[w88,w146,w181,w239,w240],[w116,w181,w229,w239,w240],[w146,w176,w209,w226,w240],[w146,w176,w209,w227,w239],[w7,w146,w176,w209,w239]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l4_11 : LevelN true n44_T 4 n44_d4_11 :=
  levelStep_fast (nl := 10) (nx := n44_x3) (hintWords 256 8 [0xba31]) n44_cfg n44_l3 n44_len3 rfl (by decide +kernel)
def n44_d4_12 : List (List Nat) := [[w52,w146,w209,w226,w240],[w52,w146,w209,w227,w239],[w7,w52,w146,w209,w239],[w146,w181,w209,w226,w227],[w7,w146,w181,w209,w226],[w161,w164,w181,w209,w240],[w163,w164,w181,w209,w239],[w2,w164,w181,w209,w239],[w164,w181,w239,w240,w255],[w113,w116,w181,w209,w240]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l4_12 : LevelN true n44_T 4 n44_d4_12 :=
  levelStep_fast (nl := 10) (nx := n44_x3) (hintWords 256 8 [0x31bebe77bb]) n44_cfg n44_l3 n44_len3 rfl (by decide +kernel)
def n44_d4 : List (List Nat) := (((n44_d4_0 ++ (n44_d4_1 ++ n44_d4_2)) ++ (n44_d4_3 ++ (n44_d4_4 ++ n44_d4_5))) ++ ((n44_d4_6 ++ (n44_d4_7 ++ n44_d4_8)) ++ ((n44_d4_9 ++ n44_d4_10) ++ (n44_d4_11 ++ n44_d4_12))))
theorem n44_l4 : LevelN true n44_T 4 n44_d4 := (LevelN_append (LevelN_append (LevelN_append n44_l4_0 (LevelN_append n44_l4_1 n44_l4_2)) (LevelN_append n44_l4_3 (LevelN_append n44_l4_4 n44_l4_5))) (LevelN_append (LevelN_append n44_l4_6 (LevelN_append n44_l4_7 n44_l4_8)) (LevelN_append (LevelN_append n44_l4_9 n44_l4_10) (LevelN_append n44_l4_11 n44_l4_12))))
def n44_x4 := toC16 n44_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_len4 : 154 = n44_d4.length := by decide +kernel
def n44_d5_0 : List (List Nat) := [[w118,w146,w181,w219,w239,w240],[w53,w97,w146,w219,w239,w240],[w97,w115,w146,w181,w239,w240],[w94,w146,w181,w239,w240],[w97,w118,w146,w181,w239,w240],[w118,w146,w181,w239,w240],[w97,w146,w181,w239,w240,w245],[w97,w132,w146,w181,w239,w240],[w77,w97,w146,w181,w239,w240],[w97,w146,w181,w239,w240,w250],[w1,w97,w146,w181,w239,w240],[w53,w97,w146,w239,w240]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l5_0 : LevelN true n44_T 5 n44_d5_0 :=
  levelStep_fast (nl := 154) (nx := n44_x4) (hintWords 256 8 [0x1d1d1e1d1c1f1e02,0x1e1d1e1e1eb51e1d,0xb91eb8b71e1d20b6,0x1e1e1e19b9b51e1e]) n44_cfg n44_l4 n44_len4 rfl (by decide +kernel)
def n44_d5_1 : List (List Nat) := [[w8,w97,w146,w181,w239,w240],[w94,w103,w146,w181,w239,w240],[w12,w103,w146,w181,w239,w240],[w103,w146,w208,w219,w239,w240],[w103,w132,w146,w181,w219,w240],[w46,w103,w146,w219,w239,w240],[w103,w146,w219,w239,w240,w253],[w92,w146,w219,w239,w240],[w107,w146,w195,w219,w239,w240],[w107,w146,w203,w219,w239,w240],[w107,w146,w208,w209,w239,w240],[w22,w107,w146,w208,w239,w240]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l5_1 : LevelN true n44_T 5 n44_d5_1 :=
  levelStep_fast (nl := 154) (nx := n44_x4) (hintWords 256 8 [0x2501261e261e2502,0xbd2702bcb502bbba,0xbfc1bbbac0bfbeba,0xc0c1]) n44_cfg n44_l4 n44_len4 rfl (by decide +kernel)
def n44_d5_2 : List (List Nat) := [[w46,w68,w107,w146,w239,w240],[w107,w132,w146,w181,w209,w240],[w107,w146,w184,w219,w239,w240],[w46,w107,w146,w209,w239,w240],[w107,w146,w174,w219,w239,w240],[w107,w146,w209,w239,w240,w253],[w22,w107,w146,w239,w240,w253],[w107,w146,w218,w219,w239,w240],[w107,w146,w219,w238,w239,w240],[w146,w181,w219,w223,w239,w240],[w107,w181,w219,w229,w239,w240],[w17,w107,w181,w219,w239,w240]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l5_2 : LevelN true n44_T 5 n44_d5_2 :=
  levelStep_fast (nl := 154) (nx := n44_x4) (hintWords 256 8 [0xc32abc00b5c20505,0x27c6bdc601c5c4c3,0x311ac51d021b30c4,29]) n44_cfg n44_l4 n44_len4 rfl (by decide +kernel)
def n44_d5_3 : List (List Nat) := [[w146,w181,w209,w223,w239,w240],[w146,w181,w223,w239,w240],[w107,w181,w209,w229,w239,w240],[w17,w107,w181,w209,w239,w240],[w44,w107,w146,w209,w239,w240],[w119,w146,w181,w239,w240],[w108,w146,w181,w219,w239,w240],[w107,w149,w181,w219,w239,w240],[w107,w139,w181,w219,w239,w240],[w109,w146,w181,w219,w239,w240],[w122,w178,w208,w219,w239,w240],[w68,w178,w208,w219,w239,w240]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l5_3 : LevelN true n44_T 5 n44_d5_3 :=
  levelStep_fast (nl := 154) (nx := n44_x4) (hintWords 256 8 [0x3333c72633c232c7,0xc91d3736c81d0202,0x1e25251e1ec8c7c3,0x3c1d3b1a1d023a1e,0]) n44_cfg n44_l4 n44_len4 rfl (by decide +kernel)
def n44_d5_4 : List (List Nat) := [[w68,w181,w208,w209,w239,w240],[w6,w68,w181,w208,w239,w240],[w132,w146,w181,w208,w209,w240],[w37,w146,w208,w219,w239,w240],[w146,w178,w195,w219,w239,w240],[w30,w146,w181,w219,w239,w240],[w146,w181,w203,w209,w219,w240],[w146,w181,w203,w209,w240],[w21,w146,w181,w219,w239,w240],[w21,w146,w181,w209,w239,w240],[w146,w181,w207,w219,w239,w240],[w146,w181,w206,w219,w239,w240]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l5_4 : LevelN true n44_T 5 n44_d5_4 :=
  levelStep_fast (nl := 154) (nx := n44_x4) (hintWords 256 8 [0xcb02cb4224ca2102,0x3f090736c102021d,0x1cca1b021b020236,0x1d02]) n44_cfg n44_l4 n44_len4 rfl (by decide +kernel)
def n44_d5_5 : List (List Nat) := [[w146,w178,w187,w219,w239,w240],[w43,w146,w181,w219,w239,w240],[w61,w146,w192,w219,w239,w240],[w132,w146,w181,w192,w219,w240],[w146,w171,w192,w219,w239,w240],[w4,w146,w192,w219,w239,w240],[w22,w146,w181,w192,w240],[w8,w146,w181,w192,w219,w240],[w34,w146,w159,w219,w239,w240],[w34,w146,w167,w219,w239,w240],[w34,w146,w219,w239,w242],[w34,w61,w122,w219,w239,w240]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l5_5 : LevelN true n44_T 5 n44_d5_5 :=
  levelStep_fast (nl := 154) (nx := n44_x4) (hintWords 256 8 [0xcf02cecdccbe1d02,0x4949494949d1d049,0x474723ce47494949,0x19d2ccbe2c1c1ad1,0xd4414b2cd3cd4119,0xd3d5]) n44_cfg n44_l4 n44_len4 rfl (by decide +kernel)
def n44_d5_6 : List (List Nat) := [[w34,w61,w146,w209,w239,w240],[w22,w34,w61,w146,w239,w240],[w34,w68,w122,w181,w239,w240],[w34,w65,w122,w219,w239,w240],[w34,w122,w178,w219,w239,w240],[w4,w34,w122,w219,w239,w240],[w34,w68,w178,w219,w239,w240],[w4,w34,w68,w219,w239,w240],[w34,w68,w181,w209,w239,w240],[w6,w34,w68,w181,w239,w240],[w34,w132,w146,w181,w209,w240],[w34,w58,w146,w219,w239,w240]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l5_6 : LevelN true n44_T 5 n44_d5_6 :=
  levelStep_fast (nl := 154) (nx := n44_x4) (hintWords 256 8 [0x21d5cec0d4d2bf,0xcf2121214cd74cd6,0xd8]) n44_cfg n44_l4 n44_len4 rfl (by decide +kernel)
def n44_d5_7 : List (List Nat) := [[w34,w146,w171,w209,w239,w240],[w34,w49,w146,w219,w239,w240],[w34,w146,w219,w239,w252],[w34,w146,w214,w219,w239,w240],[w34,w146,w219,w235,w239,w240],[w4,w34,w146,w209,w239,w240],[w4,w22,w34,w146,w239,w240],[w146,w181,w219,w220,w239,w240],[w146,w181,w209,w220,w239,w240],[w34,w146,w170,w209,w239,w240],[w35,w146,w181,w219,w239,w240],[w36,w146,w181,w219,w239,w240]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l5_7 : LevelN true n44_T 5 n44_d5_7 :=
  levelStep_fast (nl := 154) (nx := n44_x4) (hintWords 256 8 [0x434e4e4d194c00d8,0x4c4f4f4a4ad7d643,0x52511b50d1d9d9d0,0x5453dad851]) n44_cfg n44_l4 n44_len4 rfl (by decide +kernel)
def n44_d5_8 : List (List Nat) := [[w66,w146,w181,w219,w239,w240],[w53,w146,w159,w219,w239,w240],[w146,w167,w181,w209,w219,w240],[w146,w167,w181,w209,w240],[w122,w146,w181,w219,w239,w242],[w132,w146,w181,w219,w239,w242],[w53,w146,w219,w239,w242],[w146,w181,w209,w219,w239,w242],[w146,w181,w209,w239,w242],[w22,w146,w181,w239,w242],[w61,w132,w146,w181,w209,w240],[w61,w110,w146,w219,w239,w240]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l5_8 : LevelN true n44_T 5 n44_d5_8 :=
  levelStep_fast (nl := 154) (nx := n44_x4) (hintWords 256 8 [0x90702021d1c1f02,0x2022426dcdbd226,0x5619de41dd4119d3,0xddd42655562e5656,0x5556555555565656,0x3f56395656d52555,0xde5a59dd]) n44_cfg n44_l4 n44_len4 rfl (by decide +kernel)
def n44_d5_9 : List (List Nat) := [[w146,w181,w219,w221,w239,w240],[w17,w61,w181,w219,w239,w240],[w146,w181,w209,w221,w239,w240],[w61,w181,w209,w229,w239,w240],[w17,w61,w181,w209,w239,w240],[w62,w146,w181,w219,w239,w240],[w61,w139,w181,w219,w239,w240],[w63,w146,w181,w219,w239,w240],[w122,w146,w155,w181,w239,w240],[w68,w89,w146,w181,w239,w240],[w68,w122,w146,w178,w239,w240],[w53,w68,w122,w146,w239,w240]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l5_9 : LevelN true n44_T 5 n44_d5_9 :=
  levelStep_fast (nl := 154) (nx := n44_x4) (hintWords 256 8 [0x1f5cdcdb5b021b1b,0xe03edf02df025c,0x1e0]) n44_cfg n44_l4 n44_len4 rfl (by decide +kernel)
def n44_d5_10 : List (List Nat) := [[w89,w122,w146,w178,w219,w240],[w67,w89,w146,w181,w239,w240],[w89,w132,w146,w181,w219,w240],[w89,w146,w178,w181,w219,w240],[w89,w146,w178,w219,w240],[w89,w146,w181,w209,w240],[w122,w132,w146,w181,w209,w240],[w146,w181,w201,w219,w239,w240],[w122,w181,w204,w219,w239,w240],[w37,w122,w181,w219,w239,w240],[w122,w146,w181,w219,w239,w252],[w53,w122,w146,w178,w219,w240]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l5_10 : LevelN true n44_T 5 n44_d5_10 :=
  levelStep_fast (nl := 154) (nx := n44_x4) (hintWords 256 8 [0x493e02e1df02e05f,0xe361e11a1a60e21a,0x20202e6e5e062e4,0x230021b021d1d02,0x1ae7d6e2]) n44_cfg n44_l4 n44_len4 rfl (by decide +kernel)
def n44_d5_11 : List (List Nat) := [[w146,w178,w201,w219,w239,w240],[w31,w146,w178,w219,w239,w240],[w122,w178,w204,w219,w239,w240],[w37,w122,w178,w219,w239,w240],[w122,w146,w178,w219,w239,w252],[w56,w122,w146,w178,w219,w239],[w146,w160,w181,w219,w239,w240],[w53,w146,w160,w219,w239,w240],[w53,w104,w146,w219,w239,w240],[w90,w146,w181,w219,w239,w240],[w123,w146,w181,w219,w239,w240],[w122,w147,w181,w219,w239,w240]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l5_11 : LevelN true n44_T 5 n44_d5_11 :=
  levelStep_fast (nl := 154) (nx := n44_x4) (hintWords 256 8 [0xe400e31a5f1a5fe8,0xe66619e8e9e565e9,0x3d1e01e7e75002]) n44_cfg n44_l4 n44_len4 rfl (by decide +kernel)
def n44_d5_12 : List (List Nat) := [[w122,w142,w181,w219,w239,w240],[w124,w146,w181,w219,w239,w240],[w121,w146,w155,w181,w239,w240],[w46,w146,w155,w181,w239,w240],[w146,w155,w181,w209,w240],[w6,w146,w155,w181,w239,w240],[w68,w132,w146,w181,w209,w240],[w68,w115,w146,w181,w239,w240],[w68,w146,w181,w184,w239,w240],[w46,w68,w146,w178,w239,w240],[w146,w181,w190,w219,w239,w240],[w37,w68,w181,w219,w239,w240]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l5_12 : LevelN true n44_T 5 n44_d5_12 :=
  levelStep_fast (nl := 154) (nx := n44_x4) (hintWords 256 8 [0x1d1d09071edf0202,0x1e05091c68ea0202,0x42eb1e5d213e211d,0xeb]) n44_cfg n44_l4 n44_len4 rfl (by decide +kernel)
def n44_d5_13 : List (List Nat) := [[w68,w146,w181,w219,w239,w252],[w53,w68,w146,w178,w219,w240],[w146,w178,w190,w219,w239,w240],[w29,w146,w178,w219,w239,w240],[w68,w178,w204,w219,w239,w240],[w37,w68,w178,w219,w239,w240],[w49,w68,w146,w178,w239,w240],[w68,w146,w178,w219,w239,w252],[w56,w68,w146,w178,w219,w239],[w6,w68,w146,w178,w239,w240],[w100,w146,w181,w219,w239,w240],[w53,w100,w146,w219,w239,w240]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l5_13 : LevelN true n44_T 5 n44_d5_13 :=
  levelStep_fast (nl := 154) (nx := n44_x4) (hintWords 256 8 [0x1eeeed00ecd7196c,0x2f0ef68ee19eced,0x1e011e5a]) n44_cfg n44_l4 n44_len4 rfl (by decide +kernel)
def n44_d5_14 : List (List Nat) := [[w53,w60,w146,w219,w239,w240],[w6,w53,w68,w146,w239,w240],[w146,w157,w181,w219,w239,w240],[w71,w146,w181,w219,w239,w240],[w68,w142,w181,w219,w239,w240],[w17,w68,w146,w181,w239,w240],[w68,w139,w146,w181,w239,w240],[w68,w139,w181,w239,w240],[w68,w146,w181,w234,w239,w240],[w73,w146,w181,w219,w239,w240],[w98,w132,w146,w181,w239,w240],[w132,w146,w181,w219,w239,w246]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l5_14 : LevelN true n44_T 5 n44_d5_14 :=
  levelStep_fast (nl := 154) (nx := n44_x4) (hintWords 256 8 [0xd0d0720f1682d2e,0xef3e3e2121ea1d6d,0x6802f03e3e1d68f1,0xf2b5]) n44_cfg n44_l4 n44_len4 rfl (by decide +kernel)
def n44_d5_15 : List (List Nat) := [[w106,w146,w205,w219,w239,w240],[w106,w132,w146,w181,w209,w240],[w132,w146,w181,w205,w209,w240],[w33,w64,w146,w219,w239,w240],[w33,w132,w146,w181,w209,w240],[w64,w132,w146,w181,w209,w240],[w121,w132,w146,w181,w209,w240],[w75,w132,w146,w181,w209,w240],[w125,w132,w146,w181,w219,w240],[w132,w146,w181,w209,w240,w249],[w132,w146,w181,w219,w236,w240],[w0,w132,w146,w181,w209,w240]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l5_15 : LevelN true n44_T 5 n44_d5_15 :=
  levelStep_fast (nl := 154) (nx := n44_x4) (hintWords 256 8 [0x22f359f2b50723f3,0x7102701b59076302]) n44_cfg n44_l4 n44_len4 rfl (by decide +kernel)
def n44_d5_16 : List (List Nat) := [[w132,w146,w181,w209,w240,w250],[w1,w132,w146,w181,w209,w240],[w146,w181,w198,w219,w239,w240],[w39,w146,w181,w219,w239,w240],[w132,w146,w171,w181,w209,w240],[w146,w162,w181,w219,w239,w240],[w113,w146,w181,w219,w239,w240],[w46,w132,w146,w181,w209,w240],[w131,w146,w181,w219,w239,w240],[w87,w146,w181,w219,w239,w240],[w132,w144,w181,w219,w239,w240],[w85,w132,w181,w219,w239,w240]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l5_16 : LevelN true n44_T 5 n44_d5_16 :=
  levelStep_fast (nl := 154) (nx := n44_x4) (hintWords 256 8 [0x2f4f40271705970,0x1d0202f5f51c1f1e,0xf71af63e1b5473]) n44_cfg n44_l4 n44_len4 rfl (by decide +kernel)
def n44_d5_17 : List (List Nat) := [[w132,w146,w181,w209,w240,w253],[w132,w146,w181,w219,w238,w240],[w135,w146,w181,w219,w239,w240],[w130,w146,w181,w219,w239,w240],[w132,w147,w181,w219,w239,w240],[w132,w142,w181,w219,w239,w240],[w4,w132,w146,w181,w209,w240],[w132,w181,w209,w219,w229,w240],[w17,w132,w181,w209,w219,w240],[w6,w132,w146,w181,w209,w240],[w132,w146,w181,w209,w226,w240],[w67,w132,w146,w181,w209,w240]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l5_17 : LevelN true n44_T 5 n44_d5_17 :=
  levelStep_fast (nl := 154) (nx := n44_x4) (hintWords 512 7 [0xf0e8460d3ddec59,0x3e5f0fb0dbe9f2f8,0x9fcfd7e165f6fa,0x400366a7f8080e59,0x811a80501]) n44_cfg n44_l4 n44_len4 rfl (by decide +kernel)
def n44_d5_18 : List (List Nat) := [[w132,w146,w181,w209,w229,w240],[w132,w181,w209,w229,w240],[w17,w132,w146,w181,w209,w240],[w17,w132,w181,w209,w240],[w132,w146,w170,w181,w209,w240],[w132,w146,w181,w209,w232,w240],[w19,w132,w146,w181,w209,w240],[w44,w132,w146,w181,w209,w240],[w132,w146,w181,w209,w240,w255],[w5,w132,w146,w181,w209,w240],[w137,w146,w181,w219,w239,w240],[w129,w146,w181,w219,w239,w240]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l5_18 : LevelN true n44_T 5 n44_d5_18 :=
  levelStep_fast (nl := 154) (nx := n44_x4) (hintWords 512 7 [0x19e0c5982c120667,0x42e150331c261107,0x24045986964b30c,0x1aa061b03c0a0609,0x43de90e813fcb259,0x44deb12079662310,0x45e2d15850580314,0x64eb0b0bc6630fc,0xfc1f008d01a]) n44_cfg n44_l4 n44_len4 rfl (by decide +kernel)
def n44_d5_19 : List (List Nat) := [[w132,w149,w181,w219,w239,w240],[w132,w139,w181,w219,w239,w240],[w77,w95,w146,w181,w239,w240],[w146,w181,w189,w219,w239,w240],[w102,w146,w181,w219,w239,w240],[w77,w146,w181,w184,w219,w240],[w146,w151,w181,w219,w239,w240],[w77,w144,w181,w219,w239,w240],[w80,w146,w181,w219,w239,w240],[w77,w142,w181,w219,w239,w240],[w77,w146,w181,w219,w235,w240],[w82,w146,w181,w219,w239,w240]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l5_19 : LevelN true n44_T 5 n44_d5_19 :=
  levelStep_fast (nl := 154) (nx := n44_x4) (hintWords 512 7 [0x7972fe34074f0fd,0xf83a021f4683a49,0x1f1a05019]) n44_cfg n44_l4 n44_len4 rfl (by decide +kernel)
def n44_d5_20 : List (List Nat) := [[w77,w139,w181,w219,w239,w240],[w77,w146,w181,w219,w234,w240],[w59,w146,w181,w219,w239,w240],[w146,w181,w185,w219,w239,w240],[w57,w146,w181,w219,w239,w240],[w53,w146,w178,w219,w240,w250],[w146,w178,w181,w219,w237,w240],[w57,w146,w178,w219,w239,w240],[w146,w178,w216,w219,w239,w240],[w146,w178,w219,w237,w240],[w146,w181,w182,w219,w239,w240],[w53,w146,w182,w219,w239,w240]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l5_20 : LevelN true n44_T 5 n44_d5_20 :=
  levelStep_fast (nl := 154) (nx := n44_x4) (hintWords 512 7 [0x80f43e3c874d01d,0x6834468d868f81b,0x1f4887d3e910f81b,0xa361b3a110341a,0x8e006361d]) n44_cfg n44_l4 n44_len4 rfl (by decide +kernel)
def n44_d5_21 : List (List Nat) := [[w53,w146,w216,w219,w239,w240],[w27,w146,w181,w219,w239,w240],[w146,w181,w209,w219,w237,w240],[w27,w146,w181,w209,w239,w240],[w146,w181,w209,w237,w240],[w24,w146,w181,w219,w239,w240],[w146,w178,w215,w219,w239,w240],[w53,w146,w215,w219,w239,w240],[w25,w146,w181,w219,w239,w240],[w53,w146,w181,w219,w236,w240],[w53,w146,w219,w236,w240],[w22,w146,w181,w236,w240]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l5_21 : LevelN true n44_T 5 n44_d5_21 :=
  levelStep_fast (nl := 154) (nx := n44_x4) (hintWords 128 9 [0x75ea2439b040811b,0x20474102040bab5,0x79f3fbf19326541d,0xffffcf9]) n44_cfg n44_l4 n44_len4 rfl (by decide +kernel)
def n44_d5_22 : List (List Nat) := [[w146,w172,w181,w219,w239,w240],[w47,w146,w181,w219,w239,w240],[w146,w179,w181,w219,w239,w240],[w1,w53,w146,w178,w219,w240],[w146,w178,w179,w219,w239,w240],[w54,w146,w181,w219,w239,w240],[w53,w54,w146,w219,w239,w240],[w146,w181,w210,w219,w239,w240],[w146,w181,w209,w210,w239,w240],[w53,w146,w199,w219,w239,w240],[w146,w181,w196,w219,w239,w240],[w146,w181,w199,w209,w239,w240]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l5_22 : LevelN true n44_T 5 n44_d5_22 :=
  levelStep_fast (nl := 154) (nx := n44_x4) (hintWords 512 7 [0x663a448e9f03655,0x6436560d9f0891d,0xd5023540a003656,0xa1d1e00478b482,0x370e]) n44_cfg n44_l4 n44_len4 rfl (by decide +kernel)
def n44_d5_23 : List (List Nat) := [[w146,w181,w188,w219,w239,w240],[w41,w53,w146,w219,w239,w240],[w41,w146,w181,w209,w239,w240],[w105,w146,w181,w219,w239,w240],[w58,w146,w181,w209,w240],[w110,w146,w171,w219,w239,w240],[w146,w173,w181,w219,w239,w240],[w146,w161,w181,w219,w239,w240],[w146,w165,w178,w219,w239,w240],[w146,w165,w181,w209,w239,w240],[w6,w146,w165,w181,w239,w240],[w101,w146,w181,w219,w239,w240]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l5_23 : LevelN true n44_T 5 n44_d5_23 :=
  levelStep_fast (nl := 154) (nx := n44_x4) (hintWords 512 7 [0x3d23e1e01169e849,0x3604c0201004031f,0x44a4001441684c1d,0x6e24022210e4042,0x370f0c46a34]) n44_cfg n44_l4 n44_len4 rfl (by decide +kernel)
def n44_d5_24 : List (List Nat) := [[w115,w146,w178,w219,w239,w240],[w115,w146,w181,w209,w239,w240],[w32,w146,w181,w219,w239,w240],[w146,w181,w184,w219,w239,w254],[w50,w146,w181,w184,w219,w239],[w146,w181,w184,w209,w240],[w6,w146,w181,w184,w239,w240],[w37,w46,w146,w219,w239,w240],[w6,w46,w146,w178,w239,w240],[w46,w146,w181,w229,w239,w240],[w46,w146,w149,w181,w239,w240],[w46,w146,w181,w234,w239,w240]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l5_24 : LevelN true n44_T 5 n44_d5_24 :=
  levelStep_fast (nl := 154) (nx := n44_x4) (hintWords 512 7 [0x8843790bd43c1e,0x1f1146c4548a3449,0x30e487c459f11523,0x1d92c89ea36,0x2324923010083a36,0x4864e8c759089126,0x49e4c8c010658b25]) n44_cfg n44_l4 n44_len4 rfl (by decide +kernel)
def n44_d5_25 : List (List Nat) := [[w48,w146,w181,w219,w239,w240],[w37,w146,w219,w239,w240,w253],[w114,w146,w181,w219,w239,w240],[w6,w53,w146,w178,w219,w240],[w144,w146,w178,w219,w239,w240],[w85,w146,w178,w219,w239,w240],[w146,w178,w218,w219,w239,w240],[w146,w180,w181,w219,w239,w240],[w146,w178,w181,w219,w234,w240],[w37,w146,w204,w219,w239,w240],[w146,w178,w194,w219,w239,w240],[w146,w178,w186,w219,w239,w240]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l5_25 : LevelN true n44_T 5 n44_d5_25 :=
  levelStep_fast (nl := 154) (nx := n44_x4) (hintWords 512 7 [0x6a521e94150388c,0x25a50562a4ae5400,0x35274c25c3a7c,0x1965f]) n44_cfg n44_l4 n44_len4 rfl (by decide +kernel)
def n44_d5_26 : List (List Nat) := [[w37,w49,w146,w219,w239,w240],[w37,w146,w219,w239,w240,w252],[w37,w146,w219,w239,w252],[w146,w166,w178,w219,w239,w240],[w114,w146,w178,w219,w239,w240],[w6,w49,w146,w178,w239,w240],[w143,w146,w178,w219,w239,w240],[w84,w146,w178,w219,w239,w240],[w146,w178,w217,w219,w239,w240],[w143,w146,w178,w219,w239,w252],[w84,w146,w178,w219,w239,w252],[w146,w178,w217,w219,w239,w252]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l5_26 : LevelN true n44_T 5 n44_d5_26 :=
  levelStep_fast (nl := 154) (nx := n44_x4) (hintWords 512 7 [0x134332c2a10dda00,0x13ddce92190c9c4e,0x480004f27cba5a4f,0x25e8c0f1108600,0x4b0ac5439cac3730,0x4c8cb314510c9a8a,0x97134872d]) n44_cfg n44_l4 n44_len4 rfl (by decide +kernel)
def n44_d5_27 : List (List Nat) := [[w146,w149,w178,w219,w239,w240],[w139,w146,w178,w219,w239,w240],[w146,w178,w180,w219,w239,w240],[w146,w178,w219,w234,w240],[w110,w146,w181,w225,w239,w240],[w96,w110,w146,w181,w239,w240],[w96,w146,w181,w239,w240],[w4,w110,w146,w219,w239,w240],[w40,w146,w181,w219,w239,w240],[w53,w146,w147,w219,w239,w240],[w53,w142,w146,w219,w239,w240],[w53,w146,w214,w219,w239,w240]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l5_27 : LevelN true n44_T 5 n44_d5_27 :=
  levelStep_fast (nl := 154) (nx := n44_x4) (hintWords 512 7 [0x26488ef340026619,0x270889b78260f81a,0x261369d22068352f,0x4d03c5a4d261309b,0x783c21188784202,0xf03c1e0f0784221,60]) n44_cfg n44_l4 n44_len4 rfl (by decide +kernel)
def n44_d5_28 : List (List Nat) := [[w55,w146,w181,w219,w239,w240],[w110,w146,w169,w219,w239,w240],[w53,w146,w158,w219,w239,w240],[w53,w146,w168,w169,w219,w239],[w3,w53,w146,w169,w219,w239],[w3,w53,w146,w219,w239],[w110,w146,w174,w219,w239,w240],[w110,w146,w219,w239,w240,w241],[w53,w110,w146,w225,w239,w240],[w53,w96,w110,w146,w239,w240],[w53,w96,w146,w219,w239,w240],[w53,w96,w146,w239,w240]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l5_28 : LevelN true n44_T 5 n44_d5_28 :=
  levelStep_fast (nl := 154) (nx := n44_x4) (hintWords 512 7 [0x159113500ca518a0,0x1066a411715a6aa1,0x4d83c3c00958ac56,0x844231188c44201,0x783c1e108c43c21,30]) n44_cfg n44_l4 n44_len4 rfl (by decide +kernel)
def n44_d5_29 : List (List Nat) := [[w53,w146,w200,w219,w239,w240],[w40,w53,w146,w219,w239,w240],[w53,w141,w146,w219,w239,w240],[w53,w83,w146,w219,w239,w240],[w53,w146,w213,w219,w239,w240],[w53,w55,w146,w219,w239,w240],[w53,w146,w149,w219,w239,w240],[w53,w139,w146,w219,w239,w240],[w144,w146,w181,w231,w239,w240],[w69,w144,w146,w181,w239,w240],[w69,w146,w181,w239,w240],[w78,w146,w181,w219,w239,w240]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l5_29 : LevelN true n44_T 5 n44_d5_29 :=
  levelStep_fast (nl := 154) (nx := n44_x4) (hintWords 512 7 [0x6919291e0063c01,0xec0420789a00337,0xf87c2110ce03a21,0x12b01074432a]) n44_cfg n44_l4 n44_len4 rfl (by decide +kernel)
def n44_d5_30 : List (List Nat) := [[w144,w146,w181,w209,w239,w240],[w22,w144,w146,w181,w239,w240],[w133,w146,w181,w219,w239,w240],[w85,w146,w181,w209,w239,w240],[w22,w85,w146,w181,w239,w240],[w28,w146,w181,w219,w239,w240],[w28,w146,w181,w209,w239,w240],[w22,w146,w181,w238,w240],[w14,w146,w181,w219,w239,w240],[w23,w146,w181,w219,w239,w240],[w9,w146,w181,w219,w239,w240],[w134,w146,w181,w219,w239,w240]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l5_30 : LevelN true n44_T 5 n44_d5_30 :=
  levelStep_fast (nl := 154) (nx := n44_x4) (hintWords 512 7 [0x4eca8029d3d83b39,0x14dee362b4ec3654,0x25d2ea35186c8e55,0x194729d23b192e97,0x8046532a753a9d,0x9e0f0841d]) n44_cfg n44_l4 n44_len4 rfl (by decide +kernel)
def n44_d5_31 : List (List Nat) := [[w146,w147,w181,w209,w239,w240],[w22,w146,w147,w181,w239,w240],[w79,w146,w181,w219,w239,w240],[w142,w146,w181,w209,w239,w240],[w22,w142,w146,w181,w239,w240],[w15,w146,w181,w219,w239,w240],[w26,w146,w181,w219,w239,w240],[w10,w146,w181,w219,w239,w240],[w146,w181,w209,w219,w235,w240],[w146,w181,w209,w235,w240],[w146,w181,w211,w219,w239,w240],[w146,w181,w209,w211,w239,w240]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l5_31 : LevelN true n44_T 5 n44_d5_31 :=
  levelStep_fast (nl := 154) (nx := n44_x4) (hintWords 512 7 [0x6df23a0dcf078fa,0x1683a024500840fb,0x9804029e8a03a02,0x2954a9552cf5f2d9,0x20d86c0402]) n44_cfg n44_l4 n44_len4 rfl (by decide +kernel)
def n44_d5_32 : List (List Nat) := [[w146,w176,w209,w219,w239,w240],[w52,w146,w209,w219,w239,w240],[w7,w146,w181,w209,w219,w239],[w6,w146,w181,w229,w239,w240],[w146,w149,w181,w209,w239,w240],[w139,w146,w181,w209,w239,w240],[w146,w181,w209,w234,w240],[w121,w146,w181,w229,w239,w240],[w17,w146,w181,w229,w239,w240],[w146,w181,w229,w232,w239,w240],[w44,w146,w181,w229,w239,w240],[w146,w176,w209,w229,w239,w240]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l5_32 : LevelN true n44_T 5 n44_d5_32 :=
  levelStep_fast (nl := 154) (nx := n44_x4) (hintWords 512 7 [0x70053e401409830,0x1a0041b8b8d84cfd,0x4fdf81d9f3f83afc,0x555035010086aa7,0x9813030101e809a,0x44cc892d041e33,0x2894319508a508]) n44_cfg n44_l4 n44_len4 rfl (by decide +kernel)
def n44_d5_33 : List (List Nat) := [[w146,w176,w209,w239,w240],[w52,w146,w209,w229,w239,w240],[w52,w146,w209,w239,w240],[w146,w181,w229,w239,w240,w255],[w5,w146,w181,w229,w239,w240],[w146,w181,w209,w226,w229,w240],[w146,w181,w209,w227,w229,w239],[w7,w146,w181,w209,w229,w239],[w7,w146,w181,w209,w239],[w17,w67,w146,w181,w239,w240],[w67,w146,w181,w232,w239,w240],[w67,w146,w181,w239,w240,w255]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l5_33 : LevelN true n44_T 5 n44_d5_33 :=
  levelStep_fast (nl := 154) (nx := n44_x4) (hintWords 512 7 [0xc00200130986504,0x51e8c52a2c246430,0x140a505000046c36,0x42e7c761a05a1450,0x241345a11a86817,0x5210546a1c329348,0x20a9347a2434ee77,0x5010080412090506,0x102]) n44_cfg n44_l4 n44_len4 rfl (by decide +kernel)
def n44_d5_34 : List (List Nat) := [[w146,w181,w197,w209,w239,w240],[w42,w146,w181,w209,w239,w240],[w146,w181,w209,w239,w251],[w127,w146,w181,w209,w239,w240],[w76,w146,w181,w209,w239,w240],[w146,w181,w232,w239,w240,w255],[w5,w146,w181,w232,w239,w240],[w146,w153,w181,w209,w239,w240],[w126,w146,w181,w209,w239,w240],[w146,w164,w181,w209,w239,w240],[w164,w181,w209,w239,w240],[w116,w146,w181,w209,w239,w240]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l5_34 : LevelN true n44_T 5 n44_d5_34 :=
  levelStep_fast (nl := 154) (nx := n44_x4) (hintWords 512 7 [0x44012f404c38650f,0x2a44c2654c45b426,0x980e1b19a2914a9,0x44d92ac0d81d56aa,0x3246a3404c48a45b,0x16cb74ca596e9436,0x25ea1e0ed351088,0xde2941]) n44_cfg n44_l4 n44_len4 rfl (by decide +kernel)
def n44_d5_35 : List (List Nat) := [[w116,w181,w209,w239,w240],[w44,w146,w181,w239,w240,w255],[w145,w146,w181,w209,w239,w240],[w86,w146,w181,w209,w239,w240],[w146,w148,w181,w209,w239,w240],[w140,w146,w181,w209,w239,w240],[w136,w146,w181,w219,w239,w240],[w81,w146,w181,w219,w239,w240],[w11,w146,w181,w219,w239,w240],[w138,w146,w181,w230,w239,w240],[w72,w138,w146,w181,w239,w240],[w72,w146,w181,w239,w240]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l5_35 : LevelN true n44_T 5 n44_d5_35 :=
  levelStep_fast (nl := 154) (nx := n44_x4) (hintWords 512 7 [0xc46e371bd383b41,0x4580e1b8a9da9a31,0x1a104098b8d84d18,0x45c34198c87412fc,0x4fcf2020c8687c68,0x1a0d068340096468,0xd068]) n44_cfg n44_l4 n44_len4 rfl (by decide +kernel)
def n44_d5_36 : List (List Nat) := [[w16,w146,w181,w219,w239,w240]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l5_36 : LevelN true n44_T 5 n44_d5_36 :=
  levelStep_fast (nl := 154) (nx := n44_x4) (hintWords 2 64 []) n44_cfg n44_l4 n44_len4 rfl (by decide +kernel)
def n44_d5 : List (List Nat) := (((((n44_d5_0 ++ n44_d5_1) ++ (n44_d5_2 ++ n44_d5_3)) ++ ((n44_d5_4 ++ n44_d5_5) ++ (n44_d5_6 ++ (n44_d5_7 ++ n44_d5_8)))) ++ (((n44_d5_9 ++ n44_d5_10) ++ (n44_d5_11 ++ n44_d5_12)) ++ ((n44_d5_13 ++ n44_d5_14) ++ (n44_d5_15 ++ (n44_d5_16 ++ n44_d5_17))))) ++ ((((n44_d5_18 ++ n44_d5_19) ++ (n44_d5_20 ++ n44_d5_21)) ++ ((n44_d5_22 ++ n44_d5_23) ++ (n44_d5_24 ++ (n44_d5_25 ++ n44_d5_26)))) ++ (((n44_d5_27 ++ n44_d5_28) ++ (n44_d5_29 ++ (n44_d5_30 ++ n44_d5_31))) ++ ((n44_d5_32 ++ n44_d5_33) ++ (n44_d5_34 ++ (n44_d5_35 ++ n44_d5_36))))))
theorem n44_l5 : LevelN true n44_T 5 n44_d5 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append n44_l5_0 n44_l5_1) (LevelN_append n44_l5_2 n44_l5_3)) (LevelN_append (LevelN_append n44_l5_4 n44_l5_5) (LevelN_append n44_l5_6 (LevelN_append n44_l5_7 n44_l5_8)))) (LevelN_append (LevelN_append (LevelN_append n44_l5_9 n44_l5_10) (LevelN_append n44_l5_11 n44_l5_12)) (LevelN_append (LevelN_append n44_l5_13 n44_l5_14) (LevelN_append n44_l5_15 (LevelN_append n44_l5_16 n44_l5_17))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append n44_l5_18 n44_l5_19) (LevelN_append n44_l5_20 n44_l5_21)) (LevelN_append (LevelN_append n44_l5_22 n44_l5_23) (LevelN_append n44_l5_24 (LevelN_append n44_l5_25 n44_l5_26)))) (LevelN_append (LevelN_append (LevelN_append n44_l5_27 n44_l5_28) (LevelN_append n44_l5_29 (LevelN_append n44_l5_30 n44_l5_31))) (LevelN_append (LevelN_append n44_l5_32 n44_l5_33) (LevelN_append n44_l5_34 (LevelN_append n44_l5_35 n44_l5_36))))))
def n44_x5 := toC16 n44_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_len5 : 433 = n44_d5.length := by decide +kernel
def n44_d6_0 : List (List Nat) := [[w97,w146,w181,w219,w239,w240],[w97,w146,w181,w239,w240],[w103,w146,w181,w219,w239,w240],[w107,w146,w208,w219,w239,w240],[w107,w122,w146,w181,w219,w239,w240],[w68,w107,w146,w181,w219,w239,w240],[w107,w132,w146,w181,w219,w239,w240],[w77,w107,w146,w181,w219,w239,w240],[w107,w146,w181,w219,w239,w240,w250],[w1,w107,w146,w181,w219,w239,w240],[w46,w107,w146,w219,w239,w240],[w53,w107,w146,w219,w239,w240]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l6_0 : LevelN true n44_T 6 n44_d6_0 :=
  levelStep_fast (nl := 433) (nx := n44_x5) (hintWords 256 8 [0x302020603020205,0x1f1cb51b1b1d0319,0x1d03031d19191c1f,0x31db61919030319,0x321031d0320031e,0xb81d19190319b71d,0x201dbb20bab91e1e,0x1ebc191919191919,0x191920bfbe20bd1e,0x20191920c0191e1e,0x220a08231ec11e20,0xc2220101220f2419,0x191d0202c302b81d,0xc519c41c1f1f1c22,0x2222192219c61922,0x1a192228222219c7,0x19c4191919c81a19,0xcb2a1a1aca1ac919,0x1d020505020203cc,0x1d02051a1905191a,0x1bbc07231b1b22cd,0xa1a1923ce191ac5,0x1c29191a2bbe0cbd,0x1c1fbf0d191a1c2b,0x1a03191a2c19062a,0x2020305191a2acf,0x3d0cd03c6191902,0x2219d11a1a2c1924,0x101191923191a2a,0x221b1b22c0b61901,0x22222d192e2d]) n44_cfg n44_l5 n44_len5 rfl (by decide +kernel)
def n44_d6_1 : List (List Nat) := [[w107,w146,w219,w239,w240,w253],[w107,w146,w181,w209,w219,w239,w240],[w107,w146,w181,w209,w239,w240],[w22,w107,w146,w181,w239,w240],[w6,w107,w146,w181,w219,w239,w240],[w8,w107,w146,w181,w219,w239,w240],[w122,w146,w181,w208,w219,w239,w240],[w122,w181,w208,w219,w239,w240],[w68,w181,w208,w219,w239,w240],[w132,w146,w181,w208,w219,w239,w240],[w1,w146,w181,w208,w219,w239,w240],[w146,w178,w208,w219,w239,w240]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l6_1 : LevelN true n44_T 6 n44_d6_1 :=
  levelStep_fast (nl := 433) (nx := n44_x5) (hintWords 256 8 [0x1c29c71919192b19,0x2c1a2a292f191c19,0x1ad527271ad4d3d2,0x2261d19d6191929,0xd0261a19d8d71d02,0xd926262426232603,0x1b1b22b81d2626da,0x2626cb3426353422,0x22dd2622cedcdb26,0x250302030326d222,0x3030303020302de,0x2206250525030322,0xcc38253938221b1b,0x1925d32222252525,0x21a19e1e0191fdf,0x171a19191fe2191d,0x3d0619192c3d06c1,0x2023de33d05042c,0x219192c21193d3e,0x42105042c020402,0x3e0204022121e421,0x241a19e60404e521,0x1924e8191c412fe7,0x19193f191a23e4e3,0x3f1b1b3f1a0000e9,0x3f3f43441a43]) n44_cfg n44_l5 n44_len5 rfl (by decide +kernel)
def n44_d6_2 : List (List Nat) := [[w146,w181,w195,w219,w239,w240],[w146,w181,w203,w219,w239,w240],[w146,w181,w208,w209,w219,w239,w240],[w146,w181,w208,w209,w239,w240],[w22,w146,w181,w208,w239,w240],[w6,w146,w181,w208,w219,w239,w240],[w8,w146,w181,w208,w219,w239,w240],[w146,w181,w187,w219,w239,w240],[w146,w181,w192,w219,w239,w240],[w34,w61,w146,w219,w239,w240],[w34,w122,w146,w181,w219,w239,w240],[w34,w122,w181,w219,w239,w240]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l6_2 : LevelN true n44_T 6 n44_d6_2 :=
  levelStep_fast (nl := 433) (nx := n44_x5) (hintWords 512 7 [0x100c020200834c9,0x68080501010042c,0x6c361d0206834e9,0x103a1c0f87c38ea,0x247e070d3280845,0xfc002c1f8f87c24,0xfc7e1a118407e00,0x7404020e8687e1a,0x3ac381f0f8707e1a,0x3947e461f8fdd83f,0x8041d0d3b4341d,0xd84ccb0206dd636,0xd8463f738984826,0xd86cee1b0747e3f,0xfc361b1f86dd83f,0x1008041a0d46c34,0xfc0804010100404,0x184a4712b300804,0x6c7e3f1f91c0a25,0x687039238e07e1b,0x9ccef0d0683e19,0x3c0341a0f87c3848,0x7404050100c3e1c,0x680a04010140405,0x6c361d0286834f1,0x143a1c0f87c38f2,0x8c1022798683a05,0x8c00237a0f87c0a,0x69ea1a1f8404600,0x3d8341a118684623,0x70461a0e808041d,0x8c9249118703e1f,0x6590190d3e046f7,0x3e4321a0cbcc3419,0x6432fb25065f419,0x15fcfd2592c58fc,0x64341d0100c0402,0x8040202bfdf83d,0xf40402028107a19,0x3fc33001e8647c3d,0x4087a3d808140a05]) n44_cfg n44_l5 n44_len5 rfl (by decide +kernel)
def n44_d6_3 : List (List Nat) := [[w34,w68,w146,w181,w219,w239,w240],[w34,w68,w181,w219,w239,w240],[w34,w132,w146,w181,w219,w239,w240],[w34,w77,w146,w181,w219,w239,w240],[w34,w146,w181,w219,w239,w240,w250],[w1,w34,w146,w181,w219,w239,w240],[w34,w146,w171,w219,w239,w240],[w34,w146,w178,w219,w239,w240],[w4,w34,w146,w219,w239,w240],[w34,w146,w181,w209,w219,w239,w240],[w34,w146,w181,w209,w239,w240],[w22,w34,w146,w181,w239,w240]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l6_3 : LevelN true n44_T 6 n44_d6_3 :=
  levelStep_fast (nl := 433) (nx := n44_x5) (hintWords 512 7 [0xb0421a0c8084203,0x104203108840aff,0xb07c21010140421,0x140a057f8644219,0x4104221818840a21,0x6c3623830140b05,0x8a0e190d3d03622,0xac321a1488c3419,0x703e190d070521c,0x804040d00c3241,0x14321916065ea1a,0x6495080c8143205,0x687e1a110640b09,0x8c361b11bc40000,0x404322c218688843,0x12832230cc283303,0x68802311864330b,0x661a1986064322c,0x7038f60d0a4322b,0x6a201a87c3a0902,0x660a1d010086c1d,0xd84426028da121a,0x6c461d1b4446c3f,0x9868361a8d0461b,0xda242383899fa36,0x80a05870d84623,0x140a05028140405,0x11c0625028144605,0x11c361b0d88c4604,0x9470471c8e1ee23,0x43c8e2311895fc47]) n44_cfg n44_l5 n44_len5 rfl (by decide +kernel)
def n44_d6_4 : List (List Nat) := [[w6,w34,w146,w181,w219,w239,w240],[w8,w34,w146,w181,w219,w239,w240],[w146,w159,w181,w219,w239,w240],[w146,w167,w181,w219,w239,w240],[w146,w181,w219,w239,w242],[w61,w122,w146,w181,w219,w239,w240],[w61,w132,w146,w181,w219,w239,w240],[w1,w61,w146,w181,w219,w239,w240],[w53,w61,w146,w219,w239,w240],[w61,w146,w181,w209,w219,w239,w240],[w61,w146,w181,w209,w239,w240],[w22,w61,w146,w181,w239,w240]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l6_4 : LevelN true n44_T 6 n44_d6_4 :=
  levelStep_fast (nl := 433) (nx := n44_x5) (hintWords 512 7 [0x834190d07e261a,0x64341f8a06a0c1d,0x100406013e0361a,0xc58060cbe43219,0x6c3a060c8180402,0x64381f0f8722a1b,0x740c060ec583206,0x91f4191f8244807,0x4022407888322c,0x90321d010083a24,0x6448190e07c3e1c,0x9049181245c4824,0x46432fb0c8643219,0xb0ac568d0b0aa55,0x154aa190f87c822f,0x46c32562b0643219,0x1563b1c178643219,0x1543e550fc78aa56,0x46408042b07cac1f,0x6832588d0fdf857,0x6832220e07c811f,0x4323f0c8903320,0xb4481b0d8922c01,0xb45a190cc6c5c19,0x983a19908644824,0xd239170d8740402,0x884c3f1301a442c,0x6c48240e89a4626,0x98691812098361b,0x9868341309a3a35,0x923f2592099fa26,0x80c02030184824,0x104a06030900c06,0xe0481b0d8900625,0xe0702512c787225,0x482412bf84a25]) n44_cfg n44_l5 n44_len5 rfl (by decide +kernel)
def n44_d6_5 : List (List Nat) := [[w6,w61,w146,w181,w219,w239,w240],[w8,w61,w146,w181,w219,w239,w240],[w122,w146,w181,w202,w219,w239,w240],[w65,w122,w146,w181,w219,w239,w240],[w68,w122,w146,w181,w239,w240],[w121,w146,w181,w219,w239,w240],[w89,w122,w146,w181,w219,w239,w240],[w89,w146,w181,w219,w239,w240],[w122,w146,w181,w219,w239,w240,w248],[w122,w132,w146,w181,w219,w239,w240],[w122,w132,w181,w219,w239,w240],[w77,w122,w146,w181,w219,w239,w240]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l6_5 : LevelN true n44_T 6 n44_d6_5 :=
  levelStep_fast (nl := 433) (nx := n44_x5) (hintWords 512 7 [0x6a4e2c0c87e4c19,0x4a0321c0f8740419,0x18341d0e07c321f,0x80804010107a21,0x80402014003a19,0x844202014a45802,0xf9fe2c2e976541d,0x6832090ecb2562c,0x70141d03874321a,0x178bc1d038703e1f,0x8580a010200e5e,0x83b2d1f1783b2a,0x64341a0c8081408,0x28040205008152e,0x28381f0f8700e1d,0x17a625e9817a5f2a,0x180140a99178145e,0x80e0e0f95cba5e,0xf83a029786c0409,0x836020380a663e,0x1607c1b0d9780e3e,0xf80402038f47a58,0x858082f178143e,0x1787c2c]) n44_cfg n44_l5 n44_len5 rfl (by decide +kernel)
def n44_d6_6 : List (List Nat) := [[w77,w122,w181,w219,w239,w240],[w122,w146,w181,w219,w239,w240,w250],[w1,w122,w146,w181,w219,w239,w240],[w122,w146,w178,w181,w219,w239,w240],[w122,w146,w178,w219,w239,w240],[w53,w122,w146,w181,w219,w239,w240],[w53,w122,w146,w219,w239,w240],[w122,w146,w181,w219,w239,w240,w253],[w4,w122,w146,w181,w219,w239,w240],[w122,w146,w181,w209,w239,w240],[w8,w122,w146,w181,w219,w239,w240],[w68,w146,w181,w191,w219,w239,w240]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l6_6 : LevelN true n44_T 6 n44_d6_6 :=
  levelStep_fast (nl := 433) (nx := n44_x5) (hintWords 512 7 [0xf804021e8f41063,0x190c81b0d8285807,0x2c040206838bc5e,0x7668190e07c3a02,0x4c036190d0683219,0x4e0af3780b8e6d35,0x4ac333a9c8640000,0x4b4361b0d978bc00,0x4ec86442210e625e,0x178bd2b00000013c,0x68005e9f4f40338,0x68323d1e874353f,0x50035381e8f4321a,0x401381e8f6821a,0x178361b2f0065801,0x40201168b85c2d,0x683a012f178bd2c,0x50c32020e8f6841a,0x80502a2d103a19,0x6cbc5e130d86c26,0x6cbc5e338b0361b,0xd46a34991783a1b,0x17a662c0e8745834,0x7e8c1f01008bc5e,0x14042101868581d,0x840421]) n44_cfg n44_l5 n44_len5 rfl (by decide +kernel)
def n44_d6_7 : List (List Nat) := [[w68,w117,w146,w181,w219,w239,w240],[w67,w146,w181,w219,w239,w240],[w68,w146,w155,w181,w219,w239,w240],[w146,w155,w181,w219,w239,w240],[w68,w146,w181,w219,w239,w240,w243],[w68,w132,w146,w181,w219,w239,w240],[w68,w132,w181,w219,w239,w240],[w68,w77,w181,w219,w239,w240],[w1,w68,w146,w181,w219,w239,w240],[w46,w68,w146,w181,w239,w240],[w68,w146,w178,w181,w219,w239,w240],[w68,w146,w178,w219,w239,w240]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l6_7 : LevelN true n44_T 6 n44_d6_7 :=
  levelStep_fast (nl := 433) (nx := n44_x5) (hintWords 512 7 [0x740405010b03205,0x683419040b03a2c,0x7c3807160285819,0x28ce2c050b0381f,0x74140a3399cce1d,0xb00407338b25209,0x8120203874041d,0x6834191619c0f29,0x804070101e8e19,0x703e1f0e0285807,0x524ce073399e9007,0x2c3e69a501c0e07,0x74362c04974045d,0x1a8134b1601c7c02,0x84b0580d86c0e3e,0x285802038087c21,0x1c0e673399c7c07,0xb0041b01028043e,0x190c82c0d86cce0a,0xb05802010284221,0x28ce67338f81407,0x7c38022e82c7c0a,0x8432210c874325d,0x5344202015304221,0x74421901008425d,0x859a6b35d203a19,0x869c3e1f0844221,0x6834190c8b29e19,0x740503725405819,0x152a7000d351,0x19c012b0cd52a619,0x10c88442199c361b,0x19c0000004aead55,0x566b001a955c0067,0xad0000067]) n44_cfg n44_l5 n44_len5 rfl (by decide +kernel)
def n44_d6_8 : List (List Nat) := [[w53,w68,w146,w181,w219,w239,w240],[w53,w68,w146,w219,w239,w240],[w68,w146,w181,w219,w239,w240,w253],[w4,w68,w146,w181,w219,w239,w240],[w68,w146,w181,w209,w239,w240],[w6,w68,w146,w181,w239,w240],[w8,w68,w146,w181,w219,w239,w240],[w106,w132,w146,w181,w219,w239,w240],[w132,w146,w181,w205,w219,w239,w240],[w33,w132,w146,w181,w219,w239,w240],[w64,w132,w146,w181,w219,w239,w240],[w121,w132,w146,w181,w219,w239,w240]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l6_8 : LevelN true n44_T 6 n44_d6_8 :=
  levelStep_fast (nl := 433) (nx := n44_x5) (hintWords 512 7 [0x8442211606ab61a,0x8442190d0683202,0x574355c0d5484201,0x40152008844221,0x19c361b338065801,0x4032c168b85c2d,0x57802013399cce01,0x68342c0e07c321a,0x66c01910808435f,0x64341d01584582c,0x986c36130080504,0x1783a1b0d86cce67,0x19c3a1b0d86cce67,0x415ca341a8d46949,0x19ccf4b0ed883a1d,0x80467338844267,0x70ba1c34870ba5d,0x844364b1974ba5d,0x12004020100aca5d,0x70d25d0e5283a48,0x568ba691f0fa0ce6,0xb03f660f9b8dd5e,0x1c46230e07c045d,0x5a833692c5a18b67,0x3d04422b58903569,0x5bad8191fdb6d81a,0x5bc7c1d03cbcc602]) n44_cfg n44_l5 n44_len5 rfl (by decide +kernel)
def n44_d6_9 : List (List Nat) := [[w75,w132,w146,w181,w219,w239,w240],[w75,w146,w181,w219,w239,w240],[w77,w132,w146,w181,w219,w240],[w132,w146,w181,w219,w239,w240,w249],[w0,w132,w146,w181,w219,w239,w240],[w132,w146,w181,w219,w239,w240,w250],[w1,w132,w146,w181,w219,w239,w240],[w132,w146,w171,w181,w219,w239,w240],[w46,w132,w146,w181,w219,w239,w240],[w132,w146,w181,w219,w239,w240,w253],[w4,w132,w146,w181,w219,w239,w240],[w132,w146,w181,w209,w219,w240]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l6_9 : LevelN true n44_T 6 n44_d6_9 :=
  levelStep_fast (nl := 433) (nx := n44_x5) (hintWords 512 7 [0x1c3a071601c3602,0x640e0201026e03e,0x814070e864341a,0x74381f0f8700e02,0x1cce67338740e07,0x6c3602038283a07,0x1bc583e0d86ee22c,0x1c036583807cb06f,0x5d0b01fb99c4e372,0x6c3672ba9c0b070,0x5d8381fb986ce271,0x5e434190cde2ee19,0x83419bd86af41a,0x703e1a0cdf07c1d,0x602fe58bf068357d,0x61033830c86f0581,0x2437870d0670d85,0x1ede2c010080407,0x6205970010080e02,0x166960703ccc5989,0x1c377c0381ef259,0x3e280e59]) n44_cfg n44_l5 n44_len5 rfl (by decide +kernel)
def n44_d6_10 : List (List Nat) := [[w132,w146,w181,w209,w240],[w6,w132,w146,w181,w219,w239,w240],[w77,w146,w181,w193,w219,w239,w240],[w77,w112,w146,w181,w219,w239,w240],[w77,w125,w146,w181,w219,w239,w240],[w125,w146,w181,w219,w239,w240],[w77,w146,w181,w219,w239,w240,w244],[w1,w77,w146,w181,w219,w239,w240],[w77,w146,w171,w181,w219,w239,w240],[w46,w77,w146,w181,w219,w239,w240],[w77,w146,w181,w219,w239,w240,w253],[w4,w77,w146,w181,w219,w239,w240]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l6_10 : LevelN true n44_T 6 n44_d6_10 :=
  levelStep_fast (nl := 433) (nx := n44_x5) (hintWords 512 7 [0x5badb6bb506c361b,0x1d718020380b176f,0x47e0ee7671d6e972,0x1671990c7e3b1b6f,0x64b22592cddaea59,0x164b387c09672993,0x6603f970f9672d95,0xf8381f0e80b3599,0x6446220d0b31458,0x5c4142c0166c142c,0x8100a010b0360a,0x1c142c0c8683419,0x703e1f0e0280402,0x178bc5e2f5c4580a,0x6ce2643887cc80a,0xb338190f870e271,0xb0359d0d0643419,0xf8041d0c86b3c1b,0x68342c0e07c321a,0x67421916680c99f,0x6435a30de88582c]) n44_cfg n44_l5 n44_len5 rfl (by decide +kernel)
def n44_d6_11 : List (List Nat) := [[w6,w77,w146,w181,w219,w239,w240],[w146,w171,w181,w219,w239,w240,w250],[w46,w146,w181,w219,w239,w240,w250],[w146,w178,w181,w219,w239,w240,w250],[w146,w178,w219,w239,w240,w250],[w53,w146,w181,w219,w239,w240,w250],[w53,w146,w219,w239,w240,w250],[w146,w181,w209,w219,w239,w240,w250],[w146,w181,w209,w239,w240,w250],[w22,w146,w181,w239,w240,w250],[w146,w181,w216,w219,w239,w240],[w146,w181,w219,w237,w239,w240]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l6_11 : LevelN true n44_T 6 n44_d6_11 :=
  levelStep_fast (nl := 433) (nx := n44_x5) (hintWords 512 7 [0x6f4a2c1607f481f,0x1907c1c0f8083ba6,0x743419d38643e19,0x6833a80d07c3402,0x643e190e07cd602,0x6ac34190d06755a9,0x10ce0432210c861b,0x64881921910f7aa,0x8800d69ecf7ac,0x1ec367b0deb8887b,0x6bc341f0d110e41b,0x1ef541a0c86833aa,0xb85a2dd80685c1a,0x7627b3d8b4e02d,0x1c8367b0d9ec022e,0x7419b20f87c3a2e,0x1eeea1bd98086a02,0x1ec68701a0d46834,0x301836130d84c7b,0x6d46a7bda0d46a1d,0xd4e41b3d86cf61b,0x8180206030f60c,0xe01c381c8e0700c,0x1ec8e2523894f67b,0x3004390686cf61b,0x643e57160301c02,0x6c75a0c0e868321a,0xb6c1b0d874181f,0x15c180c0e8081a0c,0x160587b38024f607,0x68321a0c9603e58,0x83a7b3deb8f7ab,0x1ecf7b53decc041d,0x1ec30723d854f61f,88]) n44_cfg n44_l5 n44_len5 rfl (by decide +kernel)
def n44_d6_12 : List (List Nat) := [[w146,w181,w215,w219,w239,w240],[w146,w181,w219,w236,w239,w240],[w1,w146,w171,w181,w219,w239,w240],[w1,w46,w146,w181,w219,w239,w240],[w1,w146,w178,w181,w219,w239,w240],[w1,w146,w178,w219,w239,w240],[w1,w53,w146,w181,w219,w239,w240],[w1,w53,w146,w219,w239,w240],[w1,w146,w181,w209,w219,w239,w240],[w1,w146,w181,w209,w239,w240],[w1,w22,w146,w181,w239,w240],[w146,w181,w199,w219,w239,w240]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l6_12 : LevelN true n44_T 6 n44_d6_12 :=
  levelStep_fast (nl := 433) (nx := n44_x5) (hintWords 512 7 [0x641a1d01034040b,0x6e36e1d06868321a,0xb721b0d8741a1f,0x1a41a0d0e808180d,0x190e573051c81071,0x1c8e41a0c8683264,0x83a020eeece5ba,0x1c83fbc391e4f272,0x64c8720c1ece415,0x6f8341c0f8643fbd,0x64821c0e808341f,0x64341a0c8643fbf,0x1c4864322700381f,0x440c9138219,0x1ec88720d86ce5b7,0x110e5c02190c8843,0x1c8e444219c8e443,0x6834190d07f841a,0x10780410e6e83619,0x1c45a1a1770c342d,0x6ce472dc004022e,0x1ec5dbb390b8361b,0xb45c2d208b4e5c0,0x1c8e42e169c8e42d,0x804350e87f881f,0xd06a340687c381d,0x7146a261b0d84c71,0xd4e41b0d9c83a35,0xd068351a1caec7b,0xd01a0d1a0d4e472,0x81a0d011c8e435,0x1c84a47238941638,0x6f0e4390d86c3672,0xe01a0d390341839,0xe07272390e07039,0x18322c0c864e472,0x100404010100819,0x7183219020b00a02,0x6c37c7020080404,0x13901c0f87c382c]) n44_cfg n44_l5 n44_len5 rfl (by decide +kernel)
def n44_d6_13 : List (List Nat) := [[w41,w146,w181,w219,w239,w240],[w58,w146,w181,w219,w239,w240],[w53,w146,w171,w219,w239,w240],[w146,w171,w181,w209,w239,w240],[w8,w146,w171,w181,w219,w239,w240],[w146,w165,w181,w219,w239,w240],[w115,w146,w181,w219,w239,w240],[w146,w181,w184,w219,w239,w240],[w46,w146,w178,w219,w239,w240],[w46,w146,w181,w209,w239,w240],[w6,w46,w146,w181,w239,w240],[w8,w46,w146,w181,w219,w239,w240]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l6_13 : LevelN true n44_T 6 n44_d6_13 :=
  levelStep_fast (nl := 433) (nx := n44_x5) (hintWords 512 7 [0x140405020080619,0x724361bbc0140402,0x1432190e07c3e1c,0xb2f005e5f283205,0x4020f01007982c,0x802020091c0401,0x7c3e1c000640202,0x64020100c20321c,0x20c0201418650619,0x3d0bce0d00403cd,0x64001901004041a,0x6d06010c86795c6,0x20c5a19170b4021b,0x4244c26e5f204c01,0x6d0683010090779,0x6d068343098361b,0x986a34e6a0c4c1b,0x20d0626130744c34,0x10321fe78640402,0x180c1a0d068581a,0x8062c43a1cb65b,0x80406030080406,0x70582c0d86fa006,0x744381f0f8b03e1c,0x1435d30301ba41a,0x80603030080403,0x6c377b0c80d6e02,0x68341c0f87c39d4,0x2246e3701d300603,0x699e03eb06baa89,0x21a9a001675c597b,0x8200200000019e,0x2180000000004a00,0x400128690c1a,0x76038010d0000402,0x381cec87c3e1f,0x237b60000003b486,0x23c21d50d7443486,0x10c001b0da180019,0x53801dc0c90c3444,0x640219010000419,0x7486ddd000010c19,0x6d0c860100bac36,0x6d0c8641864361b,0xd86a34ed2186c1b,0x21af81def0d9a034,0x90c860e8646c19,0x64388e0e1acd602,0x64d6480c9afbe1c,0x891d30100bc06b,0x711c480e76c9002,0x1ac341ff086891dd,2]) n44_cfg n44_l5 n44_len5 rfl (by decide +kernel)
def n44_d6_14 : List (List Nat) := [[w146,w181,w204,w219,w239,w240],[w37,w146,w181,w219,w239,w240],[w49,w146,w181,w219,w239,w240],[w146,w181,w219,w239,w252],[w53,w146,w178,w219,w240],[w146,w178,w219,w239,w240,w253],[w6,w146,w178,w181,w219,w239,w240],[w146,w178,w204,w219,w239,w240],[w37,w146,w178,w219,w239,w240],[w49,w146,w178,w219,w239,w240],[w146,w178,w219,w239,w240,w252],[w146,w178,w219,w239,w252]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l6_14 : LevelN true n44_T 6 n44_d6_14 :=
  levelStep_fast (nl := 433) (nx := n44_x5) (hintWords 512 7 [0x4d432240c8b03219,0x10363f0d8fc7e2c,0x83a3f1f8b00a1b,0x707e09040fc5802,0x88323f1f8703e1f,0x6c362302811d01b,0x2410230e808041d,0x3a0321c0f87c3823,0x644623a84d83219,0x8c4619f108c47dc,0x80010f18b0581d,0x40019000000002,0x703e1f0e0000402,0x190e8021419,0x740000432180000,0x4dc330b0c8643219,0x194ca6532d45148a,0x22914190f87c3e1f,0x194ca6532994ca19,0x194864332994ca65,0x2283e65451951465,0x68ca6532995141f,0x6800010d868341a,0x244341a488692090,0x24925380c8643219,0x2483293e06a92752,0x24c32190ca4c3292,0x7883292f22492619,0x67cc1a0d7948843,0x198381c219943865,0x3400f3994ca94,0x25436650d994ca65,0x6832190ffa03219,0x7c3a02f486c321a,0x7a83219f2774001c,0xfc7f559d8644819,0x7ac32191f867d423,0xfc361b1fd500000,0x647e3f219108843,0x7b000009d0ffd422,0x11088431186c3623,0x55a78190cfa83243,0x644619f68644623,0x4e846230c867dfee,0x3200007c6a9f0,0x1108843000000086,0x3357007b43243,0x2183219430640000,0x11087ee0cfc80000,0x67e844227cc8644,0x10c86430c90c8665,0x1111443329948666,0x194ca0022003ea8a,0x25436650d994ca65,0x67de190c8643219,0x194ca65ac229153d,0x22833f722113ec65,0x19886650c994328a,0x195146545194ca43,0x194ca654511115f8,0x65]) n44_cfg n44_l5 n44_len5 rfl (by decide +kernel)
def n44_d6_15 : List (List Nat) := [[w56,w146,w178,w219,w239],[w6,w146,w178,w219,w239,w240],[w146,w169,w181,w219,w239,w240],[w110,w146,w181,w219,w239,w240],[w146,w174,w181,w219,w239,w240],[w4,w53,w146,w219,w239,w240],[w6,w53,w146,w181,w219,w239,w240],[w53,w146,w169,w219,w239,w240],[w53,w110,w146,w219,w239,w240],[w53,w146,w174,w219,w239,w240],[w53,w146,w219,w239,w240,w241],[w6,w53,w146,w219,w239,w240]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l6_15 : LevelN true n44_T 6 n44_d6_15 :=
  levelStep_fast (nl := 433) (nx := n44_x5) (hintWords 1024 6 [0x10c4310c4310c43,0x198431f07c10c65,0x64190646619866,0x199591f07c4f819,0x1f07c0646619866,0x198661981919819,0x7e4441987c1987c,0x64447ec197e844,0x6c1b2689a00043,0x7f09a1101b,0x7c8001104356800,0x9a10c44005e4,0x2689a0000000043,0x681a0682c0683f,0xc2c0902422088,0x740606c1b0901b,0x24080902c00802,0xb01f0701c0b024,0x90240901c07c1f,0x6c2200c2306824,0x7f41d0192006c1b,0x7fc1d7f80200802,0x7c1c0880902022,0x4801a0681a0701f,0x69ce088220c431,0x88228001a08822,0x68d10b2010b01d,0x40f0040100402,0x8020000106802,0x41c07c1f07001,0x20c0120c1a00401,0x66020649f27801,0x256040040106603,0x68650649506c1b,0x2541c0709506600,0x641a07e0506895,0x7c02120190681a,0x681a790480041c,0x901a818228181a,0x9024220880683f,0x6c245740100607,0xb82d0b6080901b,0x90240b60a0ba09,0x681a8181a81824,0x6a0c0881a82c1a,0x4018354108c1a,0x6c228420f83801,0xb42e0b82d0881b,0x8822088220c431,0x41a0040182c1a,0x8454120c1a00401,0x4830041a57612,0xb42e0b82d00401,0x2541a8301a00483,0xb49f0b41a0b42d,0x254958502e0ba13,0x42e006150b82d,0x6c9506c9525495,0x682e8581a06865,0x42d8602e85c2e,0x4012681b06c9a,0xb42e001e400448,0x49a0b82d57801,0x2689a004010042d]) n44_cfg n44_l5 n44_len5 rfl (by decide +kernel)
def n44_d6_16 : List (List Nat) := [[w144,w146,w181,w219,w239,w240],[w85,w146,w181,w219,w239,w240],[w146,w181,w209,w219,w239,w240,w253],[w146,w181,w209,w239,w240,w253],[w22,w146,w181,w239,w240,w253],[w146,w181,w218,w219,w239,w240],[w146,w181,w219,w238,w239,w240],[w146,w147,w181,w219,w239,w240],[w142,w146,w181,w219,w239,w240],[w146,w181,w214,w219,w239,w240],[w146,w181,w219,w235,w239,w240],[w4,w146,w181,w209,w219,w239,w240]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l6_16 : LevelN true n44_T 6 n44_d6_16 :=
  levelStep_fast (nl := 433) (nx := n44_x5) (hintWords 1024 6 [0x181c070030ac1a,0x86802008028641d,0x8701b06d7d86c1d,0x681a038290a40b,0xa4296817f0ec3b,0x1001a87a1d069e5,0xb01c0701c0bc06,0xb01d008020b003,0xbc1f03a1f06c1b,0x682c02c2f0bc19,0x600a22881a0681a,0x7982f07c2f0bc2c,0x741c07e218801a,0x81d04a220681a,0x195810d8d200836,0x880360da1d0d434,0xd0260d03419465,0xd035048120d066,0x1946588c360d81d,0x989506c6506c65,0x48020481219412,0xe43811cd304802,0x194658844711e1e,0xe0140e0250e038,0x6e2411c6519465,0x941306c6506c65,0xb2250b01d068d4,0x480207c840481d,0x69e70681205002,0x8981b06c1d0481a,0x481d0081304802,0x68d5290a421012,0x195820b2270b17d,0x194001940007c43,0x68651944319810,0x81d10c4306865,0x1949725c650081d,0x194650546506a24,0x194650606525465,0x64190642f19443,0xb1850b1440642c,0x101c0704010040,0x8020741c0142c,0x2c2c06c1b8a02c,0x8a6020640e10040,0x1404070290662a,0x6101d008020741c,0xac2b02e2b06c1b,0x61961514190640e,0x66030642b0ada2,0x750c0662d8b02b,0x441d04c2c8b82c,0x64130640204c02,0x6c1b0741306604,0x74020481300a2f,0x6110d0648e04c13,0x27da32542c8c02c,0x4950049503c2d,0xb4952541925419,0x8c402074020742d,0x25419254958c895,0xb4950606525415,0x826074198cc19,0x138c41b07402]) n44_cfg n44_l5 n44_len5 rfl (by decide +kernel)
def n44_d6_17 : List (List Nat) := [[w4,w146,w181,w209,w239,w240],[w4,w22,w146,w181,w239,w240],[w146,w181,w209,w219,w229,w239,w240],[w146,w181,w219,w229,w239,w240],[w17,w146,w181,w209,w219,w239,w240],[w17,w146,w181,w219,w239,w240],[w146,w181,w209,w219,w232,w239,w240],[w19,w146,w181,w209,w219,w239,w240],[w146,w181,w209,w219,w239,w240,w255],[w6,w146,w181,w209,w239,w240],[w121,w146,w181,w209,w239,w240],[w146,w181,w209,w229,w239,w240]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l6_17 : LevelN true n44_T 6 n44_d6_17 :=
  levelStep_fast (nl := 433) (nx := n44_x5) (hintWords 1024 6 [0x27c348b0268a426,0x25495074268d026,0x8c8950981b06c1b,0x255874382619426,0xd0340983425495,0x81304c0204c13,0x44388b4258a825,0x48252541b06c95,0x43c2504c1325413,0xe0380943825495,0x8d5880741d0b01d,0x81b0081b02636,0x35e370d00900808,0x2808020080b02c,0x206a1a86a0b02c,0x641a0642c065de,0x206a1a81a0b01a,0x20020200206c6a,0x8088e0080206a,0xb0020246a02002,0x7c1f0b01f0701c,0x6c020081b0201c,0x741d0741d02402,0x681901c1d02589,0x802024090641a,0x24080081b02463,0x3601c07c1f07002,0x18c095880902522,0x740918c6318c63,0x81b040360741a,0x81b03c0f0081b,0x74260741906c02,0xd0160601f0d010,0xd40206c0206c35,0xd83609a3a0d639,0x6c1b06c9a26826,0x6c1b2689a2981c,0x8e00200a3b26835,0x120350d09a6281d,0x70020089a26848,0x749a2681c0d035,0x74260d83609863,0xd4344c85e07467,0x741d0763c0d035,0x1c071785e1796f,0x763d0763c490db,0x1a98e1a98d07467,0x9064009a3f8f86a,0x1aa439083609836,0x910080223d18c6a,0x1a81b0080291a45,0xd03491c0206c1b,0x349243592035]) n44_cfg n44_l5 n44_len5 rfl (by decide +kernel)
def n44_d6_18 : List (List Nat) := [[w17,w146,w181,w209,w239,w240],[w67,w146,w181,w209,w239,w240],[w146,w170,w181,w209,w239,w240],[w146,w181,w209,w232,w239,w240],[w19,w146,w181,w209,w239,w240],[w44,w146,w181,w209,w239,w240],[w146,w181,w209,w239,w240,w255],[w5,w146,w181,w209,w239,w240],[w146,w149,w181,w219,w239,w240],[w139,w146,w181,w219,w239,w240],[w146,w181,w219,w234,w239,w240],[w146,w150,w181,w219,w239,w240]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l6_18 : LevelN true n44_T 6 n44_d6_18 :=
  levelStep_fast (nl := 433) (nx := n44_x5) (hintWords 1024 6 [0x98360d8261781d,0x6c02008091aa3d,0xd4340081b06c63,0x8f41d494dc0d035,0x18d9018d8f0764a,0x74090246318c63,0x74260d8360986a,0xd434524670745e,0x764a0741d0d035,0x19c670764b19d8c,0x934260764c0280a,0x20d914482609a4e,0x20c262182621426,0x9a4f0d4260d1cd,0x981d098340d026,0x8f8000008320c26,0x64a510d8369424b,0x218360981d0988f,0x3c262148f23c36,0x6c1b00a539480f,0x98340d4360d002,0x988309a5509a54,0xd00206c1b0088f,0x988564c3409835,0x40852141d09826,0xda57958360d810,0x988f0da5996036,0xd434768860d883,0x763f0d8dd0d036,0x74260d82621994,0x765a0040121886,0xd65b2b59593244,0x2b4ad96a5297035,0xd8260d8260d035,0xd0350d03405816,0x6c022b4ad0d0ae,0x974350d49a06c02,0x98360d82697835,0xd63b2683529834,0xd09a6581d914ad,0x5c9a2681d94c35,0x268340d0350d017,0x382c3801f0309a,0x7caf2bc2c6640e,0xb01a064190b0af,0x802038190681a,0x2bc2c06c1b97c0e,0x38020080e0080b,0x3a3985df977c0e,0x641a068190341f,0x2cb00080202c0b,0x2e6006c1b6601c,0x2d273840e00802,0x6959a5900b58c0b,0x2e3a861fa2c0b0,0xb2610b19859415,0x7801507c386989a,0x269e90681906819,0x8380549a269fc,0x268150081500815,0x7c150e0150563b,0x8020081505417,0x268382689a0609a,0x2c4b11c07007c7b,0x68190642c2c41f,0x81d0641a0682c,0x1c009020700b002,0x6c1b1c01b02cb1,0x701c0701c00e]) n44_cfg n44_l5 n44_len5 rfl (by decide +kernel)
def n44_d6_19 : List (List Nat) := [[w138,w146,w181,w219,w239,w240],[w146,w181,w212,w219,w239,w240]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l6_19 : LevelN true n44_T 6 n44_d6_19 :=
  levelStep_fast (nl := 433) (nx := n44_x5) (hintWords 1024 6 [0x641a068191c81f,0x98c02008029881d,0x1c409020719901d,0x1c4710381b06c0b,0x1c4711c4712ccb3,0x7cb40b2650b01d,0x298a60681906819,0x5c020081505c1f,0x5ca60081605c02,0x298a62d017]) n44_cfg n44_l5 n44_len5 rfl (by decide +kernel)
def n44_d6 : List (List Nat) := ((((n44_d6_0 ++ n44_d6_1) ++ (n44_d6_2 ++ (n44_d6_3 ++ n44_d6_4))) ++ ((n44_d6_5 ++ n44_d6_6) ++ (n44_d6_7 ++ (n44_d6_8 ++ n44_d6_9)))) ++ (((n44_d6_10 ++ n44_d6_11) ++ (n44_d6_12 ++ (n44_d6_13 ++ n44_d6_14))) ++ ((n44_d6_15 ++ n44_d6_16) ++ (n44_d6_17 ++ (n44_d6_18 ++ n44_d6_19)))))
theorem n44_l6 : LevelN true n44_T 6 n44_d6 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append n44_l6_0 n44_l6_1) (LevelN_append n44_l6_2 (LevelN_append n44_l6_3 n44_l6_4))) (LevelN_append (LevelN_append n44_l6_5 n44_l6_6) (LevelN_append n44_l6_7 (LevelN_append n44_l6_8 n44_l6_9)))) (LevelN_append (LevelN_append (LevelN_append n44_l6_10 n44_l6_11) (LevelN_append n44_l6_12 (LevelN_append n44_l6_13 n44_l6_14))) (LevelN_append (LevelN_append n44_l6_15 n44_l6_16) (LevelN_append n44_l6_17 (LevelN_append n44_l6_18 n44_l6_19)))))
def n44_x6 := toC16 n44_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_len6 : 230 = n44_d6.length := by decide +kernel
def n44_d7_0 : List (List Nat) := [[w107,w146,w181,w219,w239,w240],[w146,w181,w208,w219,w239,w240],[w34,w146,w181,w219,w239,w240],[w61,w146,w181,w219,w239,w240],[w122,w146,w181,w219,w239,w240],[w68,w146,w181,w219,w239,w240],[w132,w146,w181,w219,w239,w240],[w77,w146,w181,w219,w239,w240],[w146,w181,w219,w239,w240,w250],[w1,w146,w181,w219,w239,w240],[w146,w171,w181,w219,w239,w240],[w46,w146,w181,w219,w239,w240]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l7_0 : LevelN true n44_T 7 n44_d7_0 :=
  levelStep_fast (nl := 230) (nx := n44_x6) (hintWords 512 7 [0x6432190c8683219,0x80602010640619,0x8832195b2d43219,0x7052b70c86c441b,0x6438290c8643e19,0x2e432190c86432b8,0x2f044225dae80603,0xc321914af97a29,0x8844190cafc3203,0x6432c10c8a58019,0x310062201b0d8429,0x318442901b140629,0x64341a0cae03222,0x1190c70c8643219,0xb07e3f653245804,0x68341a2032c5840,0xfd98190d0100819,0x100321a20068343f,0x680404010119a1a,0x6c7e1b1fb38341a,0x68341a0e100341a,0xfc08d067870801f,0x10008d202101a204,0x6832190c8fda63f,0x1404050d068341a,0x6c461a0d3503402,0x68382b6a8683623,0x64321c15868341f,0x361ae196b064341a,0x8c46db6d3640a05,0x37c322b6f37456dc,0x8dc0190d0680a05,0x64341a158683423,0x14460571b8856e1,0x8c56057281456e4,0x64321a0c86446e6,0x80c02030643219,0x9036240c865ce19,0x64321c17ba0321b,0x70322f0c865d21f,0x35832190c864321c,0x91d62c03019d419,0x645eec160bc5824,0x9048190c8640c06,0x3b85e190c8bdda19,0x185ef0030900cef,0x848f2120bc0cf1,0x7434f30c8740402,0x7404f501065e81a,0x3e1ee1b2f06cbcf6,0x15c3e1d0fbe43857,0x3a9b0d76431d721c,0x3d40402010080402,0x15dfafc2f179f6fa,0x804020115dfefe,0x15e07022f17a0300,0x805060115e0b04,0x15c0402010080402,0xb004020117a0e5e,0x66121a1606a1019,0x6ccf0a16009ea02,0x43438698642c3667,0xb1741c3487c581f,0x9ea0216369b2c9,0x19e1f0e010080402,0x1a6222c34c405867,0x44e2402010080402,0x45cd3168a99ccf14,0x804028c808d318,0xa3402010080402,0x6c361b33c6cce69,0x47c351e0d474331c,0x80e0203bda4019,0x70b01b9186e4521,0x2ec38580fc943f24,0x1c0efb7d3adb6ca,0x6c361b0d86e1f0e,0x1624f262c162461b,0x6c37290381e5058,0x4ae54580d86c361b,0x6c0f2d0dcb03658,0x1e5c072c06c0e1b,0x6c361b0d86c361b,0x4c0342c0d4bc322c,0x81402054285819,0x70c81b9186e6531,0x2f038640f8b03f33,0x2814fd7e0b1b82c,0x6c361b9186e202c,0x192682c32190361b,0x6c37360502a6a64,0x4e26e640d86c361b,0x6c141b0506c3664,0x6c361b054e41464,0x31fc2c6e8b17a1b,0x70587b3dc98580c,0x70381c0f870381c,0x4f2760c064e8381c,0x70393f9f1ecf73d,0x7c341f0c87c381c,0x1ec1941a00683e19,0x7c181c06072840c,0x8181f0f8081943,0x1ee881f3d870f61c,0x70381b3d87c3e1b,0x7c321f0e070381f,0x7c3e190f8683e1a,0x7e8a1f01034040d,0x5183e1b3906ce41f,0x3b1bccb5f0703e1c,0x1c8e527888341aff,0x70381f0e0703934,0x52a9348068368e1c,0x7c381ca652ce472,0x1c81b4ea6870381c,0x7c380d0e0729e0d,0x1c83e1c39070380d,0x66a219a80643219,0x65be190c8643219,0x20d0728010080402,0x80484a3ce90935,0x20c3219010640402,0x7109520c86d061b,0x838840c8643e19,0x643202010080402,0x6509530ca0d0619,0x80402aa0090819,0x20d0802010080402,0x6aac1a0d0690755,0x804020155c341a,0x21836860d0680419,0x7c341c47560341b,0x697e190e238341a,0x8040201064341a,0x23a6c86434a62402,0x804190123a913b,0x2190d590c8080402,0x91c190d238341a,0x8040201008055a,0x5710c8e0156c0402,0x86]) n44_cfg n44_l6 n44_len6 rfl (by decide +kernel)
def n44_d7_1 : List (List Nat) := [[w146,w178,w181,w219,w239,w240],[w146,w178,w219,w239,w240],[w53,w146,w181,w219,w239,w240],[w53,w146,w219,w239,w240],[w146,w181,w219,w239,w240,w253],[w4,w146,w181,w219,w239,w240],[w146,w181,w209,w219,w239,w240],[w146,w181,w209,w239,w240],[w22,w146,w181,w239,w240],[w6,w146,w181,w219,w239,w240],[w8,w146,w181,w219,w239,w240]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l7_1 : LevelN true n44_T 7 n44_d7_1 :=
  levelStep_fast (nl := 230) (nx := n44_x6) (hintWords 512 7 [0x66bc19ae8643219,0x38032cc0c8643219,0x6e2600004003219,0x10e933c2186c361b,0x800190c86c361b,0x6c321baf8640400,0x66c01f0c8643843,0x64321c0e0648619,0x6eb219000000000,0x6c321b0d86c361b,0x6433620c90c8761,0x36000d86c8643,0x6c3600b1800861b,0x4043365b2064361b,0x6c361b0dc500000,0x1921d2a7a43,0x5a2ce430dd843766,0x6c001b0dda48619,0x6c016a0010c3600,0x5ac341a0d06c361b,0x6c361bb6068341a,0x68040101004341a,0x68382d0d864376d,0x300321c16868341f,0x409da190d068341a,0x6c361b0dc540201,0x6a61916d2e7c2d,0x64361a0d0040201,0x6c361b0d86ec21b,0xb6dc190d0685a2d,0x6c021b0086c362d,0x6c361b00dbc022d,0x435710d5c0341b,0x5cc5a1bb086ee401,0x6e2c0100c0c5a1a,0xb6993f1686c361b,0xb436010d804361b,0x6c361b0d806e801,0x410321a0d0698219,0x4dcca659545c2412,0x68381f0e070381c,0x5d8341a0d0683575,0x196c4190d0482419,0x70381c0e0683465,0x5dc381c0e0703819,0x483979091942578,0x680412bd068241c,0x70ca650e008241a,0x683665bd868ca65,0x64321c0e06cca1a,0x5f432190cdf03219,0x826190c870381c,0x2543219bf0640413,0x64397f0c86d2a1b,0x65c2190c864321c,0x2552b2b8c04c2705,0x4c321c0e0703938,0x652a950c8643213,0x7038190e070396e,0x608269509e07001c,0x712a1c09870261c,0x3d83aee7133d8495,0xa141dc36170983,0x4640402010080506,0xd0361b0d86e581b,0x6b0e190e8d29b40,0xaa8020d0743388,0x6c375a010080402,0x602ee340d86c361b,0x804020106c0434,0xd03e1d0fe243834,0x8360201008041c,0x80434010080402,0x6c361b0100b1402,0x63316ef71b41861b,0x6c361b9686f1d8d,0x6431e34a7504681b,0x6c361b0d86f2591,0x80434c0de0681b,0x6c3634ca64c6802,0x8040201008361b,0x83602010080402,0x3458802010080402,0xe0361b0d86de0e4,0x6c361b0d8e29f42,0x6c7182bc8e0361b,0x6543e1f0f86c361b,0x7c321fcb07c3e1f,0x7004190f8683e1a,0x6d341b4d07c3e02,0x3498a020100b2e1f,0x8040201009e2e5,0x7039394d26a5d1a,0x804020e07c381c,0x269356ab1d6c0402,0x8381c0e072e96f,0x70040201008058a,0x2683802010080402,0x7c3e1f4d268389a,0x643f990f87c3f98,0x7c321f0d07c341f,0x6683e020b8082e1f,0x318361b0d86c381b,0x46c2e1783bc9ccd3,0x70381c0d86c361b,0x5702e17aa8703e1c,0x70361b0d86c361b,0x6c2e1b0d870381c,0x6c2e1c0b8703617,0x361b0d86c361c]) n44_cfg n44_l6 n44_len6 rfl (by decide +kernel)
def n44_d7 : List (List Nat) := (n44_d7_0 ++ n44_d7_1)
theorem n44_l7 : LevelN true n44_T 7 n44_d7 := (LevelN_append n44_l7_0 n44_l7_1)
def n44_x7 := toC16 n44_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_len7 : 23 = n44_d7.length := by decide +kernel
def n44_d8_0 : List (List Nat) := [[w146,w181,w219,w239,w240]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l8_0 : LevelN true n44_T 8 n44_d8_0 :=
  levelStep_fast (nl := 23) (nx := n44_x7) (hintWords 256 8 [0xba0202b9b8b7b6b5,0x1cbebd1cbc1b1bbb,0x1b1bc2c1c00202bf,0xc8c71cc6c51cc4c3,0x2ca021cc9021b02,0x1bcb1b1c]) n44_cfg n44_l7 n44_len7 rfl (by decide +kernel)
def n44_d8 : List (List Nat) := n44_d8_0
theorem n44_l8 : LevelN true n44_T 8 n44_d8 := n44_l8_0
def n44_x8 := toC16 n44_d8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_len8 : 1 = n44_d8.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_L : LowN true n44_R n44_T 9 :=
  lowSearch n44_B n44_l8 (by decide +kernel)

def n69_T : Nat := 0x7f4ccccc704c0000
def n69_R : List Nat := [0,1,2,3,4,5]
def n69_E : List (Nat × Nat × Nat) := [(0,22,23),(1,16,18),(2,19,23),(3,18,26),(4,2,18),(5,2,34)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_B : baseOK n69_T n69_R n69_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_s0 : SliceProp true n69_R n69_T (0xaaaaaaaaaaaaaaaa,9,[1,2,3,4,5],false) :=
  mkSlice (w := 1) n69_B n44_B n44_L (by decide +kernel)
def n69_Z : List SliceD := [(0xaaaaaaaaaaaaaaaa,9,[1,2,3,4,5],false)]
theorem n69_Z_ok : ∀ s ∈ n69_Z, SliceProp true n69_R n69_T s := by
  simp only [n69_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n69_s0
def n69_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,1,3)]),(0,[(3,1,3)]),(0,[(1,1,4)]),(0,[(2,1,4)]),(0,[(0,2,3)]),(0,[(3,2,3)]),(0,[(1,2,4)]),(0,[(2,2,4)]),(0,[(0,0,1)]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(3,0,1)]),(0,[(0,0,2)]),(0,[(1,0,2)]),(0,[(2,0,2)]),(0,[(3,0,2)]),(0,[(0,0,3)]),(0,[(1,0,3)]),(0,[(2,0,3)]),(0,[(3,0,3)]),(0,[(0,0,4)]),(0,[(1,0,4)]),(0,[(2,0,4)]),(0,[(3,0,4)]),(0,[(0,1,2)]),(0,[(1,1,2)]),(0,[(2,1,2)]),(0,[(3,1,2)]),(0,[(1,1,3)]),(0,[(2,1,3)]),(0,[(0,1,4)]),(0,[(3,1,4)]),(0,[(1,2,3)]),(0,[(2,2,3)]),(0,[(0,2,4)]),(0,[(3,2,4)]),(0,[(0,3,4)]),(0,[(1,3,4)]),(0,[(2,3,4)]),(0,[(3,3,4)])]
def n69_t : Tabs := (n69_C.map (mkCut true n69_Z),[],[],[18,19,22,28,29,30,34,35,38,39,42,43,47,56,57,61],[2,3,6,14,16,20,23,24,25,26,27,31,40,41,55,63])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_tp : TabsP true n69_R n69_T n69_t :=
  mkTabsP (cutsGood n69_Z_ok (by decide +kernel)) (by decide +kernel)
def n69_PM : List Nat := [0x40000,0x80000,0x400000,0x10000000,0x20000000,0x40000000,0x400000000,0x800000000,0x4000000000,0x8000000000,0x40000000000,0x80000000000,0x800000000000,0x100000000000000,0x200000000000000,0x2000000000000000]
def n69_QM : List Nat := [4,8,64,0x4000,0x10000,0x100000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x80000000,0x10000000000,0x20000000000,0x80000000000000,0x8000000000000000]
def n69_C16 := toC16 n69_t.cuts
def n69_K16 := toC16 (n69_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_cfg : DagCfg true n69_R n69_T n69_E n69_t 41 41 65535 16 16 65536 0x1000100010001000100010001000100010001000100010001000100010001 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n69_PM n69_QM n69_C16 n69_K16 := mkDagCfg n69_B n69_tp (by decide +kernel)
def n69_d9_0 : List (List Nat) := [[w146,w181,w219,w239,w240,w256]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_l9_0 : LevelN true n69_T 9 n69_d9_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 64 10 [0,0,0x289000000000000,0x51349140f38d30b,0x4171b699617595,0x8041030df08279d,0x2071e31868a1145,0xa279a5908]) n69_cfg (LevelN_nil true n69_T 8) rfl rfl (by decide +kernel)
def n69_d9 : List (List Nat) := n69_d9_0
theorem n69_l9 : LevelN true n69_T 9 n69_d9 := n69_l9_0
def n69_x9 := toC16 n69_d9
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_len9 : 1 = n69_d9.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_L : LowN true n69_R n69_T 10 :=
  lowSearch n69_B n69_l9 (by decide +kernel)


def raw : Nat := 9172931719476281344
def wit : Circuit := ⟨[⟨.and, [3, 4]⟩, ⟨.and, [2, 1]⟩, ⟨.and, [0, 4]⟩, ⟨.and, [8, 7]⟩, ⟨.not, [6]⟩, ⟨.or, [10, 2]⟩, ⟨.or, [6, 1]⟩, ⟨.not, [9]⟩, ⟨.and, [4, 11]⟩, ⟨.and, [12, 13]⟩, ⟨.or, [14, 5]⟩, ⟨.and, [16, 15]⟩], 17⟩
theorem legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) 12 :=
  ⟨wit, legal, by decide, witOK_sound legal (by decide +kernel)⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) t) : 12 ≤ t := by
  by_contra! hlt
  exact tooSmall_two_not (T := raw) (Tp := n69_T) (V := 12) (p0 := 18) (p1 := 26) (p2 := 30) (p3 := 31)
    (by decide +kernel) (by decide +kernel) n69_B n69_L h hlt

end PEqualNP.Outside.V_meta_127163__k12

theorem PEqualNP.Outside.V_meta_127163__k12 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9172931719476281344 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9172931719476281344 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127163__k12.upper, PEqualNP.Outside.V_meta_127163__k12.lower⟩
