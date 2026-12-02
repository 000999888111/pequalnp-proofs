import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_130836__k12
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
def plainOf (T : Nat) : Nat := if T.testBit 0 then T ^^^ full else T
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
def rowEq (vs : List Nat) (src dst r : Nat) : Nat :=
  if tbF (rowOf vs 0 r) src then Nat.lor (rowOf vs 0 r) (Nat.pow 2 dst) else rowOf vs 0 r
def eqSliceChk (u : Bool) (R : List Nat) (T : Nat) (R' : List Nat) (G d : Nat) (vs : List Nat)
    (src dst : Nat) (flip : Bool) : Bool :=
  (!flip || u) &&
  Nat.blt dst 6 &&
  vs.contains src &&
  !(vs.contains dst) &&
  R.all (fun i => Nat.blt i 6 && (vs.contains i || i == dst)) &&
  vs.all (fun v => R.contains v) &&
  nodupB vs &&
  (List.range vs.length).all (fun j => Nat.blt j 6 && R'.contains j) &&
  (List.range 64).all (fun r => let q := rowEq vs src dst r; tbF d q && ((tbF T q ^^ flip) == tbF G r))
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
    | c :: rest => if hintOK u k n0 n1 nl cuts kwms perms nx (prefWs ++ bsWs) a b z ka kb c then some hs else
      match rest with
      | h :: hs' => if hintOK u k n0 n1 nl cuts kwms perms nx (prefWs ++ bsWs) a b z ka kb h then some ((bif Nat.blt h n0 then h else c) :: hs') else none
      | [] => none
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
    | cons c rest =>
      cases hi : hintOK u k t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) (prefWs ++ bsWs) a b (nb o a b) ja jb c
      · simp only [hi, Bool.false_eq_true, ↓reduceIte] at hbr
        cases rest with
        | nil => simp at hbr
        | cons h hs'' =>
          cases hi2 : hintOK u k t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) (prefWs ++ bsWs) a b (nb o a b) ja jb h
          · simp [hi2] at hbr
          · exact hint_sound ht hn ho4 nk sub hi2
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
def get16D (cs : List (List Nat)) (i : Nat) : Nat :=
  match get16 cs i with | some v => v | none => 0
def unpack16 : List Nat → List Nat
  | [] => []
  | w :: ws =>
    let w1 := Nat.div w 16; let w2 := Nat.div w1 16; let w3 := Nat.div w2 16
    let w4 := Nat.div w3 16; let w5 := Nat.div w4 16; let w6 := Nat.div w5 16
    let w7 := Nat.div w6 16; let w8 := Nat.div w7 16; let w9 := Nat.div w8 16
    let w10 := Nat.div w9 16; let w11 := Nat.div w10 16; let w12 := Nat.div w11 16
    let w13 := Nat.div w12 16; let w14 := Nat.div w13 16; let w15 := Nat.div w14 16
    Nat.mod w 16 :: Nat.mod w1 16 :: Nat.mod w2 16 :: Nat.mod w3 16 ::
    Nat.mod w4 16 :: Nat.mod w5 16 :: Nat.mod w6 16 :: Nat.mod w7 16 ::
    Nat.mod w8 16 :: Nat.mod w9 16 :: Nat.mod w10 16 :: Nat.mod w11 16 ::
    Nat.mod w12 16 :: Nat.mod w13 16 :: Nat.mod w14 16 :: w15 :: unpack16 ws
def pushRep (v : Nat) : Nat → List Nat → List Nat
  | 0, acc => acc
  | n + 1, acc => pushRep v n (v :: acc)
def rdNib (pal : List (List Nat)) (prev : Nat) : Nat → List Nat → List Nat → List Nat
  | 0, _, acc => acc.reverse
  | _ + 1, [], acc => acc.reverse
  | n + 1, b :: bs, acc =>
    if Nat.blt b 11 then
      let h := get16D pal b
      rdNib pal h n bs (h :: acc)
    else if Nat.blt b 14 then
      match bs with
      | x :: rest =>
        let h := get16D pal (Nat.add 11 (Nat.add (Nat.mul 16 (Nat.sub b 11)) x))
        rdNib pal h n rest (h :: acc)
      | [] => acc.reverse
    else if Nat.beq b 14 then
      match bs with
      | r :: rest =>
        if Nat.beq r 15 then
          match rest with
          | r0 :: r1 :: rest2 =>
            rdNib pal prev n rest2 (pushRep prev (Nat.add 17 (Nat.add r0 (Nat.mul 16 r1))) acc)
          | _ => acc.reverse
        else rdNib pal prev n rest (pushRep prev (Nat.add r 2) acc)
      | [] => acc.reverse
    else
      match bs with
      | a :: rest =>
        if Nat.blt a 13 then
          match rest with
          | b2 :: rest2 =>
            let h := get16D pal (Nat.add 59 (Nat.add (Nat.mul 16 a) b2))
            rdNib pal h n rest2 (h :: acc)
          | [] => acc.reverse
        else if Nat.beq a 13 then
          match rest with
          | n0 :: n1 :: n2 :: rest2 =>
            let h := Nat.add n2 (Nat.mul 16 (Nat.add n1 (Nat.mul 16 n0)))
            rdNib pal h n rest2 (h :: acc)
          | _ => acc.reverse
        else if Nat.beq a 14 then
          match rest with
          | n0 :: n1 :: n2 :: n3 :: rest2 =>
            let h := Nat.add n3 (Nat.mul 16 (Nat.add n2 (Nat.mul 16 (Nat.add n1 (Nat.mul 16 n0)))))
            rdNib pal h n rest2 (h :: acc)
          | _ => acc.reverse
        else
          match rest with
          | n0 :: n1 :: n2 :: n3 :: n4 :: n5 :: rest2 =>
            let h := Nat.add n5 (Nat.mul 16 (Nat.add n4 (Nat.mul 16 (Nat.add n3 (Nat.mul 16 (Nat.add n2 (Nat.mul 16 (Nat.add n1 (Nat.mul 16 n0)))))))))
            rdNib pal h n rest2 (h :: acc)
          | _ => acc.reverse
      | [] => acc.reverse
def decHints (pal : List (List Nat)) (tokens : Nat) (ws : List Nat) : List Nat :=
  rdNib pal 0 tokens (unpack16 ws) []
def fOf (T : Nat) (x : Fin 6 → Bool) : Bool := T.testBit (PEqualNP.MetaComplexity.tableIndex x)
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
private lemma countP_split (gs : List Gate) :
    gs.countP isNot + gs.countP (fun q => !isNot q) = gs.length := by
  induction gs with
  | nil => exact rfl
  | cons g gs ih =>
    rw [List.countP_cons, List.countP_cons]
    cases isNot g <;> simp only [Bool.false_eq_true, Bool.not_false, Bool.not_true, ite_true, ite_false, List.length_cons] <;> omega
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
def nm2OK (T p0 p1 p2 p3 : Nat) : Bool :=
  Nat.blt p0 64 && Nat.blt p1 64 && Nat.blt p2 64 && Nat.blt p3 64 &&
  Nat.beq (Nat.land p0 p1) p0 && Nat.beq (Nat.land p1 p2) p1 && Nat.beq (Nat.land p2 p3) p2 &&
  T.testBit p0 && !(T.testBit p1) && T.testBit p2 && !(T.testBit p3)
private lemma nm2_two_nots {T p0 p1 p2 p3 : Nat} (hnm : nm2OK T p0 p1 p2 p3 = true)
    (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (correct : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = fOf T x) :
    2 ≤ C.gates.countP isNot := by
  simp only [nm2OK, Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at hnm
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp0, hp1⟩, hp2⟩, hp3⟩, h01'⟩, h12'⟩, h23'⟩, ht0⟩, ht1⟩, ht2⟩, ht3⟩ := hnm
  have h01 : p0 &&& p1 = p0 := Nat.eq_of_beq_eq_true h01'
  have h12 : p1 &&& p2 = p1 := Nat.eq_of_beq_eq_true h12'
  have h23 : p2 &&& p3 = p2 := Nat.eq_of_beq_eq_true h23'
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
theorem tooSmall_two_not {T Tp V p0 p1 p2 p3 : Nat} {E} (hTp : Nat.beq (plainOf T) Tp = true)
    (hnm : nm2OK T p0 p1 p2 p3 = true)
    (hB : baseOK Tp [0, 1, 2, 3, 4, 5] E = true)
    (hf : LowN true [0, 1, 2, 3, 4, 5] Tp (V - 2))
    {t : Nat} (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T) t) (hlt : t < V) : False := by
  classical
  have hTpEq : (if T.testBit 0 then T ^^^ full else T) = Tp := Nat.eq_of_beq_eq_true hTp
  have hB' : baseOK (if T.testBit 0 then T ^^^ full else T) [0, 1, 2, 3, 4, 5] E = true := hTpEq.symm ▸ hB
  obtain ⟨C, legal, hs, correct⟩ := h
  change C.gates.length ≤ t at hs
  have twoNots : 2 ≤ C.gates.countP isNot := nm2_two_nots hnm C legal correct
  have hsum := countP_split C.gates
  have lt : C.gates.countP (fun q => !isNot q) < V - 2 := by omega
  obtain ⟨k, hk, run⟩ := physical hB' true C legal (fun h => Bool.noConfusion h) (Or.inr rfl) correct
  exact excludes hB hf k (by omega) (hTpEq ▸ run)
def nm1OK (T p0 p1 : Nat) : Bool :=
  Nat.blt p0 64 && Nat.blt p1 64 &&
  Nat.beq (Nat.land p0 p1) p0 &&
  T.testBit p0 && !(T.testBit p1)
-- Generic checker text adapted from derroeder's V_meta_127832__k14 and foudress's V_meta_128115__k14 (Apache-2.0); every row-specific word, state, hint, cut and gate is regenerated.
def Ja : Nat := 0xaaaaaaaaaaaaaaaa
def Jb : Nat := 0xff00ff00ff00ff00
def Jc : Nat := 0xffff0000ffff0000
def Jd : Nat := 0xcccccccccccccccc
def Je : Nat := 0xf0f0f0f0f0f0f0f0
def Jf : Nat := 0xfcfcfcfcfcfcfcfc
def Jg : Nat := 0x3030303030303030
def Jh : Nat := 0xffccffccffccffcc
def Ji : Nat := 0x00aa00aa00aa00aa
def Jj : Nat := 0x2222222222222222
def Jk : Nat := 0xaa00aa00aa00aa00
def Jl : Nat := 0x0000ff000000ff00
def Jm : Nat := 0xffff00aaffff00aa
def Jn : Nat := 0x0000aaaa0000aaaa
def Jo : Nat := 0xffffff00ffffff00
def Jp : Nat := 0xfff0fff0fff0fff0
def Jq : Nat := 0xaa88aa88aa88aa88
def Jr : Nat := 0x00f000f000f000f0
def Js : Nat := 0x00fc00fc00fc00fc
def Jt : Nat := 0xff22ff22ff22ff22
def Ju : Nat := 0x0022002200220022
def Jv : Nat := 0x3300330033003300
def Jw : Nat := 0xff30ff30ff30ff30
def Jx : Nat := 0xff550000ff550000
def Jy : Nat := 0x0a0a0a0a0a0a0a0a
def Jz : Nat := 0x0f000f000f000f00
def JA : Nat := 0xfcccfcccfcccfccc
def JB : Nat := 0xffffaaaaffffaaaa
def JC : Nat := 0xffaaffaaffaaffaa
def JD : Nat := 0x3333330033333300
def JE : Nat := 0xcceecceecceeccee
def JF : Nat := 0xfc00fc00fc00fc00
def JG : Nat := 0xffff5500ffff5500
def JH : Nat := 0x8a8a8a8a8a8a8a8a
def JI : Nat := 0xffff00f0ffff00f0
def JJ : Nat := 0xffff00fcffff00fc
def JK : Nat := 0x5500550055005500
def JL : Nat := 0xa0a0a0a0a0a0a0a0
def JM : Nat := 0xa8a8a8a8a8a8a8a8
def JN : Nat := 0xf000f000f000f000
def JO : Nat := 0xfffff0f0fffff0f0
def JP : Nat := 0xdcdcdcdcdcdcdcdc
def JQ : Nat := 0xffff0022ffff0022
def JR : Nat := 0x3330333033303330
def JS : Nat := 0xccccffccccccffcc
def JT : Nat := 0xcf00cf00cf00cf00
def JU : Nat := 0xcccceeeecccceeee
def JV : Nat := 0xcfcccfcccfcccfcc
def JW : Nat := 0xff50ff50ff50ff50
def JX : Nat := 0x5454545454545454
def JY : Nat := 0xf0faf0faf0faf0fa
def JZ : Nat := 0xff00ffaaff00ffaa
def J0 : Nat := 0xff02ff02ff02ff02
def J1 : Nat := 0xfffcfffcfffcfffc
def J2 : Nat := 0x00fa00fa00fa00fa
def J3 : Nat := 0xaf00af00af00af00
def J4 : Nat := 0xfafafafafafafafa
def J5 : Nat := 0xffff5050ffff5050
def J6 : Nat := 0xffffccccffffcccc
def J7 : Nat := 0x0000f0f00000f0f0
def J8 : Nat := 0x0000fcfc0000fcfc
def J9 : Nat := 0x000a000a000a000a
def Ka : Nat := 0x0202020202020202
def Kb : Nat := 0xccceccceccceccce
def Kc : Nat := 0xeeeeeeeeeeeeeeee
def Kd : Nat := 0xff005500ff005500
def Ke : Nat := 0xff0aff0aff0aff0a
def Kf : Nat := 0xff33ff30ff33ff30
def Kg : Nat := 0x0030003000300030
def Kh : Nat := 0x0300030003000300
def Ki : Nat := 0x0f0c0f0c0f0c0f0c
def Kj : Nat := 0x3333303033333030
def Kk : Nat := 0x5050505050505050
def Kl : Nat := 0x55aa55aa55aa55aa
def Km : Nat := 0x88aa88aa88aa88aa
def Kn : Nat := 0xaa8aaa8aaa8aaa8a
def Ko : Nat := 0xcccceecccccceecc
def Kp : Nat := 0xdd00dd00dd00dd00
def Kq : Nat := 0xeecceecceecceecc
def Kr : Nat := 0xf050f050f050f050
def Ks : Nat := 0xfd00fd00fd00fd00
def Kt : Nat := 0xff33ff22ff33ff22
def Ku : Nat := 0xffdcffdcffdcffdc
def Kv : Nat := 0xffff0202ffff0202
def Kw : Nat := 0x00ff00aa00ff00aa
def Kx : Nat := 0x00ff00f000ff00f0
def Ky : Nat := 0x0f0f0f000f0f0f00
def Kz : Nat := 0x3333003033330030
def KA : Nat := 0x5544554455445544
def KB : Nat := 0x8888aa8a8888aa8a
def KC : Nat := 0xab00ab00ab00ab00
def KD : Nat := 0xccfcccfcccfcccfc
def KE : Nat := 0xcececececececece
def KF : Nat := 0xefccefccefccefcc
def KG : Nat := 0xf500f500f500f500
def KH : Nat := 0xfa00fa00fa00fa00
def KI : Nat := 0xfc54fc54fc54fc54
def KJ : Nat := 0xfcdcfcdcfcdcfcdc
def KK : Nat := 0xff000f00ff000f00
def KL : Nat := 0xff00aa00ff00aa00
def KM : Nat := 0xff00f000ff00f000
def KN : Nat := 0xff00fff0ff00fff0
def KO : Nat := 0xff030000ff030000
def KP : Nat := 0xff54ff54ff54ff54
def KQ : Nat := 0xffff3030ffff3030
def KR : Nat := 0xffff5454ffff5454
def KS : Nat := 730144440490
def KT : Nat := 0x0000fff00000fff0
def KU : Nat := 0x00a000a000a000a0
def KV : Nat := 0x00ee00ee00ee00ee
def KW : Nat := 0x2200220022002200
def KX : Nat := 0x3333002233330022
def KY : Nat := 0x3333110033331100
def KZ : Nat := 0x3333222233332222
def K0 : Nat := 0x8888888888888888
def K1 : Nat := 0x8888aa888888aa88
def K2 : Nat := 0xaa0aaa0aaa0aaa0a
def K3 : Nat := 0xaaaaaa00aaaaaa00
def K4 : Nat := 0xbabababababababa
def K5 : Nat := 0xddccddccddccddcc
def K6 : Nat := 0xf0f0fafaf0f0fafa
def K7 : Nat := 0xf2f2f2f2f2f2f2f2
def K8 : Nat := 0xf3f0f3f0f3f0f3f0
def K9 : Nat := 0xf5f0f5f0f5f0f5f0
def Qa : Nat := 0xfcfc5454fcfc5454
def Qb : Nat := 0xffeeffeeffeeffee
def Qc : Nat := 0xffff00faffff00fa
def Qd : Nat := 0xffff0300ffff0300
def Qe : Nat := 0xffff0a0affff0a0a
def Qf : Nat := 0xffff5544ffff5544
def Qg : Nat := 0xfffffcfcfffffcfc
def Qh : Nat := 0x0000222200002222
def Qi : Nat := 0x0000aa000000aa00
def Qj : Nat := 0x0000fafa0000fafa
def Qk : Nat := 0x0000ffaa0000ffaa
def Ql : Nat := 0x0000ffcc0000ffcc
def Qm : Nat := 0x008a008a008a008a
def Qn : Nat := 0x00a800a800a800a8
def Qo : Nat := 0x00cc00cc00cc00cc
def Qp : Nat := 0x00dc00dc00dc00dc
def Qq : Nat := 0x0222022202220222
def Qr : Nat := 0x02aa02aa02aa02aa
def Qs : Nat := 0x0f0a0f0a0f0a0f0a
def Qt : Nat := 0x0f0f0a0a0f0f0a0a
def Qu : Nat := 0x0faa0faa0faa0faa
def Qv : Nat := 0x2020202020202020
def Qw : Nat := 0x3030ff303030ff30
def Qx : Nat := 0x3232323232323232
def Qy : Nat := 0x3322332233223322
def Qz : Nat := 0x3333333033333330
def QA : Nat := 0x54fc54fc54fc54fc
def QB : Nat := 0xa888a888a888a888
def QC : Nat := 0xa8aaa8aaa8aaa8aa
def QD : Nat := 0xaa02aa02aa02aa02
def QE : Nat := 0xaa20aa20aa20aa20
def QF : Nat := 0xaaa0aaa0aaa0aaa0
def QG : Nat := 0xaaaa00aaaaaa00aa
def QH : Nat := 0xba30ba30ba30ba30
def QI : Nat := 0xcccccececccccece
def QJ : Nat := 0xccccfcfcccccfcfc
def QK : Nat := 0xd0d0d0d0d0d0d0d0
def QL : Nat := 0xf0c0f0c0f0c0f0c0
def QN : Nat := 0xf0f0fff0f0f0fff0
def QO : Nat := 0xfaf0faf0faf0faf0
def QP : Nat := 0xfcfcfc00fcfcfc00
def QQ : Nat := 0xfdccfdccfdccfdcc
def QR : Nat := 0xfefefefefefefefe
def QS : Nat := 0xff8aff8aff8aff8a
def QT : Nat := 0xffceffceffceffce
def QU : Nat := 0xffff000affff000a
def QV : Nat := 0xffff0f00ffff0f00
def QW : Nat := 0xffff2222ffff2222
def QX : Nat := 0xffffaa00ffffaa00
def QY : Nat := 0xffffffccffffffcc
def QZ : Nat := 0x00000a0a00000a0a
def Q0 : Nat := 0x00000f0000000f00
def Q1 : Nat := 0x0032003200320032
def Q2 : Nat := 0x0033002200330022
def Q3 : Nat := 0x0033003000330030
def Q4 : Nat := 0x00aaa8aa00aaa8aa
def Q5 : Nat := 0x00ce00ce00ce00ce
def Q6 : Nat := 0x00fe00fe00fe00fe
def Q7 : Nat := 0x00ff00fc00ff00fc
def Q8 : Nat := 0x0330033003300330
def Q9 : Nat := 0x0a000a000a000a00
def Va : Nat := 0x0aaa0aaa0aaa0aaa
def Vb : Nat := 0x0e0e0e0e0e0e0e0e
def Vc : Nat := 0x0ff00ff00ff00ff0
def Vd : Nat := 0x20aa20aa20aa20aa
def Ve : Nat := 0x2222002222220022
def Vf : Nat := 0x2222ff222222ff22
def Vg : Nat := 0x3030baba3030baba
def Vh : Nat := 0x30ba30ba30ba30ba
def Vi : Nat := 0x3310331033103310
def Vj : Nat := 0x3333030033330300
def Vk : Nat := 0x3333101033331010
def Vl : Nat := 0x33aa33aa33aa33aa
def Vm : Nat := 0x4444444444444444
def Vn : Nat := 0x55cc55cc55cc55cc
def Vo : Nat := 0x55f055f055f055f0
def Vp : Nat := 0x7530753075307530
def Vq : Nat := 0x88cc88cc88cc88cc
def Vr : Nat := 0xa0aaa0aaa0aaa0aa
def Vs : Nat := 0xa800a800a800a800
def Vt : Nat := 0xaa88aa8aaa88aa8a
def Vu : Nat := 0xaaaa0a0aaaaa0a0a
def Vv : Nat := 0xaaaaa0a0aaaaa0a0
def Vw : Nat := 0xaabaaabaaabaaaba
def Vx : Nat := 0xab88ab88ab88ab88
def Vy : Nat := 0xabaaabaaabaaabaa
def Vz : Nat := 0xaf8caf8caf8caf8c
def VA : Nat := 0xbbaabbaabbaabbaa
def VB : Nat := 0xcc00cc00cc00cc00
def VC : Nat := 0xcc44cc44cc44cc44
def VD : Nat := 0xcccccceeccccccee
def VE : Nat := 0xccccfefeccccfefe
def VF : Nat := 0xccfeccfeccfeccfe
def VG : Nat := 0xcf8acf8acf8acf8a
def VH : Nat := 0xcfcf8a8acfcf8a8a
def VI : Nat := 0xcfcfcf00cfcfcf00
def VJ : Nat := 0xecececececececec
def VK : Nat := 0xee00ee00ee00ee00
def VL : Nat := 0xeeceeeceeeceeece
def VM : Nat := 0xf222f222f222f222
def VN : Nat := 0xfac8fac8fac8fac8
def VO : Nat := 0xfcfc00fcfcfc00fc
def VP : Nat := 0xfe00fe00fe00fe00
def VQ : Nat := 0xfeccfeccfeccfecc
def VR : Nat := 0xff000300ff000300
def VS : Nat := 0xff00f500ff00f500
def VT : Nat := 0xff00fc00ff00fc00
def VU : Nat := 0xff00ff0aff00ff0a
def VV : Nat := 0xff00fffcff00fffc
def VW : Nat := 0xff32ff32ff32ff32
def VX : Nat := 0xff33ff10ff33ff10
def VY : Nat := 0xff55aa00ff55aa00
def VZ : Nat := 0xffccaa88ffccaa88
def V0 : Nat := 0xffcccfccffcccfcc
def V1 : Nat := 0xffccddccffccddcc
def V2 : Nat := 0xffcceeccffcceecc
def V3 : Nat := 0xffccfcccffccfccc
def V4 : Nat := 0xffdd0000ffdd0000
def V5 : Nat := 0xffff0030ffff0030
def V6 : Nat := 0xffff00eeffff00ee
def V7 : Nat := 0xfffff000fffff000
def V8 : Nat := 0xfffffff0fffffff0

def s0_T : Nat := 0x8e8e8e8e8e8e8e8e
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[]],[1,2,3,7],[0,4,5,6])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide +kernel)) (by decide +kernel)
def s0_PM : List Nat := [2,4,8,128]
def s0_QM : List Nat := [1,16,32,64]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 15 4 4 16 (ofL [4369]) (ofL [65535]) s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := []
def s0_d_3 : List (List Nat) := [[Ja,Jd,Je]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelN true s0_T 3 s0_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 2) rfl rfl (by decide +kernel)
def s0_x_3 := toC16 s0_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_n_3 : 1 = s0_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 4 := lowSearch s0_B s0_l_3 (by decide +kernel)

def s1_T : Nat := 0xa8aea8aea8aea8ae
def s1_R : List Nat := [0,1,2,3]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s1_s_0 : SliceProp true s1_R s1_T (3855,4,[0,1,3],false) := mkSlice (w := 0) s1_B s0_B s0_L (by decide +kernel)
def s1_Z : List SliceD := [(3855,4,[0,1,3],false)]
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := by
  unfold s1_Z
  simp only [List.forall_mem_cons]
  exact ⟨s1_s_0,by simp⟩
def s1_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[]],[1,2,3,5,7,11,13,15],[0,4,6,8,9,10,12,14])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := [2,4,8,32,128,2048,8192,32768]
def s1_QM : List Nat := [1,16,64,256,512,1024,4096,16384]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 1 1 255 8 8 256 (ofL [72340172838076673]) (ofL [1152921504606846975,15]) s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := [[1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15],[16]]
def s1_d_3 : List (List Nat) := [[Qo,Jv,Ja,Je],[KV,Ja,Jd,Je],[Vb,Ja,Jd,Jb],[Ki,Ja,Jd,Jb],[0x7700770077007700,Ja,Jd,Je],[Vq,Ja,Je,Jb],[Ja,VC,Je,Jb],[Ja,Jd,VK,Je],[Ja,Jd,Je,0xff88ff88ff88ff88],[Ja,Jd,JY,Jb],[Ja,Jd,K9,Jb],[Ja,Jd,0xf8f8f8f8f8f8f8f8,Jb],[Ja,Jd,0xfcf0fcf0fcf0fcf0,Jb],[Ja,JE,Je,Jb],[Ja,K5,Je,Jb]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 2) rfl rfl (by decide +kernel)
def s1_x_3 := toC16 s1_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_n_3 : 15 = s1_d_3.length := rfl
def s1_d_4 : List (List Nat) := [[Ji,Ja,Jd,Je,Jb],[Qo,Ja,Jd,Je,Jb],[Jj,Ja,Jd,Je,Jb],[Jv,Ja,Jd,Je,Jb],[Vm,Ja,Jd,Je,Jb],[JK,Ja,Jd,Je,Jb],[K0,Ja,Jd,Je,Jb],[Jk,Ja,Jd,Je,Jb],[Ja,VB,Jd,Je,Jb],[Ja,Jd,Kc,Je,Jb],[Ja,Jd,Je,Jb,JC],[Ja,Jd,Je,Jb,Jh]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_4 : LevelN true s1_T 4 s1_d_4 := levelStep_fast (nl := 15) (nx := s1_x_3) (decHints s1_P 18 [0x1b0b64b001a73b5b,1115892569]) s1_cfg s1_l_3 s1_n_3 rfl (by decide +kernel)
def s1_x_4 := toC16 s1_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_n_4 : 12 = s1_d_4.length := rfl
def s1_d_5 : List (List Nat) := [[Ja,Jd,Je,Jb]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_5 : LevelN true s1_T 5 s1_d_5 := levelStep_fast (nl := 12) (nx := s1_x_4) (decHints s1_P 14 [0x21b9600b8153a72b,4]) s1_cfg s1_l_4 s1_n_4 rfl (by decide +kernel)
def s1_x_5 := toC16 s1_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_n_5 : 1 = s1_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 6 := lowSearch s1_B s1_l_5 (by decide +kernel)

def s2_T : Nat := 0x08fe08fe08fe08fe
def s2_R : List Nat := [0,1,2,3]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s2_s_0 : SliceProp true s2_R s2_T (3855,4,[0,1,3],false) := mkSlice (w := 0) s2_B s0_B s0_L (by decide +kernel)
def s2_Z : List SliceD := [(3855,4,[0,1,3],false)]
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := by
  unfold s2_Z
  simp only [List.forall_mem_cons]
  exact ⟨s2_s_0,by simp⟩
def s2_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[1,2,3,4,5,6,7,11],[0,8,9,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := [2,4,8,16,32,64,128,2048]
def s2_QM : List Nat := [1,256,512,1024,4096,8192,16384,32768]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 1 1 255 8 8 256 (ofL [72340172838076673]) (ofL [1152921504606846975,15]) s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15],[16]]
def s2_d_3 : List (List Nat) := [[K0,Kc,Je,Jb],[Km,Jd,Je,Jb],[Vq,Ja,Je,Jb],[0xaa22aa22aa22aa22,Jd,Je,Jb],[Ja,VC,Je,Jb],[Ja,Jd,JY,Jb],[Ja,Jd,0xf0fcf0fcf0fcf0fc,Jb],[Ja,Jd,K7,Jb],[Ja,Jd,K8,Jb],[Ja,Jd,0xf4f4f4f4f4f4f4f4,Jb],[Ja,Jd,K9,Jb],[Ja,JE,Je,Jb],[Ja,K5,Je,Jb],[0xaaeeaaeeaaeeaaee,Jd,Je,Jb],[VA,Jd,Je,Jb]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 2) rfl rfl (by decide +kernel)
def s2_x_3 := toC16 s2_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_n_3 : 15 = s2_d_3.length := rfl
def s2_d_4 : List (List Nat) := [[Ji,Ja,Jd,Je,Jb],[Qo,Ja,Jd,Je,Jb],[Jj,Ja,Jd,Je,Jb],[Jv,Ja,Jd,Je,Jb],[Vm,Ja,Jd,Je,Jb],[JK,Ja,Jd,Je,Jb],[K0,Ja,Jd,Je,Jb],[Jk,Ja,Jd,Je,Jb],[Ja,VB,Jd,Je,Jb],[Ja,Jd,Kc,Je,Jb],[Ja,Jd,Je,Jb,JC],[Ja,Jd,Je,Jb,Jh]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_4 : LevelN true s2_T 4 s2_d_4 := levelStep_fast (nl := 15) (nx := s2_x_3) (decHints s2_P 18 [0x924b8743b1651b5b,733882]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_x_4 := toC16 s2_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_n_4 : 12 = s2_d_4.length := rfl
def s2_d_5 : List (List Nat) := [[Ja,Jd,Je,Jb]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_5 : LevelN true s2_T 5 s2_d_5 := levelStep_fast (nl := 12) (nx := s2_x_4) (decHints s2_P 14 [0x21b9600b8153a72b,4]) s2_cfg s2_l_4 s2_n_4 rfl (by decide +kernel)
def s2_x_5 := toC16 s2_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_n_5 : 1 = s2_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 6 := lowSearch s2_B s2_l_5 (by decide +kernel)

def s3_T : Nat := 0x2afe2afe2afe2afe
def s3_R : List Nat := [0,1,2,3]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
def s3_Z : List SliceD := []
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := fun _ h => by cases h
def s3_C : List (Nat × List (Nat × Nat × Nat)) := []
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[1,2,3,4,5,6,7,9,11,13],[0,8,10,12,14,15])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [2,4,8,16,32,64,128,512,2048,8192]
def s3_QM : List Nat := [1,256,1024,4096,16384,32768]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 0 0 63 10 6 64 (ofL [18300341342965825]) (ofL [1152921504606846975]) s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := []
def s3_d_4 : List (List Nat) := [[Ja,Jd,Je,Jb]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_4 : LevelN true s3_T 4 s3_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 3) rfl rfl (by decide +kernel)
def s3_x_4 := toC16 s3_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_n_4 : 1 = s3_d_4.length := rfl
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 5 := lowSearch s3_B s3_l_4 (by decide +kernel)

def s4_T : Nat := 0xacacacacacacacac
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
def s4_Z : List SliceD := []
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := fun _ h => by cases h
def s4_C : List (Nat × List (Nat × Nat × Nat)) := []
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[2,3,5,7],[0,1,4,6])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [4,8,32,128]
def s4_QM : List Nat := [1,2,16,64]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 0 0 15 4 4 16 (ofL [4369]) (ofL [65535]) s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := []
def s4_d_2 : List (List Nat) := [[Ja,Jd,Je]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_2 : LevelN true s4_T 2 s4_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 1) rfl rfl (by decide +kernel)
def s4_x_2 := toC16 s4_d_2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_n_2 : 1 = s4_d_2.length := rfl
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 3 := lowSearch s4_B s4_l_2 (by decide +kernel)

def s5_T : Nat := 0x2e2e2e2e2e2e2e2e
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
def s5_Z : List SliceD := []
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := fun _ h => by cases h
def s5_C : List (Nat × List (Nat × Nat × Nat)) := []
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[1,2,3,5],[0,4,6,7])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [2,4,8,32]
def s5_QM : List Nat := [1,16,64,128]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 0 0 15 4 4 16 (ofL [4369]) (ofL [65535]) s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := []
def s5_d_2 : List (List Nat) := [[Ja,Jd,Je]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_2 : LevelN true s5_T 2 s5_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelN_nil true s5_T 1) rfl rfl (by decide +kernel)
def s5_x_2 := toC16 s5_d_2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_n_2 : 1 = s5_d_2.length := rfl
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 3 := lowSearch s5_B s5_l_2 (by decide +kernel)

def s6_T : Nat := 0x88b088b088b088b0
def s6_R : List Nat := [0,1,2,3]
def s6_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,0,4),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s6_s_0 : SliceProp true s6_R s6_T (43690,3,[1,2,3],false) := mkSlice (w := 1) s6_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_1 : SliceProp true s6_R s6_T (61680,3,[3,1,0],true) := mkSlice (w := 4) s6_B s5_B s5_L (by decide +kernel)
def s6_Z : List SliceD := [(43690,3,[1,2,3],false),(61680,3,[3,1,0],true)]
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := by
  unfold s6_Z
  simp only [List.forall_mem_cons]
  exact ⟨s6_s_0,s6_s_1,by simp⟩
def s6_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[])]
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[4,5,7,11,15],[0,1,2,3,6,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [16,32,128,2048,32768]
def s6_QM : List Nat := [1,2,4,8,64,256,512,1024,4096,8192,16384]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 2 2 2047 5 11 2048 (ofL [17600780175361]) (ofL [36028797018963967]) s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[0,1,2,3,4]]
def s6_d_3 : List (List Nat) := [[Jr,Ja,Jd,Jb],[K0,Jd,Je,Jb]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelN_nil true s6_T 2) rfl rfl (by decide +kernel)
def s6_x_3 := toC16 s6_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_n_3 : 2 = s6_d_3.length := rfl
def s6_d_4 : List (List Nat) := [[Ja,Jd,Je,Jb]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_4 : LevelN true s6_T 4 s6_d_4 := levelStep_fast (nl := 2) (nx := s6_x_3) (decHints s6_P 5 [131380]) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
def s6_x_4 := toC16 s6_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_n_4 : 1 = s6_d_4.length := rfl
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 5 := lowSearch s6_B s6_l_4 (by decide +kernel)

def s7_T : Nat := 0x038bab8a038bab8a
def s7_R : List Nat := [0,1,2,3,4]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_s_0 : SliceProp true s7_R s7_T (65535,6,[0,3,1,2],false) := mkSlice (w := 0) s7_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_1 : SliceProp true s7_R s7_T (858993459,6,[0,3,4,2],false) := mkSlice (w := 0) s7_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_2 : SliceProp true s7_R s7_T (252645135,5,[0,3,4,1],false) := mkSlice (w := 0) s7_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_3 : SliceProp true s7_R s7_T (2863311530,5,[4,3,2,1],true) := mkSlice (w := 1) s7_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_4 : SliceProp true s7_R s7_T (13107,4,[0,3,2],false) := mkSlice (w := 0) s7_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_5 : SliceProp true s7_R s7_T (16711680,3,[2,1,0],true) := mkSlice (w := 16) s7_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_6 : SliceProp true s7_R s7_T (2694881440,3,[1,3,4],false) := mkSlice (w := 5) s7_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_7 : SliceProp true s7_R s7_T (2863267840,3,[3,2,1],true) := mkSlice (w := 17) s7_B s4_B s4_L (by decide +kernel)
def s7_Z : List SliceD := [(65535,6,[0,3,1,2],false),(858993459,6,[0,3,4,2],false),(252645135,5,[0,3,4,1],false),(2863311530,5,[4,3,2,1],true),(13107,4,[0,3,2],false),(16711680,3,[2,1,0],true),(2694881440,3,[1,3,4],false),(2863267840,3,[3,2,1],true)]
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := by
  unfold s7_Z
  simp only [List.forall_mem_cons]
  exact ⟨s7_s_0,s7_s_1,s7_s_2,s7_s_3,s7_s_4,s7_s_5,s7_s_6,s7_s_7,by simp⟩
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(6,[]),(4,[]),(5,[]),(2,[]),(3,[]),(7,[]),(1,[(2,0,1)]),(3,[(2,2,3)]),(1,[(0,0,1)]),(1,[]),(0,[(2,0,1)]),(1,[(1,1,3)]),(1,[(0,1,3)]),(1,[(3,1,3)]),(1,[(2,0,3)]),(1,[(2,0,1),(1,4,2)]),(1,[(2,1,3)]),(1,[(1,0,1)]),(0,[]),(1,[(3,1,3),(1,4,2)]),(1,[(3,0,1)]),(1,[(1,0,3)]),(1,[(0,0,3)]),(1,[(3,0,3)]),(0,[(3,0,1)]),(0,[(0,0,1)]),(0,[(3,1,3)]),(3,[(0,0,1)]),(1,[(3,0,3),(1,4,1)]),(0,[(0,1,3),(1,4,2)]),(0,[(1,1,3)]),(0,[(1,0,1)]),(0,[(2,0,3)]),(1,[(3,0,3),(3,4,1)]),(1,[(2,0,3),(1,4,1)]),(0,[(3,0,3)]),(0,[(3,0,3),(1,4,2)]),(1,[(0,0,1),(1,0,1)]),(1,[(3,0,1),(1,4,2)]),(0,[(2,1,3)]),(0,[(3,0,3),(1,4,1)]),(0,[(2,0,3),(1,4,1)]),(1,[(2,0,3),(3,4,1)]),(0,[(0,0,3)]),(0,[(0,1,3)]),(1,[(3,0,3),(1,4,2)]),(1,[(3,1,3),(3,4,0)]),(0,[(1,0,3)]),(1,[(2,1,3),(3,4,0)]),(1,[(2,1,3),(1,4,2)]),(1,[(2,0,3),(1,4,2)]),(0,[(1,0,1),(2,4,3)]),(0,[(3,1,3),(2,1,3)]),(0,[(1,1,3),(2,4,2)]),(1,[(2,1,3),(1,4,0)]),(0,[(0,0,1),(1,4,3)]),(0,[(0,0,1),(1,4,2)]),(0,[(3,0,3),(3,4,1)]),(0,[(2,0,3),(3,4,1)]),(0,[(2,0,3),(1,4,2)]),(0,[(1,0,1),(2,4,2)])]
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[1,3,7,8,9,11,13,15,16,17,19,23,24,25],[0,2,4,5,6,10,12,14,18,20,21,22,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [2,8,128,256,512,2048,8192,32768,65536,131072,524288,8388608,16777216,33554432]
def s7_QM : List Nat := [1,4,16,32,64,1024,4096,16384,262144,1048576,2097152,4194304,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 61 61 262143 14 18 262144 (ofL [18014467229220865,281476050456576,4398063288384,18014467229220865]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[0,1,2,3,5,4,6,7,8,10,12,14,16,9,13,11],[18,17,15,25,19,21,20,22,24,26,62,63,64,74,82,66],[69,290,61,65,67,71,75,80,84,87,90,92,135,30,31,32],[68,70,72,73,81,83,85,86,209,23,76,77,78,88,91,93],[100,120,123,174,208,226,323,324,79,89,101,114,124,133,141,159],[160,183,187,195,207,218,219,29,39,94,97,98,103,105,109,113],[115,117,122,131,150,156,157,158,178,182,184,186,188,228,230,245],[250,293,294,319,331,27,33,96,99,102,107,108,118,119,127,130],[132,137,142,143,144,145,149,163,165,166,172,173,177,181,189,191],[192,193,197,216,229,231,232,235,236,244,246,249,275,276,284,296],[298,299,311,325,327,328,332,401,28,34,35,36,37,38,44,47],[49,104,106,110,111,112,116,125,126,128,134,140,147,148,151,153],[155,164,167,168,169,170,175,185,194,201,202,204,206,211,215,220],[233,234,239,242,248,254,255,262,271,272,280,281,285,289,297,300],[306,308,313,318,321,326,330,622,654,40,42,95,129,136,138,139],[146,154,161,162,171,179,180,190,196,198,199,200,205,210,213,214],[217,221,222,223,224,225,227,238,240,241,243]]
def s7_d_3 : List (List Nat) := [[Jn,Ji,Jg,JD],[Jl,Ja,Jf,Kt],[Jl,Ja,Jf,Kf],[Ji,Vx,Jf,Jc],[Ji,Jf,Jh,KR],[Ji,Jf,Jh,Qf],[Q4,Jf,Jh,Jc],[0x5476547654765476,Jf,Jb,Jc],[K1,Jf,Jb,Jm],[KB,Jf,Jb,Jc],[KB,Jf,Jb,JI],[KB,Jf,Jb,JJ],[JH,Qa,Jb,Jc],[Jq,Jf,Jb,JQ],[Jq,Jf,Jb,Jm],[Jq,Jf,Jb,Kv],[Jq,Jf,JZ,Jc],[Jq,Jf,J0,Jc],[Vt,Jf,Jb,Jc],[Kn,Jf,Jb,KO],[Kn,Jf,Jb,JJ],[Kn,Jf,J0,Jc],[Ja,0xfcdefcdefcdefcde,Jb,Jc],[Ja,Jf,Jt,JQ],[Ja,Jf,Jt,Jm],[Ja,Jf,Jt,JI],[Ja,Jf,Jt,JJ],[Ja,Jf,Jw,Jm],[Ja,Jf,Jw,JJ],[Ja,Jf,Kt,Jm],[Ja,Jf,Kf,JI],[Ja,Jf,Kf,JJ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelN_nil true s7_T 2) rfl rfl (by decide +kernel)
def s7_x_3 := toC16 s7_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_n_3 : 32 = s7_d_3.length := rfl
def s7_d_4 : List (List Nat) := [[Jn,Ji,Jg,Jd,Jo],[Jn,Ji,JD,Jd,Je],[Jn,Ji,Jd,Jf,Jo],[Jn,Ji,Jf,Jh,Jc],[Jn,Jg,JD,Ja,Jb],[Jn,JH,Jf,Jb,Jc],[Jn,Jq,Jf,Jb,Jc],[Jn,Jd,Jf,KP,Jc],[Jl,Ji,Jg,Jd,JB],[Jl,Ji,Jd,Je,VY],[Jl,Ji,Jd,Jf,JB],[Jl,Jg,JD,Ja,Jb],[Jl,KZ,Ja,Jf,Jb],[Jl,Kj,Ja,Jf,Jb],[Jl,Ja,Jd,Je,Kt],[Jl,Ja,Jd,Je,Kf],[Jl,Ja,Jf,Jt,Jc],[Jl,Ja,Jf,Jw,Jc],[J9,Ja,KJ,Jb,Jc],[Ju,JX,Jf,Jb,Jc],[Ju,JM,Jf,Jb,Jc],[Ju,Jq,Jf,Jb,Jc],[Ju,Ja,Jf,Jb,Jx],[Ju,Ja,Jf,Jb,V4],[Ju,Ja,Jf,Jb,JQ],[Ju,Ja,Jf,Jb,Jm],[Ju,Ja,Jf,Jt,Jc],[Kg,Ja,Jf,Jb,KO],[Kg,Ja,Jf,Jb,JJ],[Q1,Ja,Jf,Jb,Jc],[Q2,Ja,Jf,Jb,Jc],[Q3,Ja,Jf,Jb,Jc],[Qm,Ja,Jf,Jb,Jc],[Qn,Ja,Jf,Jh,Jc],[Ji,Jg,JD,Ja,Jc],[Ji,Jg,Jd,Jb,JG],[Ji,JX,Jf,Jh,Jc],[Ji,KA,Jf,Jh,Jc],[Ji,JM,Jf,Jh,Jc],[Ji,Jk,Jf,Jh,Jc],[Ji,Jq,Jf,Jb,Jc],[Ji,Jq,Jf,Jh,Jc],[Ji,Ja,JS,Jf,Jc],[Ji,Ja,KJ,Jp,Jc],[Ji,Ja,Jf,Jt,Jc],[Ji,Ja,Jf,Jw,Jc],[Ji,Ja,Jf,Jx,Jh],[Ji,Ja,Jf,Jh,Jm],[Ji,KC,Jd,Jf,Jc],[Ji,Jd,Je,Jb,0xff555500ff555500],[Ji,Jd,Je,Jh,Qf],[Ji,Jd,Jf,Jb,KR],[Ji,Jd,Jf,Jb,JG],[Ji,Jf,Jh,Jc,JB],[Q4,Jd,Jf,Jb,Jc],[Q5,Ja,Jf,Jb,Jc],[Qp,Ja,Jf,Jb,Jc],[Jr,Ja,Jf,Jt,Jc],[J2,Ja,Jf,Jh,Jc],[Js,Kh,Ja,Jh,Jc],[Js,Kn,Jf,Jb,Jc],[Js,Ja,JS,Jf,Jc],[Js,Ja,JF,Jh,Jc],[Js,Ja,JA,Jb,Jc],[Js,Ja,JA,Jh,Jc],[Js,Ja,Jf,KO,Jh],[Js,Ja,Jf,Jt,Jc],[Js,Ja,Jf,Jw,Jc],[Js,Ja,Jf,Jh,JJ],[Q6,Ja,Jf,Jh,Jc],[Kw,Ja,Jf,Jh,Jc],[Kx,Ja,Jf,Jh,Jc],[Q7,Ja,Jf,Jh,Jc],[Ka,Jq,Jf,Jb,Jc],[Qq,Ja,Jf,Jb,Jc],[Qr,Ja,Jf,Jh,Jc],[Q8,Ja,Jd,Jb,Jc],[Q8,Ja,JA,Jb,Jc],[0x03cc03cc03cc03cc,Ja,JF,Jf,Jc],[0x03fc03fc03fc03fc,Ja,Jd,Jb,Jc],[Jy,Jq,Jf,Jb,Jc],[0x0f3c0f3c0f3c0f3c,Ja,Jd,Jb,Jc],[Qu,Ja,Jd,Je,Jx],[0x0ffc0ffc0ffc0ffc,Ja,Jd,Jb,Jc],[Ve,Ja,Jf,Jb,Jc],[Jj,JM,JP,Jb,Jc],[Jj,Ja,Jf,Jb,JQ],[Jj,Ja,Jf,Jb,Jm],[Jj,Ja,Jf,Jb,JI],[Jj,Ja,Jf,Jb,JJ],[Vf,Ja,Jf,Jb,Jc],[0x3030103030301030,Ja,Ko,Jb,Jc],[Jg,Vj,Ja,Jb,Jc],[Jg,KY,Ja,Jb,Jc],[Jg,KY,Ja,Jb,JG],[Jg,JD,Jk,Ja,Jc],[Jg,JD,Ja,JT,Jc],[Jg,JD,Ja,Jw,Jc],[Jg,Qz,Ja,Jb,Jc],[Jg,Kl,Jd,Jb,Jc],[Jg,JH,Jd,Jb,JG],[Jg,JH,JU,Jb,Jc],[Jg,Ja,Jd,JT,Jm],[Jg,Ja,Jd,0xff007500ff007500,Jc],[Jg,Ja,Jd,VS,Jc],[Jg,Ja,Jd,Jb,QU],[Jg,Ja,Jd,Jb,0xffff008affff008a],[Jg,Ja,Jd,Jb,0xffff00baffff00ba],[Jg,Ja,Jd,Jb,Qc],[Jg,Ja,Jd,VU,Jc],[Jg,Ja,Jd,0xff00ff8aff00ff8a,Jc],[Jg,Ja,Jd,Jw,Jm],[Jg,Ja,VD,Jb,Jc],[Jg,Ja,QI,Jb,Jc],[Jg,Ja,Ko,Jb,Jc],[Jg,Ja,JU,Jb,KQ],[Jg,Ja,VE,Jb,Jc],[Jg,Ja,Kb,Jb,Jc],[Jg,Ja,JE,JT,Jc],[Jg,Ja,JE,Jb,Jx],[Jg,Ja,JE,Jb,Jm],[Jg,Ja,JE,Jw,Jc],[Jg,Ja,VF,Jb,Jc],[Jg,Ja,KI,Jb,Jc],[Jg,Ja,Qa,Jb,Jc],[Jg,Ja,QP,Jb,Jc],[Jg,Ja,Jf,Jb,Jm],[Jg,Ja,Jf,Jb,JJ],[Jg,K4,JU,Jb,Jc],[0x3030323030303230,Ja,Jd,Jb,Jc],[0x3030ba303030ba30,Ja,Jd,Jb,Jc],[Qw,Ja,Jf,Jb,Jc],[JR,Ja,JV,Jb,Jc],[JR,Ja,JA,Jb,Jc],[KX,Ja,Jf,Jb,Jc],[KX,Ja,Jf,Jb,Jm],[Kz,Ja,Jf,Jb,Jc],[Kz,Ja,Jf,Jb,JI],[Kz,Ja,Jf,Jb,JJ],[Vl,Ja,Jd,Je,Jm],[JX,Jd,Jf,Jb,Jm],[JX,Jf,Jb,Jt,Jc],[0x5474547454745474,Ja,Jf,Jb,Jc],[QA,Ja,Jf,Jh,Jc],[0x5566556655665566,Jd,Je,Jb,Jc],[Kl,0xaa550000aa550000,Jd,Je,Jb],[Kl,Jd,Je,Jb,Jx],[Kl,Jd,Jf,Jb,Jc],[Vn,Jk,Ja,Jf,Jc],[0x8888a8aa8888a8aa,Jd,Je,Jb,Jc],[K1,Ja,Jf,Jb,Jc],[K1,Jd,Je,Jb,Jm],[KB,Jd,Je,Jb,Jc],[KB,Jd,Je,Jb,JI],[Km,JP,Je,Jb,Jc],[JH,Jk,Jf,Jb,Jc],[JH,Jd,Je,Jb,JG],[Vs,Ja,Jf,Jh,Jc],[QB,Ja,Jf,Jb,Jc],[JM,Jd,Je,Jb,Jm],[JM,Jd,Jf,Jb,Jm],[JM,Jf,Jb,Jt,Jc],[QC,Jf,Jb,Jh,Jc],[Jk,Ja,JS,Jf,Jc],[Jk,Ja,Jf,Jt,Jc],[Jk,Ja,Jf,Jw,Jc],[QD,Ja,Jf,Jh,Jc],[QE,Ja,Jf,Jb,Jc],[Jq,Jd,Je,Jb,JQ],[Jq,Jd,Je,Jb,Jm],[Jq,Jd,Je,JZ,Jc],[Jq,J4,Jf,Jb,Jc],[Jq,Jf,QR,Jb,Jc],[Jq,Jf,Jb,JC,Jc],[Jq,Jf,Jb,Qb,Jc],[Jq,Jf,Jb,Jc,JB],[Vt,Jd,Je,Jb,Jc],[Kn,Jf,Jb,Jh,Jc],[Ja,KC,KF,Jf,Jc],[Ja,KC,Jf,Jh,Jc],[Ja,Vx,Jf,Jb,Jc],[Ja,J3,KF,Jf,Jc],[Ja,J3,Jf,Jh,Jc],[Ja,Vz,Jf,Jb,Jc],[Ja,QH,Jf,Jb,Jc],[Ja,Jd,0xcffccffccffccffc,Jb,Jc],[Ja,Jd,0xd2d2d2d2d2d2d2d2,Jb,Jc],[Ja,Jd,0xdd22dd22dd22dd22,Je,Jc],[Ja,Jd,0xf05af05af05af05a,Jb,Jc],[Ja,Jd,Je,Jb,0xff0f000aff0f000a],[Ja,Jd,Je,Jb,0xff5f000aff5f000a],[Ja,Jd,Je,Jb,0xfff500a0fff500a0],[Ja,Jd,Je,0xff22ff02ff22ff02,Jc],[Ja,Jd,Je,Jt,JQ],[Ja,Jd,Je,Jt,Jm],[Ja,Jd,Je,Jt,JI],[Ja,Jd,Je,Jw,Jm],[Ja,Jd,Je,0xff33ff02ff33ff02,Jc],[Ja,Jd,Je,VX,Jc],[Ja,Jd,Je,VX,J5],[Ja,Jd,Je,Kt,Jm],[Ja,Jd,Je,Kf,JI],[Ja,Jd,0xfcfc54fcfcfc54fc,Jb,Jc],[Ja,Jd,Jf,Jb,0xffff00a8ffff00a8],[Ja,Jd,Jf,Jb,Qc],[Ja,Jd,Jf,Jb,0xffff00feffff00fe],[Ja,Jd,Jf,Jb,0xffff02aaffff02aa],[Ja,Jd,Jf,Jb,0xffff54fcffff54fc],[Ja,Ko,Jf,Jb,Jc],[Ja,Ko,0xfcfcfefcfcfcfefc,Jb,Jc],[Ja,JS,JF,Jf,Jc],[Ja,Kb,Kr,Jb,Jc],[Ja,Kb,Je,Jb,Jx],[Ja,Kb,Je,Jb,Jm],[Ja,JE,Je,Jx,Jh],[Ja,KD,JV,Jb,Jc],[Ja,VL,Jf,Jb,Jc],[Ja,KF,Jf,Jb,Jc],[Ja,Je,KI,Jh,Jc],[Ja,Je,JA,Jt,Jc],[Ja,Je,KJ,Jb,Jx],[Ja,Je,KJ,Jb,Jm],[Ja,VM,Jf,Jb,Jc],[Ja,KH,Jf,Jh,Jc],[Ja,VN,Jf,Jb,Jc],[Ja,JF,Jf,Jt,Jc],[Ja,JF,Jf,Jw,Jc],[Ja,0xfc20fc20fc20fc20,Jf,Jb,Jc],[Ja,KI,Jf,Jh,Jc],[Ja,JA,Jb,J1,Jc],[Ja,Jf,Ks,QQ,Jc],[Ja,Jf,Ks,Jh,Jc],[Ja,Jf,QQ,Jb,Jc],[Ja,Jf,VP,Jh,Jc],[Ja,Jf,0xfe22fe22fe22fe22,Jb,Jc],[Ja,Jf,VQ,Jb,Jc],[Ja,Jf,VR,Jh,Jc],[Ja,Jf,KK,Jh,Jc],[Ja,Jf,Kd,Jh,Jc],[Ja,Jf,KL,Jh,Jc],[Ja,Jf,KM,Jh,Jc],[Ja,Jf,VT,Jh,Jc],[Ja,Jf,Jb,VW,Jc],[Ja,Jf,Jb,Kt,Jc],[Ja,Jf,Jb,Kf,Jc],[Ja,Jf,Jb,QS,Jc],[Ja,Jf,Jb,VZ,Jc],[Ja,Jf,Jb,V0,Jc],[Ja,Jf,Jb,V1,Jc],[Ja,Jf,Jb,V2,Jc],[Ja,Jf,Jb,V3,Jc],[Ja,Jf,Jb,Jh,JQ],[Ja,Jf,Jb,Jh,V5],[Ja,Jf,Jb,Jh,Jm],[Ja,Jf,Jb,Jh,JI],[Ja,Jf,Jb,Jh,JJ],[Ja,Jf,Jb,Jh,Kv],[Ja,Jf,Jb,Jh,Qd],[Ja,Jf,Jb,Jh,J5],[Ja,Jf,Jb,Jh,KR],[Ja,Jf,Jb,Jh,JG],[Ja,Jf,Jb,Jh,Qf],[Ja,Jf,Jb,QT,Jc],[Ja,Jf,Jb,Ku,Jc],[Ja,Jf,JZ,Jh,Jc],[Ja,Jf,KN,Jh,Jc],[Ja,Jf,VV,Jh,Jc],[Ja,Jf,J0,Jh,Jc],[Ja,Jf,J0,QT,Jc],[Ja,Jf,Jt,Jc,Jo],[Ja,Jf,Jw,Jc,Jo],[Ja,Jf,JW,Jh,Jc],[Ja,Jf,JW,Ku,Jc],[Ja,Jf,KP,Jh,Jc],[Ja,Jf,KP,Ku,Jc],[Vw,Jf,Jb,Jh,Jc],[Vy,Jf,Jb,Jh,Jc]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_4 : LevelN true s7_T 4 s7_d_4 := levelStep_fast (nl := 32) (nx := s7_x_3) (decHints s7_P 100 [0xcfb00f8d0e7c140f,0x7b2c17f5dad0cfb0,0xccdc17f1bdbcdc2c,0xc1c7cd0f1e0f9d9b,0x9c8c4c20fbdbc4c8,0xd10f3e0feccc9dcd,0x20f01eccdbddc31f,0xc5ce0f20f8de20df,0xd5c10d7d30fac6df,0x0f5d00fbc2c03ac6,0xfc20fcdbddcad1cd,0x2c30cfb19c3ad30f,0x3c10f00f4c8cfdbc]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
def s7_x_4 := toC16 s7_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_n_4 : 277 = s7_d_4.length := rfl
def s7_d_5 : List (List Nat) := [[KS,Jg,Ja,Jd,Jb,Jc],[KS,Ja,Jd,Jf,Jb,Jc],[1082331758844,Ja,Jd,Jf,Jb,Jc],[QZ,Jg,Ja,Jd,Jb,Jc],[Q0,Jg,Ja,Jd,Jb,Jc],[Qh,Jj,Ja,Jf,Jb,Jc],[0x00008a8a00008a8a,Jg,Ja,Jd,Jb,Jc],[0x0000a8a80000a8a8,Ja,Jd,Jf,Jb,Jc],[Qi,Jg,Ja,Jd,Jb,Jc],[Qi,Ja,Jd,Jf,Jb,Jc],[Jn,Ji,Jg,Jd,Jb,Jc],[Jn,Ji,Jd,Je,Jh,Jc],[Jn,Ji,Jd,Je,Jp,Jc],[Jn,Ji,Jd,Je,Jo],[Jn,Ji,Jd,Jf,Jb,Jc],[Jn,Jj,Ja,Jf,Jb,Jc],[Jn,Jg,JH,Jd,Jb,Jc],[Jn,Jg,Ja,Jd,Jb,KQ],[Jn,Jg,Ja,Jd,Jb,JO],[Jn,Jg,Ja,Jd,Jb,Jo],[Jn,Jg,Ja,JU,Jb,Jc],[Jn,Jg,Ja,Jf,Jb,Jc],[Jn,Jg,K4,Jd,Jb,Jc],[Jn,Jg,Jd,Jb,JC,Jc],[Jn,Kj,Ja,Jd,Je,Jb],[Jn,JD,Ja,Jd,Je,Jb],[Jn,JX,Jd,Jf,Jb,Jc],[Jn,JH,Jd,Je,Jb,Jc],[Jn,JM,Jd,Je,Jb,Jc],[Jn,JM,Jd,Jf,Jb,Jc],[Jn,Jq,Jd,Je,Jb,Jc],[Jn,Ja,Jd,Jf,Jb,Jo],[Jn,Ja,Jf,Jb,Jh,Jc],[Jn,Jd,Jf,Jb,JC,Jc],[0x0000baba0000baba,Jg,Ja,Jd,Jb,Jc],[0x0000cf000000cf00,Jg,Ja,Jd,Jb,Jc],[J7,Jj,Ja,Jf,Jb,Jc],[J7,Ja,Jf,Jb,Jh,Jc],[Qj,Jg,Ja,Jd,Jb,Jc],[Qj,Ja,Jd,Jf,Jb,Jc],[0x0000fc000000fc00,Ja,Jd,Jf,Jb,Jc],[J8,Jj,Ja,Jf,Jb,Jc],[J8,Jg,Ja,Jf,Jb,Jc],[J8,Ja,Jd,Jf,Jb,Jo],[J8,Ja,Jf,Jb,Jh,Jc],[0x0000fefe0000fefe,Ja,Jd,Jf,Jb,Jc],[Jl,Ji,Jg,Ja,Jd,Jc],[Jl,Ji,Ja,Jd,Jf,Jc],[Jl,Ji,Jd,Je,JB],[Jl,Js,Ja,Jd,Je,Jc],[Jl,Js,Ja,Jd,Jf,Jc],[Jl,Qt,Ja,Jd,Je,Jb],[Jl,Ky,Ja,Jd,Je,Jb],[Jl,Jj,Ja,Jf,Jb,Jc],[Jl,Jg,Jk,Ja,Jd,Jc],[Jl,Jg,Ja,Jd,JT,Jc],[Jl,Jg,Ja,Jd,Jb,KQ],[Jl,Jg,Ja,Jd,Jb,JB],[Jl,Jg,Ja,Jd,Jb,JO],[Jl,Jg,Ja,Jd,Jb,Jo],[Jl,Jg,Ja,Jd,Jw,Jc],[Jl,Jg,Ja,Jf,Jb,Jc],[Jl,KZ,Ja,Jd,Je,Jb],[Jl,Kj,Ja,Jd,Je,Jb],[Jl,JD,Ja,Jd,Je,Jb],[Jl,Jk,Ja,Jd,Jf,Jc],[Jl,Ja,Jd,Je,Jt,Jc],[Jl,Ja,Jd,Je,Jw,Jc],[Jl,Ja,Jd,JF,Jf,Jc],[Jl,Ja,Jd,Jf,Jb,JB],[Jl,Ja,Jd,Jf,Jb,JO],[Jl,Ja,Jd,Jf,Jb,Qg],[Jl,Ja,Jd,Jf,Jb,Jo],[Jl,Ja,JS,Jf,Jb,Jc],[Jl,Ja,Jf,Jb,Jh,Jc],[0x0000ff300000ff30,Jg,Ja,Jd,Jb,Jc],[Qk,Jg,Ja,Jd,Jb,Jc],[Qk,Ja,Jd,Jf,Jb,Jc],[Ql,Ja,Jf,Jb,Jh,Jc],[KT,Jg,Ja,Jd,Jb,Jc],[KT,Ja,Jd,Jf,Jb,Jc],[0x0000fffc0000fffc,Ja,Jd,Jf,Jb,Jc],[J9,Jg,Ja,Jd,Jb,Jc],[J9,Ja,Jd,Kr,Jb,Jc],[J9,Ja,Jd,Je,Jb,Jx],[J9,Ja,Jd,Je,Jb,Jm],[Ju,Ji,Ja,Jf,Jb,Jc],[Ju,Jj,Ja,Jf,Jb,Jc],[Ju,KA,Jd,Je,Jb,Jc],[Ju,Jq,Jd,Je,Jb,Jc],[Ju,Ja,Jd,Kp,Je,Jc],[Ju,Ja,Jd,Je,Jb,Jx],[Ju,Ja,Jd,Je,Jb,V4],[Ju,Ja,Jd,Je,Jb,JQ],[Ju,Ja,Jd,Je,Jb,Jm],[Ju,Ja,Jd,Je,Jt,Jc],[Ju,Ja,JE,Je,Jb,Jc],[Ju,Ja,Je,Jf,Jb,Jc],[Ju,Ja,Jf,Jb,Jh,Jc],[Ju,Ja,Jf,Jb,Jc],[Kg,Js,Ja,Jf,Jb,Jc],[Kg,Ki,Ja,Jd,Jb,Jc],[Kg,Ja,Jf,Jb,Jh,Jc],[Q1,Ja,Jd,Je,Jb,Jc],[Q2,Ja,Jd,Je,Jb,Jc],[Q3,Ja,Jd,Je,Jb,Jc],[Qm,Jg,Ja,Jd,Jb,Jc],[Qm,Ja,Jd,Je,Jb,Jc],[KU,Ja,Jd,Je,Jb,Jx],[KU,Ja,Jd,Je,Jb,Jm],[KU,Ja,Jd,JY,Jb,Jc],[Qn,Ja,Jd,Je,Jb,Jc],[Qn,Ja,Jd,Jf,Jb,Jc],[0x00aa000a00aa000a,Ja,Jd,Je,Jb,Jc],[0x00aa00a000aa00a0,Ja,Jd,Je,Jb,Jc],[Ji,0x00aaffaa00aaffaa,Ja,Jd,Je,Jc],[Ji,Jz,Jg,Ja,Jd,Jc],[Ji,Jz,Ja,Jd,Je,Jx],[Ji,Jz,Ja,Jd,Je,Jm],[Ji,Qu,Ja,Jd,Je,Jc],[Ji,Jj,Ja,Jf,Jb,Jc],[Ji,Jg,JK,Jd,Jb,Jc],[Ji,Jg,Jk,Jd,Jb,Jc],[Ji,Jg,Ja,Jd,JT,Jc],[Ji,Jg,Ja,Jd,Jb,Jx],[Ji,Jg,Ja,Jd,Jb,Jm],[Ji,Jg,Ja,Jd,Jw,Jc],[Ji,Jg,Ja,Jd,Jp,Jc],[Ji,Jg,Ja,Jd,Jc,Jo],[Ji,Jg,Ja,JE,Jb,Jc],[Ji,Jg,Ja,Jf,Jb,Jc],[Ji,Jg,Jd,Jb,Jc,JB],[Ji,Jv,Ja,Jd,Je,Jx],[Ji,Jv,Ja,Jd,Je,Jm],[Ji,Jv,Ja,Je,Jh,Jc],[Ji,JR,Ja,Jd,Je,Jc],[Ji,JD,Ja,Jd,Je,Jc],[Ji,Vl,Ja,Jd,Je,Jc],[Ji,JX,Jd,Jf,Jb,Jc],[Ji,JK,Jd,Je,Jb,Jx],[Ji,JK,Jd,Jf,Jb,Jc],[Ji,KA,Jd,Je,Jh,Jc],[Ji,Kl,Jd,Je,Jb,Jc],[Ji,JM,Jd,Je,Jb,Jc],[Ji,JM,Jd,Jf,Jb,Jc],[Ji,Jk,Jd,Je,Jb,Jx],[Ji,Jk,Jd,Je,Jh,Jc],[Ji,Jk,Jd,Je,Jp,Jc],[Ji,Jk,Jd,Jf,Jb,Jc],[Ji,K2,Jd,Je,Jb,Jc],[Ji,Jq,Jd,Je,Jb,Jc],[Ji,Jq,Jd,Je,Jh,Jc],[Ji,QF,Jd,Je,Jb,Jc],[Ji,K3,Jd,Je,Jb,Jc],[Ji,Ja,Jd,JS,Je,Jc],[Ji,Ja,Jd,JT,Je,Jc],[Ji,Ja,Jd,JV,Je,Jc],[Ji,Ja,Jd,Kp,Je,Jc],[Ji,Ja,Jd,Kr,Jp,Jc],[Ji,Ja,Jd,Je,KG,Jc],[Ji,Ja,Jd,Je,KK,Jc],[Ji,Ja,Jd,Je,Kd,Jc],[Ji,Ja,Jd,Je,Jb,QU],[Ji,Ja,Jd,Je,Jb,JQ],[Ji,Ja,Jd,Je,Jb,0xffff00a0ffff00a0],[Ji,Ja,Jd,Je,Jb,Jm],[Ji,Ja,Jd,Je,Jb,JI],[Ji,Ja,Jd,Je,JZ,Jc],[Ji,Ja,Jd,Je,KN,Jc],[Ji,Ja,Jd,Je,Ke,Jc],[Ji,Ja,Jd,Je,Jt,Jc],[Ji,Ja,Jd,Je,Jw,Jc],[Ji,Ja,Jd,Je,Jx,Jh],[Ji,Ja,Jd,Je,Jx,Jp],[Ji,Ja,Jd,Je,Jh,Jm],[Ji,Ja,Jd,Je,Jp,Jm],[Ji,Ja,Jd,Jf,Jb,Jx],[Ji,Ja,Jd,Jf,Jb,Jm],[Ji,Ja,Jd,Jf,Jc,Jo],[Ji,Ja,Kb,Je,Jb,Jc],[Ji,Ja,JE,Je,Jh,Jc],[Ji,Ja,Je,JA,Jb,Jc],[Ji,Ja,Je,KJ,Jb,Jc],[Ji,Ja,Je,Jf,Jh,Jc],[Ji,Ja,Jf,Jb,Jh,Jc],[Ji,Ja,Jf,Jh,Jc],[Ji,Jd,Je,Jb,VY,Jc],[Ji,Jd,Je,Jb,JG],[Ji,Jd,Je,Jh,Jc,JB],[Ji,Jd,Jf,Jb,Jc,JB],[0x00aa0aaa00aa0aaa,Ja,Jd,Je,Jb,Jc],[0x00aaa0aa00aaa0aa,Ja,Jd,Je,Jb,Jc],[0x00aaf0fa00aaf0fa,Ja,Jd,Je,Jb,Jc],[0x00ba00ba00ba00ba,Jg,Ja,Jd,Jb,Jc],[0x00cc00ee00cc00ee,Ja,Jd,Je,Jb,Jc],[0x00cc00fc00cc00fc,Ja,Jd,Je,Jb,Jc],[Q5,Ja,Jd,Je,Jb,Jc],[Qp,Ja,Jd,Je,Jb,Jc],[Qp,Ja,JP,Je,Jb,Jc],[0x00ec00ec00ec00ec,Ja,Jd,Je,Jb,Jc],[KV,Ja,Jd,Je,Jb,0xff110000ff110000],[KV,Ja,Jd,Je,Jb,V6],[Jr,Qs,Ja,Jd,Jb,Jc],[Jr,Ki,Ja,Jd,Jb,Jc],[Jr,Ky,Ja,Jd,Jb,Jc],[Jr,Jj,Ja,Jf,Jb,Jc],[Jr,Ja,Jd,JV,Jb,Jc],[Jr,Ja,Jd,Kp,Je,Jc],[Jr,Ja,Jd,Je,Kd,Jc],[Jr,Ja,Jd,Je,Jb,Jm],[Jr,Ja,Jd,Je,Jb,JG],[Jr,Ja,Jd,Je,JZ,Jc],[Jr,Ja,Jd,Je,Jt,Jc],[Jr,Ja,Jd,K6,Jb,Jc],[Jr,Ja,Jd,JY,Jb,Jc],[Jr,Ja,Jf,Jb,Jh,Jc],[0x00f000fa00f000fa,Ja,Jd,Je,Jb,Jc],[0x00f0aafa00f0aafa,Ja,Jd,Je,Jb,Jc],[0x00f200f200f200f2,Ja,Jd,Je,Jb,Jc],[J2,Jg,Ja,Jd,Jb,Jc],[J2,Jv,Ja,Jd,Je,Jc],[J2,Ja,Jd,Je,Jb,0xff050000ff050000],[J2,Ja,Jd,Je,Jb,Qc],[J2,Ja,Jd,Je,Jh,Jc],[J2,Ja,Jd,Jf,Jb,Jc],[Js,Kh,Ja,Jd,Jb,Jc],[Js,Jz,Ja,Jd,Jb,Jc],[Js,Jj,Ja,Jf,Jb,Jc],[Js,Jg,Ja,Jf,Jb,Jc],[Js,Ja,Jd,JN,Jb,Jc],[Js,Ja,Jd,Je,Jb,KO],[Js,Ja,Jd,Je,Jb,JJ],[Js,Ja,Jd,Je,Jc,Jo],[Js,Ja,Jd,JF,Jb,Jc],[Js,Ja,Jd,Jf,Jb,KO],[Js,Ja,Jd,Jf,Jb,JJ],[Js,Ja,Jd,Jf,Jc,Jo],[Js,Ja,Je,Jf,Jh,Jc],[Js,Ja,Jf,Jb,Jh,Jc],[Js,Ja,Jf,Jh,Jc],[Q6,Ja,Jd,Jf,Jb,Jc],[0x00ff003000ff0030,Jg,Ja,Jd,Jb,Jc],[Kw,Jg,Ja,Jd,Jb,Jc],[Kw,Ja,Jd,Je,Jh,Jc],[Kw,Ja,Jd,Jf,Jb,Jc],[Kx,Jg,Ja,Jd,Jb,Jc],[Kx,Ja,Jd,Je,Jh,Jc],[Kx,Ja,Jd,Jf,Jb,Jc],[Q7,Ja,Jd,Jf,Jb,Jc],[Ka,Qx,Ja,Jd,Jb,Jc],[Ka,Ja,Jd,QK,Jb,Jc],[Ka,Ja,Jf,Jb,Jh,Jc],[Qq,Ja,Jd,Je,Jb,Jc],[Qq,Ja,Je,JA,Jb,Jc],[Qr,Ja,Jd,Je,Jb,Jc],[Qr,Ja,Jd,Jf,Jb,Jc],[Kh,JR,Ja,Jd,Jb,Jc],[Kh,Ja,Jf,Jb,Jh,Jc],[Q9,Jg,Ja,Jd,Jb,Jc],[Jy,0x3a3a3a3a3a3a3a3a,Ja,Jd,Jb,Jc],[Jy,Jq,Jd,Je,Jb,Jc],[Jy,Ja,Jd,Je,Jb,Jm],[Jy,Ja,Jf,Jb,Jh,Jc],[0x0a0aff0a0a0aff0a,Ja,Jd,Je,Jb,Jc],[Va,Ja,Jd,Jf,Jb,Jc],[0x0eee0eee0eee0eee,Ja,Jd,Je,Jb,Jc],[Jz,Jg,Jk,Ja,Jd,Jc],[Jz,JR,Ja,Jd,Jb,Jc],[Jz,0x3f303f303f303f30,Ja,Jd,Jb,Jc],[Jz,Ja,Jd,KD,Jb,Jc],[Jz,Ja,Jd,Jb,Jw,Jc],[Jz,Ja,Jf,Jb,Jh,Jc],[Qs,Jg,Ja,Jd,Jb,Jc],[Ki,Ja,Jf,Jb,Jh,Jc],[0x0f0f000a0f0f000a,Ja,Jd,Je,Jb,Jm],[Qt,Jg,Ja,Jd,Jb,Jc],[Ky,Jg,Ja,Jd,Jb,Jc],[Qu,Ja,Jd,Je,Jb,Jc],[Vc,Ja,Jd,Jb,Jp,Jc],[Vc,Ja,Jd,Jb,Jc],[Qv,Jj,Ja,Jf,Jb,Jc],[Qv,Ja,Jd,K7,Jb,Jc],[0x2022202220222022,Ja,Jd,Je,Jb,Jc],[Vd,Jg,Ja,Jd,Jb,Jc],[Vd,Ja,Jd,Je,Jb,Jc],[KW,Jj,Ja,Jf,Jb,Jc],[KW,Ja,Jd,Je,Jt,Jc],[0x2202220222022202,Ja,Jd,Je,Jb,Jc],[0x2220222022202220,Ja,Jd,Je,Jb,Jc],[Ve,Ja,Jd,Je,Jb,Jc],[0x2222020222220202,Ja,Jd,Je,Jb,Jc],[0x2222202022222020,Ja,Jd,Je,Jb,Jc],[0x2222220022222200,Ja,Jd,Je,Jb,Jc],[Jj,JD,Ja,Je,Jb,Jc],[Jj,JX,Jf,Jb,Jc],[Jj,JM,Jf,Jb,Jc],[Jj,Jk,Ja,Jf,Jb,Jc],[Jj,Ja,Jd,Je,Ks,Jc],[Jj,Ja,Jd,Je,Jb,JQ],[Jj,Ja,Jd,Je,Jb,Jm],[Jj,Ja,Jd,Je,Jb,JI],[Jj,Ja,Jd,Je,Jb,Kv],[Jj,Ja,Jd,Je,J0,Jc],[Jj,Ja,JU,Je,Jb,Jc],[Jj,Ja,QJ,Je,Jb,Jc],[Jj,Ja,JE,Je,Jb,Jc],[Jj,Ja,KD,Je,Jb,Jc],[Jj,Ja,KE,Je,Jb,Jc],[Jj,Ja,QK,Jf,Jb,Jc],[Jj,Ja,JP,Jf,Jb,Jc],[Jj,Ja,Kp,Jf,Jb,Jc],[Jj,Ja,Kq,Je,Jb,Jc],[Jj,Ja,JN,Jf,Jb,Jc],[Jj,Ja,Je,JA,Jb,Jc],[Jj,Ja,JF,Jf,Jb,Jc],[Jj,Ja,Jf,Jb,Jt,Jc],[Jj,Ja,Jf,Jb,Jc,QW],[Jj,Ja,Jf,Jb,Jc,Jo],[0x2222f2f22222f2f2,Ja,Jd,Je,Jb,Jc],[Vf,Ja,Jd,Je,Jb,Jc],[0x22f222f222f222f2,Ja,Jd,Je,Jb,Jc],[0x2300230023002300,Ja,JP,Je,Jb,Jc],[0x2f222f222f222f22,Ja,Jd,Je,Jb,Jc],[Jg,Vg,Ja,Jd,Jb,Jc],[Jg,Qw,Ja,Jd,Jb,Jc],[Jg,Vh,Ja,Jd,Jb,Jc],[Jg,JD,Ja,Je,Jb,Jc],[Jg,JD,Ja,Jb,Jc],[Jg,JD,Ja,Jb,Jc,Jo],[Jg,JK,JH,Jd,Jb,Jc],[Jg,0x7500750075007500,Ja,Jd,Jb,Jc],[Jg,Vp,Ja,Jd,Jb,Jc],[Jg,0x8a008a008a008a00,Ja,Jd,Jb,Jc],[Jg,JH,Jk,Jd,Jb,Jc],[Jg,JH,Jd,Jb,Jc,JB],[Jg,Vr,Ja,Jd,Jb,Jc],[Jg,Jk,Ja,Jd,JT,Jc],[Jg,Jk,Ja,Jd,Jw,Jc],[Jg,Jk,Ja,Jd,Jp,Jc],[Jg,Jk,Ja,Jd,Jc,Jo],[Jg,Jk,Ja,Jf,Jb,Jc],[Jg,Jk,K4,Jd,Jb,Jc],[Jg,Jk,Jd,Jb,JC,Jc],[Jg,QE,Ja,Jd,Jb,Jc],[Jg,QF,Ja,Jd,Jb,Jc],[Jg,QG,Ja,Jd,Jb,Jc],[Jg,0xaaaa2020aaaa2020,Ja,Jd,Jb,Jc],[Jg,Vv,Ja,Jd,Jb,Jc],[Jg,K3,Ja,Jd,Jb,Jc],[Jg,Ja,0xba00ba00ba00ba00,Jd,Jb,Jc],[Jg,Ja,QH,Jd,Jb,Jc],[Jg,Ja,Jd,JT,Jc,Jo],[Jg,Ja,Jd,VG,Jb,Jc],[Jg,Ja,Jd,VH,Jb,Jc],[Jg,Ja,Jd,VI,Jb,Jc],[Jg,Ja,Jd,Je,Jb,Jm],[Jg,Ja,Jd,Je,Jb,JG],[Jg,Ja,Jd,K6,Jb,Jc],[Jg,Ja,Jd,QN,Jb,Jc],[Jg,Ja,Jd,JY,Jb,Jc],[Jg,Ja,Jd,KG,Jb,Jc],[Jg,Ja,Jd,K9,Jb,Jc],[Jg,Ja,Jd,KH,Jb,Jc],[Jg,Ja,Jd,QO,Jb,Jc],[Jg,Ja,Jd,0xff003000ff003000,Jb,Jc],[Jg,Ja,Jd,Kd,Jb,Jc],[Jg,Ja,Jd,KL,Jb,Jc],[Jg,Ja,Jd,KM,Jb,Jc],[Jg,Ja,Jd,Jb,JZ,Jc],[Jg,Ja,Jd,Jb,Ke,Jc],[Jg,Ja,Jd,Jb,QS,Jc],[Jg,Ja,Jd,Jb,Jc,Jm],[Jg,Ja,Jd,Jb,Jc,Qe],[Jg,Ja,Jd,Jb,Jc,QV],[Jg,Ja,Jd,Jb,Jc,JG],[Jg,Ja,Jd,Jb,Jc,0xffff8a8affff8a8a],[Jg,Ja,Jd,Jb,Jc,QX],[Jg,Ja,Jd,Jb,Jc,0xffffcf00ffffcf00],[Jg,Ja,Jd,Jb,Jc,0xffffff30ffffff30],[Jg,Ja,Jd,Jb,Jc,V8],[Jg,Ja,Jd,Jb,Jm],[Jg,Ja,Jd,Jb,JG],[Jg,Ja,Jd,Jw,Jc,Jo],[Jg,Ja,JU,Je,Jb,Jc],[Jg,Ja,JU,Jb,Jc],[Jg,Ja,JE,Je,Jb,Jc],[Jg,Ja,JE,Jb,Jc],[Jg,Ja,JF,Jf,Jb,Jc],[Jg,Ja,Jf,Jb,Jc,Jo],[0x3030323230303232,Ja,Jd,Je,Jb,Jc],[0x3030333030303330,Ja,Jd,Je,Jb,Jc],[Vg,Ja,Jd,Je,Jb,Jc],[Qw,Ja,Jd,Je,Jb,Jc],[0x3032303230323032,Ja,Jd,Je,Jb,Jc],[Vh,Ja,Jd,Je,Jb,Jc],[0x3130313031303130,Ja,Jd,Je,Jb,Jc],[0x3230323032303230,Ja,Jd,Je,Jb,Jc],[Qx,Ja,Jf,Jb,Jc],[Jv,Ja,Jd,Je,JW,Jc],[Jv,Ja,KE,Je,Jb,Jc],[Jv,Ja,JP,Je,Jb,Jc],[0x3302330233023302,Ja,Jd,Je,Jb,Jc],[Vi,Ja,Jd,Je,Jb,Jc],[Vi,Ja,Jd,Je,JW,Jc],[0x3320332033203320,Ja,Jd,Je,Jb,Jc],[Qy,Ja,Je,Jb,Jh,Jc],[Qy,Ja,Jf,Jb,Jc],[JR,Jk,Ja,Jd,Je,Jc],[JR,Ja,Jd,JN,Jb,Jc],[JR,Ja,Je,Jb,Jh,Jc],[JR,Ja,Jf,Jb,Jc],[KX,Ja,Jd,Je,Jb,Jc],[KX,Ja,Jd,Je,Jb,Jm],[Kz,Ja,Jd,Je,Jb,Jc],[Kz,Ja,Jd,Je,Jb,JI],[0x3333020233330202,Ja,Jd,Je,Jb,Jc],[Vj,Ja,Jd,Je,Jb,Jc],[Vk,Ja,Jd,Je,Jb,Jc],[Vk,Ja,Jd,Je,Jb,J5],[KY,Ja,Jd,Je,Jb,Jc],[KY,Ja,Jd,Je,Jb,JG],[0x3333202033332020,Ja,Jd,Je,Jb,Jc],[0x3333220033332200,Ja,Jd,Je,Jb,Jc],[KZ,Ja,Jf,Jb,Jc],[0x3333300033333000,Ja,Jd,Je,Jb,Jc],[Kj,Ja,Jf,Jb,Jc],[JD,Jk,Ja,Jd,Je,Jc],[JD,Ja,Je,Jb,Jh,Jc],[Qz,Ja,Jd,Je,Jb,Jc],[Qz,Ja,Je,Jb,Jc],[0x3b0a3b0a3b0a3b0a,Ja,Jd,Je,Jb,Jc],[Kk,Km,Jd,Je,Jb,Jc],[Kk,Ja,Jf,Jb,Jh,Jc],[0x5444544454445444,Ja,Je,JA,Jb,Jc],[JX,Ja,Jf,Jb,Jh,Jc],[QA,Ja,Jd,Je,Jb,Jc],[QA,Ja,Jd,Jf,Jb,Jc],[JK,JH,Jd,Je,Jb,Jc],[JK,Ja,Jf,Jb,Jh,Jc],[KA,Ja,Jf,Jb,Jh,Jc],[Kl,Jd,Je,Jb,Jc],[Vn,Jk,Ja,Jd,Je,Jc],[Vo,Jk,Ja,Jd,Je,Jc],[Vo,Ja,Jd,Je,Jb,Jc],[0x7350735073507350,Ja,Jd,Je,Jb,Jc],[Vp,Ja,Jd,Je,Jb,Jc],[0x888888aa888888aa,Ja,Jd,Je,Jb,Jc],[0x88888a8a88888a8a,Ja,Jd,Je,Jb,Jc],[0x8888a8a88888a8a8,Ja,Jd,Je,Jb,Jc],[K1,Ja,Jd,Je,Jb,Jc],[0x888a888a888a888a,Ja,Jd,Je,Jb,Jc],[0x88a888a888a888a8,Ja,Jd,Je,Jb,Jc],[Km,JL,Jd,Je,Jb,Jc],[0x8a888a888a888a88,Ja,Jd,Je,Jb,Jc],[JH,Jk,Jd,Je,Jb,Jc],[JH,Ja,Jf,Jb,Jc],[JH,Jd,Je,Jb,Jc,JB],[JL,Ja,Jd,Je,Jb,Jm],[JL,Ja,Jf,Jb,Jh,Jc],[Vs,Ja,Jd,Jf,Jb,Jc],[QB,Ja,Jd,Je,Jb,Jc],[QB,Ja,Je,JA,Jb,Jc],[JM,Ja,Jf,Jb,Jh,Jc],[QC,Jd,Je,Jb,Jc],[QC,Jd,Jf,Jb,Jc],[Jk,Ja,Jd,JS,Je,Jc],[Jk,Ja,Jd,JV,Je,Jc],[Jk,Ja,Jd,Je,Ke,Jc],[Jk,Ja,Jd,Je,Jt,Jc],[Jk,Ja,Jd,Je,Jw,Jc],[Jk,Ja,Jd,Jf,Jc,Jo],[Jk,Ja,Kq,Jf,Jb,Jc],[Jk,Ja,Je,Jf,Jh,Jc],[Jk,Ja,Jf,Jb,Jh,Jc],[Jk,Ja,Jf,Jh,Jc],[Jk,Jd,Jf,Jb,JC,Jc],[QD,Ja,Jd,Je,Jb,Jc],[QD,Ja,Jd,Jf,Jb,Jc],[K2,Ja,Jd,Jf,Jb,Jc],[K2,Jd,Je,Jb,JC,Jc],[QE,Ja,Jd,Je,Jb,Jc],[Jq,Ja,Je,Jf,Jb,Jc],[Jq,Ja,Jf,Jb,Jh,Jc],[Jq,Ja,Jf,Jb,Jc],[Jq,Jd,Je,J4,Jb,Jc],[Jq,Jd,Je,Jb,JC,Jc],[Jq,Jd,Je,Jb,Qb,Jc],[Jq,Jd,Je,Jb,Jc,JB],[Kn,Jd,Je,Jb,Jh,Jc],[QG,Ja,Jd,Jf,Jb,Jc],[0xaaaa0202aaaa0202,Ja,Jd,Jf,Jb,Jc],[Vu,Ja,Jd,Jf,Jb,Jc],[K3,Ja,Jd,Jf,Jb,Jc],[Ja,KC,Jd,Jf,Jb,Jc],[Ja,KC,Jd,Jf,Jc],[Ja,J3,Jd,KF,Je,Jc],[Ja,J3,Jd,Je,Jh,Jc],[Ja,J3,Jd,Jf,Jb,Jc],[Ja,J3,Jd,Jf,Jc],[Ja,Vz,Jd,Je,Jb,Jc],[Ja,QH,Jd,Je,Jb,Jc],[Ja,0xc8fac8fac8fac8fa,Jd,Je,Jb,Jc],[Ja,Jd,VD,Je,Jb,Jc],[Ja,Jd,QI,Je,Jb,Jc],[Ja,Jd,0xcccccfcccccccfcc,Je,Jb,Jc],[Ja,Jd,Ko,Je,Jb,Jc],[Ja,Jd,VE,Je,Jb,Jc],[Ja,Jd,0xccccffeeccccffee,Je,Jb,Jc],[Ja,Jd,0xccccfffcccccfffc,Je,Jb,Jc],[Ja,Jd,Kb,Je,Jb,Jc],[Ja,Jd,JE,Je,Jb,Jx],[Ja,Jd,JE,Je,Jb,Jm],[Ja,Jd,VF,Je,Jb,Jc],[Ja,Jd,0xcecccecccecccecc,Je,Jb,Jc],[Ja,Jd,0xceeeceeeceeeceee,Je,Jb,Jc],[Ja,Jd,JT,Jb,Jw,Jc],[Ja,Jd,VG,Je,Jb,Jc],[Ja,Jd,0xcfc0cfc0cfc0cfc0,Jb,Jp,Jc],[Ja,Jd,JV,Jb,Jp,Jc],[Ja,Jd,JV,Jb,J1,Jc],[Ja,Jd,0xcfcecfcecfcecfce,Je,Jb,Jc],[Ja,Jd,VH,Je,Jb,Jc],[Ja,Jd,0xcfcfcececfcfcece,Je,Jb,Jc],[Ja,Jd,VI,Je,Jb,Jc],[Ja,Jd,0xcfcfcfcccfcfcfcc,Je,Jb,Jc],[Ja,Jd,0xddd0ddd0ddd0ddd0,Je,Jb,Jc],[Ja,Jd,0xddddd0d0ddddd0d0,Je,Jb,Jc],[Ja,Jd,0xdddddd00dddddd00,Je,Jb,Jc],[Ja,Jd,0xdfccdfccdfccdfcc,Je,Jb,Jc],[Ja,Jd,0xee0eee0eee0eee0e,Je,Jb,Jc],[Ja,Jd,VL,Je,Jb,Jc],[Ja,Jd,KF,Je,Jb,Jc],[Ja,Jd,JN,Je,Jt,Jc],[Ja,Jd,JN,Jb,J1,Jc],[Ja,Jd,Kr,Je,Jb,Jx],[Ja,Jd,Kr,Je,Jb,Jm],[Ja,Jd,QL,Jb,J1,Jc],[Ja,Jd,0xf0f000a0f0f000a0,Je,Jb,Jm],[Ja,Jd,0xf0f05000f0f05000,Je,Jb,JG],[Ja,Jd,Je,JY,Jb,Jx],[Ja,Jd,Je,JY,Jb,Jm],[Ja,Jd,Je,VM,Jb,Jc],[Ja,Jd,Je,0xf5c4f5c4f5c4f5c4,Jb,Jc],[Ja,Jd,Je,0xf5f5f500f5f5f500,Jb,Jc],[Ja,Jd,Je,KH,Jh,Jc],[Ja,Jd,Je,VN,Jb,Jc],[Ja,Jd,Je,KI,Jb,Jc],[Ja,Jd,Je,VO,Jb,Jc],[Ja,Jd,Je,Qa,Jb,Jc],[Ja,Jd,Je,QP,Jb,Jc],[Ja,Jd,Je,Jf,Jb,Jm],[Ja,Jd,Je,Jf,Jb,JJ],[Ja,Jd,Je,Ks,Jc],[Ja,Jd,Je,QQ,Jb,Jc],[Ja,Jd,Je,VQ,Jb,Jc],[Ja,Jd,Je,KK,Jh,Jc],[Ja,Jd,Je,Kd,Jh,Jc],[Ja,Jd,Je,KL,Jh,Jc],[Ja,Jd,Je,KM,Jh,Jc],[Ja,Jd,Je,VS,Jc],[Ja,Jd,Je,Jb,J0,Jc],[Ja,Jd,Je,Jb,Ke,Jc],[Ja,Jd,Je,Jb,0xff0eff0eff0eff0e,Jc],[Ja,Jd,Je,Jb,0xff0faa0aff0faa0a,Jc],[Ja,Jd,Je,Jb,0xff0fff0aff0fff0a,Jc],[Ja,Jd,Je,Jb,VW,Jc],[Ja,Jd,Je,Jb,Kt,Jc],[Ja,Jd,Je,Jb,Kf,Jc],[Ja,Jd,Je,Jb,0xff55f050ff55f050,Jc],[Ja,Jd,Je,Jb,QS,Jc],[Ja,Jd,Je,Jb,0xffcc0f0cffcc0f0c,Jc],[Ja,Jd,Je,Jb,0xffcc5544ffcc5544,Jc],[Ja,Jd,Je,Jb,VZ,Jc],[Ja,Jd,Je,Jb,V0,Jc],[Ja,Jd,Je,Jb,V1,Jc],[Ja,Jd,Je,Jb,V2,Jc],[Ja,Jd,Je,Jb,0xffccf0c0ffccf0c0,Jc],[Ja,Jd,Je,Jb,V3,Jc],[Ja,Jd,Je,Jb,Jh,JQ],[Ja,Jd,Je,Jb,Jh,V5],[Ja,Jd,Je,Jb,Jh,Jm],[Ja,Jd,Je,Jb,Jh,JI],[Ja,Jd,Je,Jb,Jh,J5],[Ja,Jd,Je,Jb,Jh,JG],[Ja,Jd,Je,Jb,Jh,Qf],[Ja,Jd,Je,Jb,0xffccffeeffccffee,Jc],[Ja,Jd,Je,Jb,0xffccfffcffccfffc,Jc],[Ja,Jd,Je,Jb,QT,Jc],[Ja,Jd,Je,Jb,Ku,Jc],[Ja,Jd,Je,Jb,0xfff05550fff05550,Jc],[Ja,Jd,Je,Jb,Jp,Jm],[Ja,Jd,Je,Jb,QU],[Ja,Jd,Je,Jb,JQ],[Ja,Jd,Je,Jb,Jm],[Ja,Jd,Je,Jb,V6],[Ja,Jd,Je,Jb,Qc],[Ja,Jd,Je,Jb,JJ],[Ja,Jd,Je,Jb,Kv],[Ja,Jd,Je,Jb,Qd],[Ja,Jd,Je,VU,Jc],[Ja,Jd,Je,JZ,Jh,Jc],[Ja,Jd,Je,KN,Jh,Jc],[Ja,Jd,Je,J0,Jc],[Ja,Jd,Je,Jt,Jc,Jo],[Ja,Jd,Je,Jw,Jc,Jo],[Ja,Jd,Je,JW,Jh,Jc],[Ja,Jd,Je,JW,Ku,Jc],[Ja,Jd,0xf0f0faf0f0f0faf0,Jb,Jc],[Ja,Jd,KG,Jf,Jb,Jc],[Ja,Jd,KH,Jf,Jb,Jc],[Ja,Jd,JF,Jf,Jc,Jo],[Ja,Jd,JF,Jb,J1,Jc],[Ja,Jd,KI,Jf,Jb,Jc],[Ja,Jd,JA,Jb,Jp,Jc],[Ja,Jd,VO,Jf,Jb,Jc],[Ja,Jd,Qa,Jf,Jb,Jc],[Ja,Jd,QP,Jf,Jb,Jc],[Ja,Jd,Jf,Ks,Jb,Jc],[Ja,Jd,Jf,Ks,Jc],[Ja,Jd,Jf,VP,Jb,Jc],[Ja,Jd,Jf,VR,Jb,Jc],[Ja,Jd,Jf,KK,Jb,Jc],[Ja,Jd,Jf,Kd,Jb,Jc],[Ja,Jd,Jf,KL,Jb,Jc],[Ja,Jd,Jf,KM,Jb,Jc],[Ja,Jd,Jf,VT,Jb,Jc],[Ja,Jd,Jf,Jb,JZ,Jc],[Ja,Jd,Jf,Jb,KN,Jc],[Ja,Jd,Jf,Jb,VV,Jc],[Ja,Jd,Jf,Jb,J0,Jc],[Ja,Jd,Jf,Jb,Ke,Jc],[Ja,Jd,Jf,Jb,JW,Jc],[Ja,Jd,Jf,Jb,KP,Jc],[Ja,Jd,Jf,Jb,Jc,Jm],[Ja,Jd,Jf,Jb,Jc,JI],[Ja,Jd,Jf,Jb,Jc,JJ],[Ja,Jd,Jf,Jb,Jc,Kv],[Ja,Jd,Jf,Jb,Jc,Qd],[Ja,Jd,Jf,Jb,Jc,Qe],[Ja,Jd,Jf,Jb,Jc,QV],[Ja,Jd,Jf,Jb,Jc,J5],[Ja,Jd,Jf,Jb,Jc,KR],[Ja,Jd,Jf,Jb,Jc,JG],[Ja,Jd,Jf,Jb,Jc,QX],[Ja,Jd,Jf,Jb,Jc,V7],[Ja,Jd,Jf,Jb,Jc,0xfffffc00fffffc00],[Ja,Jd,Jf,Jb,Jm],[Ja,Jd,Jf,Jb,JI],[Ja,Jd,Jf,Jb,JJ],[Ja,Jd,Jf,Jb,Kv],[Ja,Jd,Jf,Jb,Qd],[Ja,Jd,Jf,Jb,J5],[Ja,Jd,Jf,Jb,KR],[Ja,Jd,Jf,Jb,JG],[Ja,Jd,Jf,J0,Jc],[Ja,Jd,Jf,JW,Jc],[Ja,Jd,Jf,KP,Jc],[Ja,QI,Je,Jb,Jc],[Ja,Ko,Je,Jb,Jc],[Ja,JU,Je,Jb,Jh,Jc],[Ja,QJ,Je,Jb,Jh,Jc],[Ja,JS,Je,Jf,Jb,Jc],[Ja,JS,Jf,Jb,Jc],[Ja,Kb,Je,Jb,Jc],[Ja,JE,Je,Jb,Jh,Jc],[Ja,KD,Je,Jb,Jh,Jc],[Ja,KE,Jf,Jb,Jc],[Ja,JV,Jf,Jb,Jc],[Ja,0xdc00dc00dc00dc00,JP,Je,Jb,Jc],[Ja,JP,Je,Jb,Jh,Jc],[Ja,JP,Je,Jb,Ku,Jc],[Ja,JP,Jf,Jb,Jc],[Ja,K5,Jf,Jb,Jc],[Ja,VJ,Je,Jb,Jh,Jc],[Ja,Kq,Je,Jf,Jb,Jc],[Ja,Kq,Jf,Jb,Jc],[Ja,Kc,Je,JA,Jb,Jc],[Ja,JN,Jf,Jb,Jh,Jc],[Ja,QL,Jf,Jb,Jh,Jc],[Ja,Je,K8,Jb,Jh,Jc],[Ja,Je,JF,Jf,Jh,Jc],[Ja,Je,JA,0xfeeefeeefeeefeee,Jb,Jc],[Ja,Je,JA,Jb,JC,Jc],[Ja,Je,JA,Jb,Jh,Jc],[Ja,Je,Jf,Jb,Jt,Jc],[Ja,J4,Jf,Jb,Jh,Jc],[Ja,JF,JA,Jf,Jb,Jc],[Ja,JF,Jf,Jb,Jh,Jc],[Ja,JF,Jf,Jh,Jc],[Ja,JA,Jf,Jb,Jh,Jc],[Ja,JA,Jf,Jb,Jc],[Ja,JA,Jb,Jp,Jc],[Ja,Jf,QR,Jb,Jh,Jc],[Ja,Jf,Jb,Jt,Jc],[Ja,Jf,Jb,Jw,Jc],[Ja,Jf,Jb,JC,Jh,Jc],[Ja,Jf,Jb,Jh,Qb,Jc],[Ja,Jf,Jb,Jh,Jp,Jc],[Ja,Jf,Jb,Jh,J1,Jc],[Ja,Jf,Jb,Jh,Jc,JB],[Ja,Jf,Jb,Jh,Jc,JO],[Ja,Jf,Jb,Jh,Jc,Qg],[Ja,Jf,Jb,Jh,Jc,Jo],[Ja,Jf,Jb,Jh,Jc,QY],[Vw,Jd,Je,Jb,Jh,Jc],[Vy,Jd,Jf,Jb,Jc]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_5 : LevelN true s7_T 5 s7_d_5 := levelStep_fast (nl := 277) (nx := s7_x_4) (decHints s7_P 1229 [0xf80f9b7b05f251df,0xf68f9bf80f1d4fa8,0x1df0d01df1b8f345,0xc0c2512921c7c170,0xf4c8bf30c1c10fb7,0xcc8f08c7c27f0b0d,0xf14c35d8cfb135f4,0x1c66f86f0c109ca5,0xf315f56faaf15f9c,0xac12f5c3af96f157,0x72f15cac26d1a3f2,0xd35c7b300fa4f38f,0xd8dbc110f55f10f7,0x9f10f00f9cf7d2cf,0xc19b2c138dac17bd,0xd0f06fe9fe4fd2f2,0xfbf0df920df111df,0x2ff0fcf0df7b211d,0x41cfec118f8adcd2,0xad7b299f3c95f17f,0x9f33fbd1a9f95fdc,0xdf6b3eca9f17fcdb,0xbd6bec383c3c1831,0x7f11f970dfcc9ddc,0xf051df74f20fe0fe,0x0f4fc12317af4bcc,0xf78f1d2f0dde0df3,0xdfcf0df40f121040,0xf1801df31206fbf0,0x84f84fa3f41210e1,0xbfc3f51f22f128f6,0xe2f125f7bbbfc4fa,0x25f0bf7c177ff4f3,0xf171ff2f040f3bbf,0xcf20bffb00cf5c77,0xff1fa7f32fe8fcc0,0x2f97f42f90f87f91,0xd3f6cf9d049f91f0,0xe3ff0f33f50f50f1,0x94a30df67f20212f,0x022fb9f920dfa3f2,0xff3f116f77f101df,0xf3f7bad1404f14a3,0x11dfe9f00c04f1cd,0x0f3c1f216f111df2,0x11df67f0afa11dfd,0xff0f50f1a31df617,0xf3f04f12afe1f850,0xc01f02fe3ff1fd3f,0x1c3f42f87f206d21,0x3a30dfac01f1201f,0x7f12109b288f161f,0x62f07f43062f120b,0x0df294f330df2120,0xf5f26f14f1b4f343,0x214f001df0db53f2,0x8f61f12121b31df3,0x24f901dffc24f129,0x92f62f394f60f08f,0xb11fe7f13f1334f1,0xf9b20f170f11f019,0x31df3101bf1e0fd7,0xcfe1f11f60f70f1c,0xfc7fd7f1bf1a70fb,0xf7b344fa01dffc60,0xf0d54f9b82f30f82,0x6f07f0df721f0d54,0x31df63fb0f421dfa,0xc1f2f9f1d12f7f1d,0x2bf1b01df01d121d,0x18afa8cf151df65f,0x1fb0f31fe20df60f,0xf0af5f26f65f71d3,0xf607f0df30b64ff5,0x0df0df0dfa4f2099,0xf5bf01ccf8f0abc3,0x18f2a9f0acf69d7c,0x30b4f001df28fb9f,0x21db11df6b5bfed0,0xe11df1d721df1f9f,0x55f139f038fbafec,0xa2f1b2fc2f41f010,0x85f7bf07d7d8c0bf,0xf85f43fa2fa0f303,0xb2f43f7b23f51fa0,0x5cf071f2101df010,0x8f6bf7b48f35af71,0xc4ff4f71f41f41f4,0xf58f27fc3f707bf7,0x80f8bf35f01c2f93,0xabfe2fd2f010b0df,0x01003f93ff11df3b,0xf21df0101055f101,0x3d8f64f066b39ffc,0x501df4d0df981f20,0xf4cf75f413cf0dbf,0xcf02201dfebfebc9,0x6f02301df148f012,0xf2db6bf012401dff,0x8d130f031df01058,0x1a2f02c10d131df0,0xcfb6f39f241f41f0,0xf2a3a183fe5fc0ff,0xecfc0fdcfe41dfc1,0xf0312ccf1f1041df,0x9af805cf09f1c01d,0xf19f202f1241df81,0xf30201039dd51f90,0xf5af085f30101029,0x1fa2a1f134c85f40,0x3fb1fe1fa1fb1f3b,0xf0030df0030df9dd,0xfacf09cf1030df8c,0xa1f650f50fbb81a0,0x6f17f90f1bbdd09f,0xdfbcfe20df511dfe,0x3f831fb5f323f511,0xc0dfb1f63c3cc5fe,0xd5ff0f69ff7f59fb,0x5fc5f1cf69fb5f9c,0x1df32f07ba4fccfd,0xf79f32f0dcfb3f61,0x3f611dffcf89f0b3,0xfe5f3b3f89f0fcfb,0x01df10180f005f43,0xf1d2f015f130b8fd,0xf101061f25f16fbb,0xf301010101065f65,0x4f6cf9f611df511d,0x47ba11dfa3f10af9,0xaf36f3b11df74f6c,0xf0c8f20711dff2f1,0xffaf13f71f449f03,0xf4af66f156f46f63,0x0df330dfd4f0d21d,0x030031df1f21df92,0x4fd1131df530dfbc,0xdf6af331df45af31,0xdf95f76f631df531,0xdfa31df33f7af831,0x41df97f9af83fb31,0xf7be4f0c0fb0f312,0xf4230df9b98f901d,0xfe6f86fa5fa8f057,0x1df0b6f93f9bafaa,0xc36f46f163fcbfd4,0x6c2aff2fd6f308f6,0x03f0c8f9b364fd8f,0x0faf0421dffaf63f,0xf073f46ffaf321df,0x6f6af3af57f6af52,0x631df066f531df15,0x6fd21df76f4afe6f,0xf96faaf86fe21df7,0x0fd6fb6fb0fb0fa6,0xf75f81fc0fe41dfc,0x71fe8f6cf28f7b75,0xdf3b4f9bdbfa31df,0xdf13f92febf9bb31,0x1df0230df0fbfc31,0xf8af057f0230dfd3,0xa7f0d20df83f3057,0x42f0d20df041df07,0x1df0e6f027f9af07,0x0d6fd41df30e6f94,0x80f0d6ff41df075d,0x29f312890dfe01df,0x72fd9f112f9cfa4f,0x1301b7fb0f01d2f0,0x310162fc0f07c0f0,0xb5f14f36c1b21368,0xb11fafc1af24f36f,0xf3b70f2bfa1f70f1,0xdb1f36cc7fa11b4b,0x59f33bf6c11f6c11,0x8f7cffc46f44f73f,0x34fe11df622facff,0x00fbafec62f021df,0x11df40f23f77fa0f,0xf669f10f93f3e7ff,0xaf1d5f01f6c3b3c5,0x21df30f331df82f4,0x6f21fe21df0d54fd,0x151df070051df0d7,405727]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
def s7_x_5 := toC16 s7_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_n_5 : 706 = s7_d_5.length := rfl
def s7_d_6_0 : List (List Nat) := [[KS,Ji,Ja,Jd,Je,Jb,Jc],[KS,Ja,Jd,Je,Jb,Jc],[QZ,Ja,Jd,Je,Jb,Jc],[Q0,Ja,Jd,Je,Jb,Jc],[Qh,Jj,Ja,Jd,Je,Jb,Jc],[Qh,Ja,Jd,Je,Jb,Jc],[0x0000330000003300,Ja,Jd,Je,Jb,Jc],[Qi,Ja,Jd,Je,Jb,Jc],[Jn,Ji,Ja,Jd,Je,Jb,Jc],[Jn,Ji,Jd,Je,Jb,Jc],[Jn,Jr,Ja,Jd,Je,Jb,Jc],[Jn,Jy,Ja,Jd,Je,Jb,Jc],[Jn,Jj,Ja,Jd,Je,Jb,Jc],[Jn,Jg,Ja,Jd,Je,Jb,Jc],[Jn,Jg,Ja,Jd,Jb,Jc],[Jn,JL,Ja,Jd,Je,Jb,Jc],[Jn,Ja,Jd,JU,Je,Jb,Jc],[Jn,Ja,Jd,0xf0f05050f0f05050,Je,Jb,Jc],[Jn,Ja,Jd,Je,K6,Jb,Jc],[Jn,Ja,Jd,Je,Jf,Jb,Jc],[Jn,Ja,Jd,Je,Jb,Jh,Jc],[Jn,Ja,Jd,Je,Jb,Jp,Jc],[Jn,Ja,Jd,Je,Jb,J6],[Jn,Ja,Jd,Je,Jb,JO],[Jn,Ja,Jd,Je,Jb,Jo],[Jn,Ja,Jd,Jf,Jb,Jc],[Jn,Jd,Je,Jb,JC,Jc],[0x0000eeee0000eeee,Ja,Jd,Je,Jb,Jc],[J7,Ji,Ja,Jd,Je,Jb,Jc],[J7,Jj,Ja,Jd,Je,Jb,Jc],[J7,Ja,Jd,Je,Jb,Jh,Jc],[J7,Ja,Jd,Jf,Jb,Jc],[Qj,Ja,Jd,Je,Jb,Jc],[J8,Ja,Jd,Je,Jf,Jb,Jc],[J8,Ja,Jd,Je,Jb,Jc],[J8,Ja,Jd,Jf,Jb,Jc],[Jl,Ji,Ja,Jd,Je,Jb,Jc],[Jl,Ji,Ja,Jd,Je,Jc],[Jl,Jr,Ja,Jd,Je,Jb,Jc],[Jl,Jy,Ja,Jd,Je,Jb,Jc],[Jl,Jj,Ja,Jd,Je,Jb,Jc],[Jl,Jg,Ja,Jd,Je,Jb,Jc],[Jl,Jg,Ja,Jd,Jb,Jc],[Jl,JL,Ja,Jd,Je,Jb,Jc],[Jl,Jk,Ja,Jd,Je,Jc],[Jl,Ja,Jd,JS,Je,Jb,Jc],[Jl,Ja,Jd,0xf0f000f0f0f000f0,Je,Jb,Jc],[Jl,Ja,Jd,Je,QN,Jb,Jc],[Jl,Ja,Jd,Je,Jf,Jb,Jc],[Jl,Ja,Jd,Je,Jb,Jh,Jc],[Jl,Ja,Jd,Je,Jb,Jp,Jc],[Jl,Ja,Jd,Je,Jb,JB],[Jl,Ja,Jd,Je,Jb,J6],[Jl,Ja,Jd,Je,Jb,JO],[Jl,Ja,Jd,Je,Jb,Jo],[Jl,Ja,Jd,Jf,Jb,Jc],[Qk,Ja,Jd,Je,Jb,Jc],[Ql,Ja,Jd,Je,Jb,Jh,Jc],[Ql,Ja,Jd,Je,Jb,Jc],[KT,Ja,Jd,Je,Jb,Jp,Jc],[KT,Ja,Jd,Je,Jb,Jc],[J9,Ji,Ja,Jd,Je,Jb,Jc],[J9,Ja,Jd,Je,Jb,Jc],[Ju,Ji,Ja,Jd,Je,Jb,Jc],[Ju,Jj,Ja,Jd,Je,Jb,Jc],[Ju,Ja,Jd,Je,Jb,Jh,Jc],[Ju,Ja,Jd,Je,Jb,Jc],[Kg,Ja,Jd,Je,Jb,Jh,Jc],[KU,Ji,Ja,Jd,Je,Jb,Jc],[Ji,Jr,Ja,Jd,Je,Jb,Jc],[Ji,Jy,Ja,Jd,Je,Jb,Jc],[Ji,Jz,Ja,Jd,Je,Jb,Jc],[Ji,Jz,Ja,Jd,Je,Jc],[Ji,Jj,Ja,Jd,Je,Jb,Jc],[Ji,Jg,Ja,Jd,Je,Jb,Jc],[Ji,Jg,Ja,Jd,Jb,Jc],[Ji,Jv,Ja,Jd,Je,Jb,Jc],[Ji,Jv,Ja,Jd,Je,Jc],[Ji,JK,Jd,Je,Jb,Jc],[Ji,JL,Ja,Jd,Je,Jb,Jc],[Ji,Jk,Ja,Jd,Je,Jb,Jc],[Ji,Jk,Jd,Je,Jb,Jc],[Ji,Ja,Jd,JE,Je,Jb,Jc],[Ji,Ja,Jd,JN,Je,Jb,Jc],[Ji,Ja,Jd,Kr,Je,Jb,Jc],[Ji,Ja,Jd,Je,JY,Jb,Jc],[Ji,Ja,Jd,Je,Jf,Jb,Jc],[Ji,Ja,Jd,Je,Jb,Jx],[Ji,Ja,Jd,Je,Jb,Jh,Jc],[Ji,Ja,Jd,Je,Jb,Jp,Jc],[Ji,Ja,Jd,Je,Jb,Jc],[Ji,Ja,Jd,Je,Jb,Jc,Jm],[Ji,Ja,Jd,Je,Jb,Jc,J6],[Ji,Ja,Jd,Je,Jb,Jc,JO],[Ji,Ja,Jd,Je,Jb,Jc,Jo],[Ji,Ja,Jd,Je,Jb,Jm],[Ji,Ja,Jd,Je,Jh,Jc],[Ji,Ja,Jd,Je,Jp,Jc],[Ji,Ja,Jd,Je,Jc,Jo],[Ji,Ja,Jd,Jf,Jb,Jc],[Ji,Jd,Je,Jb,Jc,JB],[KV,Ja,Jd,Je,Jb,Jc],[Jr,Jz,Ja,Jd,Jb,Jc],[Jr,Jj,Ja,Jd,Je,Jb,Jc],[Jr,Jv,Ja,Jd,Je,Jb,Jc],[Jr,JK,Ja,Jd,Je,Jb,Jc],[Jr,Jk,Ja,Jd,Je,Jb,Jc],[Jr,Ja,Jd,Kc,Je,Jb,Jc],[Jr,Ja,Jd,Je,Jb,JC,Jc],[Jr,Ja,Jd,Je,Jb,Jh,Jc],[Jr,Ja,Jd,Je,Jb,Jc,JB],[Jr,Ja,Jd,Je,Jb,Jc,J6],[Jr,Ja,Jd,Je,Jb,Jc,Jo],[Jr,Ja,Jd,Jf,Jb,Jc],[J2,Ja,Jd,Je,Jb,Jc],[Js,Ja,Jd,Je,Jf,Jb,Jc],[Js,Ja,Jd,Je,Jb,Jc],[Js,Ja,Jd,Jf,Jb,Jc],[Kw,Ja,Jd,Je,Jb,Jc],[Kx,Ja,Jd,Je,Jb,Jc],[Ka,Jj,Ja,Jd,Je,Jb,Jc],[Ka,Ja,Jd,Je,Jb,Jc],[Ka,Ja,Jd,Jf,Jb,Jc],[Kh,Ja,Jd,Je,Jb,Jc],[Kh,Ja,Jd,Jf,Jb,Jc],[Q9,Ja,Jd,Je,Jb,Jc],[Jy,Jj,Ja,Jd,Je,Jb,Jc],[Jy,Jg,Ja,Jd,Jb,Jc],[Jy,Jv,Ja,Jd,Je,Jb,Jc],[Jy,Jk,Ja,Jd,Je,Jb,Jc],[Jy,Ja,Jd,KE,Je,Jb,Jc],[Jy,Ja,Jd,Je,KG,Jb,Jc],[Jy,Ja,Jd,Je,Jb,Ke,Jc],[Jy,Ja,Jd,Je,Jb,Jh,Jc],[Jy,Ja,Jd,Je,Jb,Jc],[Jy,Ja,Jd,Je,Jb,Jc,Qe],[Jy,Ja,Jd,Je,Jb,Jc,J6],[Jy,Ja,Jd,Je,Jb,Jc,Jo],[Jy,Ja,Jd,Jf,Jb,Jc],[Va,Ja,Jd,Je,Jb,Jc],[Vb,Ja,Jd,Je,Jb,Jc],[Jz,Jj,Ja,Jd,Je,Jb,Jc],[Jz,Jg,Ja,Jd,Jb,Jc],[Jz,Jk,Ja,Jd,Je,Jc],[Jz,Ja,Jd,JV,Je,Jb,Jc],[Jz,Ja,Jd,Je,Jb,Jh,Jc],[Jz,Ja,Jd,Je,Jb,Jc],[Jz,Ja,Jd,Jf,Jb,Jc],[Jz,Ja,Jd,Jb,Jp,Jc],[Qs,Ja,Jd,Je,Jb,Jc],[Ki,Ja,Jd,Je,Jb,Jh,Jc],[Ki,Ja,Jd,Je,Jb,Jc],[Qt,Ja,Jd,Je,Jb,Jc],[Ky,Ja,Jd,Je,Jb,Jc],[Ky,Ja,Jd,Je,Jb,Jc,Jo],[Qv,Jj,Ja,Jd,Je,Jb,Jc],[KW,Jj,Ja,Jd,Je,Jb,Jc],[KW,Ja,Jd,Je,Jb,Jc],[Jj,JL,Ja,Jd,Je,Jb,Jc],[Jj,Jk,Ja,Jd,Je,Jb,Jc],[Jj,Ja,Jd,QK,Je,Jb,Jc],[Jj,Ja,Jd,Kp,Je,Jb,Jc],[Jj,Ja,Jd,JN,Je,Jb,Jc],[Jj,Ja,Jd,Je,K7,Jb,Jc],[Jj,Ja,Jd,Je,Jb,Jt,Jc],[Jj,Ja,Jd,Je,Jb,Jp,Jc],[Jj,Ja,Jd,Je,Jb,Jc,QW],[Jj,Ja,Jd,Je,Jb,Jc,JO],[Jj,Ja,Jd,Je,Jb,Jc,Jo],[Jj,Ja,Je,Jf,Jb,Jc],[Jj,Ja,Jf,Jb,Jc],[Jg,JK,Ja,Jd,Je,Jb,Jc],[Jg,JK,Ja,Jd,Jb,Jc],[Jg,JH,Ja,Jd,Jb,Jc],[Jg,Jk,Ja,Jd,Je,Jb,Jc],[Jg,Jk,Ja,Jd,Jb,Jc],[Jg,Ja,K4,Jd,Jb,Jc],[Jg,Ja,Jd,JT,Jb,Jc],[Jg,Ja,Jd,Je,Jb,JC,Jc],[Jg,Ja,Jd,Je,Jb,Jc,JB],[Jg,Ja,Jd,Je,Jb,Jc,Jo],[Jg,Ja,Jd,J4,Jb,Jc],[Jg,Ja,Jd,Jb,Jw,Jc],[Jg,Ja,Jd,Jb,JC,Jc],[Jg,Ja,Jd,Jb,Jp,Jc],[Jg,Ja,Jd,Jb,Jc,KQ],[Jg,Ja,Jd,Jb,Jc,JB],[Jg,Ja,Jd,Jb,Jc,JO],[Jg,Ja,Jd,Jb,Jc,Jo],[Jg,Ja,Jf,Jb,Jc],[Qx,Ja,Jd,Je,Jb,Jc],[Jv,Kk,Ja,Jd,Je,Jb,Jc],[Jv,Km,Ja,Jd,Je,Jb,Jc],[Jv,JL,Ja,Jd,Je,Jb,Jc],[Jv,Jk,Ja,Jd,Je,Jc],[Jv,Ja,VA,Jd,Je,Jb,Jc],[Jv,Ja,0xc0f0c0f0c0f0c0f0,Jd,Je,Jb,Jc],[Jv,Ja,Jd,Je,K8,Jb,Jc],[Jv,Ja,Jd,Je,J4,Jb,Jc],[Jv,Ja,Jd,Je,Jb,JC,Jc],[Jv,Ja,Jd,Je,Jb,Jp,Jc],[Jv,Ja,Je,Jb,Jh,Jc],[Qy,Ja,Jd,Je,Jb,Jc],[JR,Ja,Jd,Je,Jb,Jp,Jc],[JR,Ja,Jd,Je,Jb,Jc],[KZ,Ja,Jd,Je,Jb,Jc],[Kj,Ja,Jd,Je,Jb,Jc],[Kj,Ja,Jd,Je,Jb,Jc,JO],[JD,Ja,Jd,Je,Jb,Jc],[JD,Ja,Jd,Je,Jb,Jc,Jo],[Kk,Ja,Jd,Je,Jb,Jh,Jc],[Kk,Ja,Jd,Jf,Jb,Jc],[0x50f050f050f050f0,Jk,Ja,Jd,Je,Jb,Jc],[JX,Ja,Jd,Jf,Jb,Jc],[JK,Ja,Jd,Je,Jb,Jh,Jc],[JK,Ja,Jd,Jf,Jb,Jc],[KA,Ja,Jd,Je,Jb,Jh,Jc],[0x5f005f005f005f00,Ja,Jd,Je,Jb,Jc],[Km,Ja,Jd,Je,Jb,Jc],[JH,Ja,Jd,Je,Jb,Jc],[JL,Jk,Ja,Jd,Je,Jb,Jc],[JL,Ja,Jd,Je,Jb,Jh,Jc],[JL,Ja,Jd,Je,Jb,Jc,J6],[JL,Ja,Jd,Je,Jb,Jc,Jo],[JL,Ja,Jd,Jf,Jb,Jc],[Vr,Ja,Jd,Je,Jb,Jc],[JM,Ja,Jd,Je,Jb,Jc],[JM,Ja,Jd,Jf,Jb,Jc],[Jk,Ja,Jd,Kq,Je,Jb,Jc],[Jk,Ja,Jd,Je,QO,Jb,Jc],[Jk,Ja,Jd,Je,Jf,Jb,Jc],[Jk,Ja,Jd,Je,Jb,Jh,Jc],[Jk,Ja,Jd,Je,Jb,Jp,Jc],[Jk,Ja,Jd,Je,Jb,Jc],[Jk,Ja,Jd,Je,Jh,Jc],[Jk,Ja,Jd,Je,Jp,Jc],[Jk,Ja,Jd,Je,Jc,Jo],[Jk,Ja,Jd,Jf,Jb,Jc],[Jk,Jd,Je,Jb,JC,Jc],[K2,Ja,Jd,Je,Jb,Jc],[Jq,Ja,Jd,Je,Jb,Jh,Jc],[Jq,Ja,Jd,Je,Jb,Jc],[QF,Ja,Jd,Je,Jb,Jc],[QG,Ja,Jd,Je,Jb,Jc],[Vu,Ja,Jd,Je,Jb,Jc],[Vv,Ja,Jd,Je,Jb,Jc],[K3,Ja,Jd,Je,Jb,Jc],[Ja,J3,Jd,Je,Jb,Jc],[Ja,J3,Jd,Je,Jc],[Ja,Jd,JU,Je,Jb,Jc],[Ja,Jd,QJ,Je,Jb,Jc],[Ja,Jd,JS,Je,Jb,Jc],[Ja,Jd,JE,Je,Jb,Jc],[Ja,Jd,KD,Je,Jb,Jc],[Ja,Jd,KE,Je,Jb,Jc],[Ja,Jd,JT,Je,Jb,Jc],[Ja,Jd,JV,Je,Jb,Jc],[Ja,Jd,JP,Je,Jb,Jc],[Ja,Jd,Kp,Je,Jb,Jc],[Ja,Jd,K5,Je,Jb,Jc],[Ja,Jd,VJ,Je,Jb,Jc],[Ja,Jd,VK,Je,Jb,Jc],[Ja,Jd,Kq,Je,Jb,Jc],[Ja,Jd,Kc,JN,Je,Jb,Jc],[Ja,Jd,JN,Je,Jb,JC,Jc],[Ja,Jd,JN,Je,Jb,Jh,Jc],[Ja,Jd,JN,Jf,Jb,Jc],[Ja,Jd,JN,Jb,Jp,Jc],[Ja,Jd,QL,Je,Jb,Jh,Jc],[Ja,Jd,0xf0f0f000f0f0f000,Je,Jb,Jc,Jo],[Ja,Jd,Je,K6,Jb,Jc],[Ja,Jd,Je,QN,Jb,Jc],[Ja,Jd,Je,JY,Jb,Jc],[Ja,Jd,Je,K7,Jb,Jc],[Ja,Jd,Je,K8,Jb,Jc],[Ja,Jd,Je,KG,Jb,Jc],[Ja,Jd,Je,K9,Jb,Jc],[Ja,Jd,Je,KH,Jb,Jc],[Ja,Jd,Je,QO,Jb,Jc],[Ja,Jd,Je,J4,Jb,Jh,Jc],[Ja,Jd,Je,JF,Jf,Jb,Jc],[Ja,Jd,Je,JF,Jb,Jc],[Ja,Jd,Je,JA,Jb,Jc],[Ja,Jd,Je,Jf,Jb,Jc,Jo],[Ja,Jd,Je,KK,Jb,Jc],[Ja,Jd,Je,Kd,Jb,Jc],[Ja,Jd,Je,KL,Jb,Jc],[Ja,Jd,Je,KM,Jb,Jc],[Ja,Jd,Je,Jb,JZ,Jc],[Ja,Jd,Je,Jb,KN,Jc],[Ja,Jd,Je,Jb,Ke,Jc],[Ja,Jd,Je,Jb,Jt,Jc],[Ja,Jd,Je,Jb,Jw,Jc],[Ja,Jd,Je,Jb,JW,Jc],[Ja,Jd,Je,Jb,0xffa0ffa0ffa0ffa0,Jc],[Ja,Jd,Je,Jb,JC,Jh,Jc],[Ja,Jd,Je,Jb,Jh,Qb,Jc],[Ja,Jd,Je,Jb,Jh,Jp,Jc],[Ja,Jd,Je,Jb,Jh,J1,Jc],[Ja,Jd,Je,Jb,Jh,Jc,JB],[Ja,Jd,Je,Jb,Jh,Jc,JO],[Ja,Jd,Je,Jb,Jh,Jc,Jo],[Ja,Jd,Je,Jb,Jh,Jc,QY],[Ja,Jd,Je,Jb,Jp,Jc],[Ja,Jd,Je,Jb,Jp,Jc,J6],[Ja,Jd,Je,Jb,Jp,Jc,Jo],[Ja,Jd,Je,Jb,J1,Jc],[Ja,Jd,Je,Jb,Jc,Jm],[Ja,Jd,Je,Jb,Jc,JI]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_6_0 : LevelN true s7_T 6 s7_d_6_0 := levelStep_fast (nl := 706) (nx := s7_x_5) (decHints s7_P 3111 [0x2a0f23f4cf1ff2df,0xbdaf23021332df49,0x01ec2df432df07cf,0xdf1c0c62df492df2,0x2c61df18c0201532,0x13021412302124c1,0x021fc2df632df414,0x28b5c6d4232c92df,0x945127cf23f8b28b,0x28d927dacbc92512,0xf211df3611df2c29,0xf123024d2d01dfe9,0xf34c1df2fd12c61d,0x0f41c2a1df31cb1d,0x19c081df3d0f3c12,0x7cda1df5cdb1df9d,0x0f13c00fad7aa1df,0x20304d2cc17acdc1,0x23030320247f29d1,0xdf03c5e0f1162df0,0xf4962df592df10d2,0x0f30f7d872df682d,0x48da82df02301214,0x0f02132042012121,0xc0d42c2415212bdd,0xd4a2df05d10cd21c,0xfd1ba2dffbfa2df6,0x40f3c10bce1fecfc,0x03d21dce1f5210d0,0xf201212302103d42,0xf216cf95f80fdf0d,0x21d61dff51dfb71d,0xdf692df1d2dff1f1,0x2f772df782df3862,0xdf0b2df31822df00,0x2df4102f3f1f1aa2,0x47fd3f50f4210173,0x05d201214012f120,0x0c1b2dff0f1722df,0xf12f10e3f109a2df,0x0df42123d67f1022,0xf32f494124039f0b,0xc0f2122d949f3f04,0x4fe51dfc71df2120,0xa1df35c1df201f13,0xf324f72f12e7f8c3,0x1691df75cc3f181d,0x2fb7f970df72f60f,0x30260f14ff3f52f6,0xf421420e02df48b2,0x4f7f128b28b52fd7,0x32d2df1232122d21,0x82f172f062df0230,0xaf2412eb21d187f2,0xf214f44f132f241d,0x34212141264a7f70,0x2111f2124f82f432,0x2fc7f2160f21f414,0x2dff7f1622df06d4,0xf21f13a2df0f0f3d,0x1d72f44f04fd7f01,0x2df421f54f97f1bf,0x3d64f3bf42302183,0x14130214124bf120,0xb2d01932df401412,0x3cf3202d08f31f4e,0xf94f098cf33f6dcf,0x14d2dfa32dfa4f5b,0x84f010c82df2caf0,0xf6b2f99cfa5f29f1,0xe61df818f890df58,0xf28f38fa2f1761df,0xf92f1f72df6b5d2d,0x3036b2f892f41fb4,0xfd82df26bf16ba2f,0xfdf2df51fc2f6148,0x082df4b6d2df522d,0x9acf2cf08bf3c4f1,0x316f0598fa8f39bf,0x9bcf02cf5ebe01df,0x9f33f4d241df3030,0x2bbf02d1f2251df4,0x15f0245cfd2fabf0,0xa5f861df1e61df26,0xf88f7c1df325fa1f,0xdf84f4a1df31eb1d,0x13f45f85fb5f10a1,0x861f78f281df315f,0xdf03f17fb1df6cbf,0x45fc8f7c9b1df0b1,0x5fe2f761ff2f71f6,0xf2126bf3f35f6ac5,0x065fd8f126bebf81,0xdf5bc0df6240681f,0xe2fe8f99f0cf25f1,0x0b20df602df30203,0x91f61fdd19f258b2,0x32dfc32dfb2f690f,0x9f37f2060ecfcbfb,0x52df452df94f3068,0xdf39bfb1f056fcf3,0x303c2f10852df952,0xf1362dff52df0f4f,0x18b19f0e5f45f509,0x2df98f890dfb32df,0xa0fa3f352dfa4f85,0xdf90cfa3f19fdaf9,0xf69f65f59fc8fde0,0x1182df66b5d2dfd2,0x03081f43f529f91f,0x053cf90f2db82df3,0x202dafa0f9030362,0xb8f1421214292906,0x954cf293d4572df2,0xfa8f58fc32df7b24,0x4294452df5bf952d,0xd5fd8fc5f03fccf2,0x5f156ecf891f4abf,0x06ff8f04d0df59fc,0x0f4081ff5fe5f67d,0x8d069fd5f35b1f09,0x2c41594124dbf13f,0xf68dd4075f35f79f,0xf11a2df005f51f18,0xdffb3c2df6b2dfcc,0x0ddfbf1cf25f6de0,0xf43f45f6bc53fe8f,0x0df920104f79f0f5,0x2f2006f55f53f27f,0x82df2c9f10303653,0x1df2340601501dff,0xf32b01df303baf45,0xf1f61dfc51dfd71d,0xdfc01df111df961d,0xfdb8f1df2124ba01,0x1e42df438b20ebd9,0xdf33dcaf43c12df0,0x82df134b6d2df701,0xdf2312801df326f2,0x01df3eb2d2121072,0xa3133bb12df03eb9,0xf3b14c2df7b2df30,0xdf3b523b26f3a01d,0x2b11df102068fd32,0xf1af01a11df092df,0x62dfa3140af36ff9,0x12dff4f056f2af14,0xdf2421df1026c3b9,0xf06c3b01321df192,0x2df05f87f63ff11d,0x6f1073fa37bf3ba1,0x1df0c5c2df8b2df4,0xf2af3b0021df3b72,0xafe11df073f4af66,0xdaf203d4f21597f3,0x031dff21df131df5,0x2ebe4f2120b8f202,0x31df5af6af2eb023,0xfb61df071dfcb203,0x0b76f01a61df661d,0x62df2792dfd62df0,0x0b00b010292df205,0xbc2df2b2df07d2df,0xf9b2df7a2df6a2df,0x0b831df00b016c2d,0x92df201bc02df052,0x02dfef2df021b013,0xab2df0a08d2df1bd,0x01b8af01b017c2df,0x3f0201e32dfe11df,0x041df030071dfcb8,0xdf84fea1df83f0b3,0xe1df01c1b1df15a1,0x12df20301cc1df2b,0xdf020caf30710300,0x0bb0f9afb52df882,0xf201210304d2caf0,0x0107d2df0b03c52d,0x1bb2dfd92df3b2df,0xaff32df120bb0f30,0xb5386f2312125237,0xf00b51202f62df00,0xf3941df751dff71d,0xb1df131bc81df783,0x0515f96f393f08c2,0x2df196f0202f02df,0x201b030b6fa23034,0x3108d2df1b0201b0,0xf01bb6f301cb2df0,0x02a6f03342dff11d,0x01237fcaf01542df,0x1330df701dfd41df,0x0a01b8bf0e41df32,0x742df801df01b012,0x051df04d2172df01,0x7f01942df0a7f4d2,0xf901df151df0d1f3,0x1df00b42f2342fd1,0xdf471df6551df365,0x2302826a51df2b51,0xf2112df620300b38,0x576f3561dfab471d,0x371df38f2171df6b,0x1df152df7afa52df,0x030651df571df167,0xdf871df2a2fb51df,0x71df121a42df0d51,0x92dfb42df0061df9,0x71dfc42df161df28,0xdf03551df261df1a,0xdf0c2f9e2df35171,0xdf1f1f01a01df571,0xfcd2df271df03551,0x8f2f2df871dfa51d,0xc971df1371df51f2,0x61df361df461df04,0x1df771dffd0125f5,0x01fa71df1e3f0102,0xa1df2f1df7af1df3,0x7881df3011a1df36,0xb1df787bb70681df,0x0b373e2f71ab1df3,0x1df981df0b3402df,0x4b1df1781df78ffa,0xdf681dfa81df0b9c,0xdf52132df300fb81,0xf8a1df32212df302,0x1df96ff81dfc6f83,0x81df291df981dfb9,0xfd81dfe81df8c6fa,0xdf75c5b1df178661,0x352f091df861f391,0xbad7291dfab30737,0x30bf71a9f7a91dfa,0x1df042df042df31b,0xf2fd81df851df798,0x91dfc3f6b1df131b,0x1df73142df03b7fc,0x73642df03502dfd4,0x2df232992df051df,0xdf3381df11c1df84,0xdfab7307151df8b1,0xf4b3d3f71f9f77a1,0xf042df042df33f2d,0x78f7491df71fe81d,0xdf1970dfbb1df34b,0xdfd91df7302bf7b1,0x2064f71766bdc391,0xdf13ff81df242df3,0x8b1df134b84f7591,0x7791df10f131308f,0x7b1df9a1df62f19c,0x0b81df73e21dfc3f,0xf17155f71e91df73,0x371f21df7ba1df14,0x24f11c7891dfd0f1,0x35af8c8b1dfca1df,0xc91dfbb1df11c1df,0x091dff91df7b1df3,0xf17c7991dfcc135f,0x360f60f481df581d,0xc6f03f2df31402df,0x12af0c1df3c0145f,0xab572f1c1df112f0,0x68f272df20b631df,0xf2abac1df0ab5121,0x1dc1dfce1df09f1d,0xdf030262012bc1df,0x6281262082528102,0x32df0234e2df2062,0x124e2df3b260af22,0x512166b3035181f2,0xf2d1df6b3d1df06b,0xd51dfa6f0103c30d,0x131bd31df4bff1df,0xdf04bdbf4d1df012,0xf530df6d1df4b7d1,0x2df230301a6f5d1d,0x214e1df0151d4f37,0x1cf1df0061df70f1,0xf0bd101e4f472df2,0x61df1011f1216e1d,0x261df1303bf1df41,0xf381dfcd75f7e1df,0x81dfc7f8e1df481d,0xa92dfad2dfc7f125,0x032df982df0d22df,0xdfed0de1df1382df,0xdfcc2df4b2df0cd2,0x2dfdb2dff22dfe22,0x8b20edde1df3018c,0xf5b2df0cd2dfed02,0xdfb22dfa22dfdc2d,0x61dfed019c2dfeb2,0xedfe1df07ecfbf03,0xfbb03f1df1482df8,0xc2dffb2df080dd2d,0x0bb3f1df07e8f01a,0xdfb4f0f8f1582df8,0x36230201d42df4f1,0x1df102df61215130,0xf672df2370b362ce,0xf302df3730b12188,0xf30b20f502df2f1d,0x031ed2df3030402d,0xb03023021702df03,0x02df30301030303c,0x21052751df010cb7,0xcbc81df020030df0,0xf09f0cb121f4f020,0x5f802df03010cbe0,0x1cf0461dfcb5d010,0xdf12cbb02df0cbfc,0x031fd2df03282412,0x512dfc6f0f1df023,0x8f1df2612df91fbb,0x1f2082023028590f,0x12df801bb6f1df69,0x1df090f202712df5,0x21424d1dff81df7f,0x7e1df091df312df4,0x0e2df8412df6dd20,0xc2df11f1df0802df,0xd812df0561df86d0,0x0712df612dfc6f8d,0x45f1df52d7f312df,0x35217f391df812df,0xcaf23c51dff42df1,0xfc12df3e20df1210,0xdf4d0df08b12df2c,0x8692ff12df92f322,0xaf122df812db8303,0x0f422df29f222df9,0xdf010022dfe12df3,0x91df3cf02db32d51,0xf451303e51df4125,0x49691df622df42da,0x0f423f51df412949,0x61df0103822df238,0x12891df020b8f420,0xf4cf48b303161df4,0x052df25991df922d,0x22dfb3f3e22df231,0x23b3fc22df25232d,0x3930df2b3ff22df3,0x1dfcb1df12c61df1,0x682df23030d2dfdb,0xf4df1dfd61df1b9f,0x2df211d2df31f51d,0xdfef1df41001df78,0xd2df139fe02dfe51,0x61df6130323d2df2,0xfb1dfeb1dfb2f62e,0xf3b121513035d2df,0x3c51df0002dff61d,0x13b4b33b6d2df33b,0x073071df0bbaf312,0xfcc1df0b7d2df00b,0xdf882df20b71b30d,0x5f2951df02121101,0xdf0202df232321b8,0xdf01b5cff02df751,0x21b442df4b21b8d2,0xed5b01df342df121,0x1dfad2dfedcd2df3,0xf982df23ed07f4dc,0x2bba1f26b921201d,0xd2df0bb5c01df230,0xcb01212bb3032bbd,0x01df020cbed2df30,0x1df8202302850214,0x20e2dffd2df82647,0x2df12108303830df,0xdf6b7e2dfaaf021e,0xf1b2e2df8e2df251,0x86f03571dfa3252d,0x3a2e2df3afe2df3a,0xc252df11c2df303b,0x52df0f2df22a2df6,0x451df351df5d1df2,0x2df3e2df1b8e2df3,0x1df012a1df020355,0x7f511df02211df2c,0x323c1df013a1df04,0xf6c1df014a1df02d,0xdf020ab02d1f5216,0x1324e2df4b021711,0xdfd92df49f230202,0x302faf21662df5a1,0x28c1df016a1df020,0x7a1dfe92df502103,0x2030d52df2762df1,0xdf29c1df018a1df0,0xdf122df021032730,0xe52df36fd52dfae2,0x35e2dfa30c1df68f,0x2a32ab31df0203b0,0x671df1e2dfa2023a,0xfe2df3a7af0902df,0xdf3ac1f2a28e2dfa,0x3031c1df1210a2a2,0xf020262df2163f20,0xf13aa2df6cf2cf0d,0xdb2023862df2a72d,0xaa1dfba2dfdb7cf2,0x02db962df2b72df1,0x2025252dbd01df23,0x1c72dfba1dfca2df,0xbf0df02030a62df2,0xe72df1ca1dfda2df,0x23d23f20ebb62df2,0xf592dfda1dffa2df,0x095f230e9f21682d,0xf2692df30b2df80f,0x33f012df2321782d,0x6fea1df3b2df0303,0x03020ec1df882dfe,0xba5f112df92920df,0xdf2f2df9e2df6b06,0xa2f60303111df152,0x212df12134f892df,0xf34b88f0d12dfb5f,0x2df93f93f34b3f2d,0xf34b2df5121e7f99,0x82dfbc1dfa92dfd6,0x12eaf4eaf3fc1df9,0x2df02131d1df0130,0xf602d1df64f2df22,0x62d1df5f2df0322d,0xf34b036d1df6f2df,0xb0552df6d1df7f2d,0x18f2df0422df06f3,0x972df2031dfa62df,0xdfb62df19f2dfd4f,0xf2dfe4fd72df2331,0xdfcf2df128e1df1b,0x2122d3034b0128e1,0x252df04b02121030,0xb1df6b2df402103b,0x239298d1df219290,0x21eb29b37b2df420,37409247]) s7_cfg s7_l_5 s7_n_5 rfl (by decide +kernel)
def s7_d_6_1 : List (List Nat) := [[Ja,Jd,Je,Jb,Jc,Qe],[Ja,Jd,Je,Jb,Jc,QV],[Ja,Jd,Je,Jb,Jc,QW],[Ja,Jd,Je,Jb,Jc,KQ],[Ja,Jd,Je,Jb,Jc,0xffff3300ffff3300],[Ja,Jd,Je,Jb,Jc,J5],[Ja,Jd,Je,Jb,Jc,JG],[Ja,Jd,Je,Jb,Jc,0xffffa0a0ffffa0a0],[Ja,Jd,Je,Jb,Jc,QX],[Ja,Jd,Je,Jb,Jc,V7],[Ja,Jd,Je,Jb,Jc,Qg],[Ja,Jd,Je,Jb,Jc,QY],[Ja,Jd,Je,Jb,Jc,V8],[Ja,Jd,Je,Jb,Jm],[Ja,Jd,Je,Jb,JI],[Ja,Jd,Je,Jb,J5],[Ja,Jd,Je,Jb,JG],[Ja,Jd,Je,JW,Jc],[Ja,Jd,J4,Jf,Jb,Jc],[Ja,Jd,JF,Jf,Jb,Jc],[Ja,Jd,Jf,QR,Jb,Jc],[Ja,Jd,Jf,Jb,JC,Jc],[Ja,Jd,Jf,Jb,Jp,Jc],[Ja,Jd,Jf,Jb,J1,Jc],[Ja,Jd,Jf,Jb,Jc,JB],[Ja,Jd,Jf,Jb,Jc,JO],[Ja,Jd,Jf,Jb,Jc,Qg],[Ja,Jd,Jf,Jb,Jc,Jo],[Ja,JP,Je,Jb,Jc],[Ja,Je,JA,Jb,Jc],[Ja,Je,Jf,Jb,Jh,Jc],[Ja,Jf,Jb,Jh,Jc]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_6_1 : LevelN true s7_T 6 s7_d_6_1 := levelStep_fast (nl := 706) (nx := s7_x_5) (decHints s7_P 451 [0x1b1dfbb2df4ff2df,0x2024dcd1df2230df,0xf257f2b1dfcb2df4,0x232121202d1fdd1d,0x4120232142321420,0xf21f6f2f6f3db2df,0xdffb2df52523ed1d,0xb0e1df21db2db3b1,0x2e1df0130202302d,0xdf215b1df0c2df42,0x2131c2df420233e1,0x321420214235e1df,0x1df01018b1df0202,0x861df47b2ae1df9e,0xba0f42241df602df,0x0a1df3c2df362df7,0xdf27b2182df9b1df,0x2dfe01dfb82df9d1,0x3961df49bf41df65,0x2df9b4c2df3bcf42,0xf3523bd1df49b228,0xf2382dfd20df8c2d,0x99f523fd1df4d20d,0xdf1a1dfac2df027f,0x227f2482df27fab1,0x02752dfd9f01e1df,0xb92dfd6fcc2df352,0xaf4eaf3eaf40d1df,0xae2df3ac1df0ab0e,0x50f011afe92df0ab,0x31df0802df771dfa,0xc1dffe2dfbe2dfac,0x3b73fde2dfce2df0,0x0a2df0f0f2c2df10,0x0ab071bff92df73f,0x2df0ab1f2dfac1df,0x12df77f01d21df8a,0xdf06b4f2df07e1f8,0x6f2df33bf01063d1,0xf01301027d1df04b,0x1df04b7f2df04b31,0x174f0103b0a2df7d,0xf018f2df010153f0,0xdf0ca2df44f14e1d,0x1df019f2df301131,0xaf0da2df82f1016e,0xe1df01af2df01016,0x1df0ea2df54f1016,0xf312dfa71df10153,0x1df1fb0922df0d79,0xf3aff92dfbf2df1c,0x1f21f10c05a2df67,0x2df9d2dfcd2df352,0x407fe71df301dfbd,0x02df307f407f307f,0xee1dfa31df6e2dfa,0xc1f2c1f89f7e2df2,0xe2df20f2dffe2df3,0x702df2c1f2c1f2a8,0x2dfde1dfb0fae2df,0xdf1c2fe12dfe5f51,0xf3b6f26f6f2df2e2,0x41dfc4f7f2df3e2d,0x25e2df02f9f2df1e,0xb02df128e2df356f,0xffe1df831df1f2df,0x3f4f2df712df612d,0xdff12df3f1dff5f4,0xdf51f41f5f2df022,0xce2df40f8f2df4f1,0x4af66f7f2dfde2df,0x2dffe2dfee2df8af,0xfaf2df18af3c4f7f,0xbfcf2df1dbf2df22,4]) s7_cfg s7_l_5 s7_n_5 rfl (by decide +kernel)
def s7_d_6 : List (List Nat) := (s7_d_6_0 ++ s7_d_6_1)
theorem s7_l_6 : LevelN true s7_T 6 s7_d_6 := (LevelN_append s7_l_6_0 s7_l_6_1)
def s7_x_6 := toC16 s7_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_n_6 : 341 = s7_d_6.length := rfl
def s7_d_7 : List (List Nat) := [[Jn,Ja,Jd,Je,Jb,Jc],[J7,Ja,Jd,Je,Jb,Jc],[Jl,Ja,Jd,Je,Jb,Jc],[Ji,Ja,Jd,Je,Jb,Jc],[Jr,Ja,Jd,Je,Jb,Jc],[Jy,Ja,Jd,Je,Jb,Jc],[Jz,Ja,Jd,Je,Jb,Jc],[Jj,Ja,Jd,Je,Jb,Jc],[Jg,Ja,Jd,Je,Jb,Jc],[Jg,Ja,Jd,Jb,Jc],[Jv,Ja,Jd,Je,Jb,Jc],[Kk,Ja,Jd,Je,Jb,Jc],[JK,Ja,Jd,Je,Jb,Jc],[JL,Ja,Jd,Je,Jb,Jc],[Jk,Ja,Jd,Je,Jb,Jc],[Ja,Jd,Kc,Je,Jb,Jc],[Ja,Jd,JN,Je,Jb,Jc],[Ja,Jd,Je,J4,Jb,Jc],[Ja,Jd,Je,Jf,Jb,Jc],[Ja,Jd,Je,Jb,JC,Jc],[Ja,Jd,Je,Jb,Jh,Jc],[Ja,Jd,Je,Jb,Jp,Jc],[Ja,Jd,Je,Jb,Jc,JB],[Ja,Jd,Je,Jb,Jc,J6],[Ja,Jd,Je,Jb,Jc,JO],[Ja,Jd,Je,Jb,Jc,Jo],[Ja,Jd,Jf,Jb,Jc]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_7 : LevelN true s7_T 7 s7_d_7 := levelStep_fast (nl := 341) (nx := s7_x_6) (decHints s7_P 1045 [0xc2631df00f1291df,0x10f0c293fd0f3214,0xa51dffbd51df5d23,0xcec527d5fd18d515,0x9dbc2ccdcc1516d5,0xbddc5bac3c2ad5b2,0x1df3676f131df353,0x423fc415b951dfe5,0x45b31230f10d3e0f,0xf77f1031df45255d,0xb6f04f3219c2831d,0x0f4152f5b3f3f1c2,0xff1f422f250f67ff,0x3fb7f32f15ba7f02,0x7f242f5b287f12fe,0xf31f52f01f5bd3f9,0xf11f7af84f673f74,0x2fd41df5bf31bf34,0x2f890df95a4f70f7,0xffb7cf71df071dfa,0xf82f08ff7f565b28,0xd5c7bf594bf74f31,0xb4f2bf1d51f18f66,0x94f948f3bf64fb2f,0xf21f54f44fc2f92f,0x2ff1f41f58fe0f6b,0xdf31a31df4af3530,0xb5b081df171dfc61,0x4f98f78f368f88f3,0xb80f3ac9bfebe4f4,0xc4f3ebf4fd4fa8f3,0xdf45f0b3d3f05feb,0x5f03f050be2f0b31,0x51df55f70ff51df6,0xb4d0c0271dfdbf10,0xd82f0cbf35371f50,0xf0b13f3fbf037d04,0x0303034d75f35fd8,0x50503f050febf4d3,0x0d31df1cf1e11df0,0x1f3c61dfdd01bf2f,0xf8f01b11c371df2d,0x02d1f21f54f009f2,0x19f1bbc0df390f03,0x2c4f3dd03d1f21b2,0xe41df9cf385f5120,0xfa1f5cf6cfe2f25f,0x7cf34fc7f061dfac,0x4c8c471dfbcf183f,0x1f7f49f71f5b1f15,0x0f8cfa5f33f2b8d5,0x95ffc23f1f8f68fa,0x61df32bf9f353f0f,0xf32b9571dfc31df1,0xb5f1d79fc5f13f89,0xf32b53f32b2cdcf1,0x3fecf199fbc0df43,0x353f2b69fde0df3e,0xfd5f2b1f5fccffcf,0xbc7f0df159f2bfe5,0x1dfa1f212f06f12b,0xb711dfdf0df52500,0xf41df201df32c9f2,0x71df213101dff2f2,0x5f301dfa9f2b99c6,0xf401dfb9f2cf0df3,0xdf2c9f2b1213bf64,0xf8af512121d4f501,0x81df261df32be81d,0xdf771df531df6af3,0x9fede9f35355b181,0xf4f6f3f6f4cf0dfd,0x3151df51041df5f6,0x5b281df871df73f5,0x59fb5f26f0bb4bf5,0xe4f02db2bb216fbb,0xdf319af81f3202db,0xcb1971df611df361,0x20df08f00af3b1f5,0xfa11dfcb1af3fd0b,0x0df3b20dfb11dfa9,0x8f74f31f67f36fb2,0xc328a1f2b0f2af83,0x3111df03f2351df6,0x9f5815da71df28b5,0x74f31f66fcbf0af4,0xc5f56f321df8528b,0x9f2721df421dfd5f,0xf78f46f63f28b28b,0x2b22f3af28b28b09,0x41dfe8f5302b52b5,0x88f0c0f20f518bf2,0xf3538cfc0fa14141,0x37f237f94f86f20c,0x32b31f81df751df3,0x1f337f2a2aafa96f,0x35352a6f31b71df9,0x0df5ab89f3481df0,0xf4301df451dfabbf,0xdf5043030381f547,0xf447f40f51b8f251,0x481df1af033f2b47,0xe2f05f11dfe9ffbf,0x2bcc0118f0321df5,0x096f3091df2b53f3,0xf0190f080f3881df,0x1df551df10d3b81d,0x15f0b0dff61df065,0x0bfe1fc71df01f2f,0xbec66f532f851df1,0xf6be5f79f781df06,0xb701df5401df461d,0x2cf5398f086f3d46,0x2f53d43d38f5043d,0xd8f451dfa11df2b6,0x1df721df421dfd9f,0xd21df16fb2fb4f46,0x4fd7f5561dfe21df,0x2b9d861df1511df3,0xafc9fc9fc6f091df,0x41df19fa8f661dfa,0xfe7ff61df761df39,0x30f961df14d0df29,0x1dfb61df87fa61df,0x3fa0f04b24f14fd7,0x5f21dfc2f92f46f6,0x81df033c02d570f0,0x01df661df4b43f38,0xdf801df4bf61df05,0xd0a6f32dd61df901,0x1df2d30303dd91fd,0xdf60fe71df097fe6,0x81df01517bf51970,0x2861df17f0dfdcfa,0x305b9bf02a01df51,0xfb51df5a7f5b3cf5,0x275f4b11df155bab,0x61df24c15ad148f4,0xf42f13c71df1f4fd,0xb6bf0223f09cd71d,0xdf0150c055af0dc5,0x012961df199f3b81,0xb01dfc01df1c71df,0x1df201f5b35b0302,0xf413bbf1ce71dfc5,0x58f43af2ebf36f95,0xb45331df4bd5b41f,0xecfd81df851df15f,0xd71df212a61df06f,0x61df2d01dfe01df1,0xe71df23baf5b05fe,0xb52f52f5b4cf39f3,0x1f681df021dfa5f2,0x1f781df56f211df6,0x3f2bcda81df126f5,0x2f981df581dfc6f5,0x1dfc3fc81df1c8fd,753624]) s7_cfg s7_l_6 s7_n_6 rfl (by decide +kernel)
def s7_x_7 := toC16 s7_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_n_7 : 27 = s7_d_7.length := rfl
def s7_d_8 : List (List Nat) := [[Ja,Jd,Je,Jb,Jc]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_8 : LevelN true s7_T 8 s7_d_8 := levelStep_fast (nl := 27) (nx := s7_x_7) (decHints s7_P 32 [0x4c10f2c5dfd2b20f,0x7cad5b8d1cccbc7d,0xcac9d6d5cecd0f2b,0xfbbd9c8c3c00f5bd,3277]) s7_cfg s7_l_7 s7_n_7 rfl (by decide +kernel)
def s7_x_8 := toC16 s7_d_8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_n_8 : 1 = s7_d_8.length := rfl
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 9 := lowSearch s7_B s7_l_8 (by decide +kernel)

def stop_T : Nat := 0x0f5f2e7f00550054
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,2,10),(4,0,16),(5,0,32)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (3689348814741910323,9,[5,0,3,4,2],false) := mkSlice (w := 0) stop_B s7_B s7_L (by decide +kernel)
def stop_Z : List SliceD := [(3689348814741910323,9,[5,0,3,4,2],false)]
theorem stop_Z_ok : ∀ s ∈ stop_Z, SliceProp true stop_R stop_T s := by
  unfold stop_Z
  simp only [List.forall_mem_cons]
  exact ⟨stop_s_0,by simp⟩
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[2,4,6,16,18,20,22,32,33,34,35,36,37,38,41,42,43,45,48,49,50,51,52,54,56,57,58,59],[0,1,3,5,7,8,9,10,11,12,13,14,15,17,19,21,23,24,25,26,27,28,29,30,31,39,40,44,46,47,53,55,60,61,62,63])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [4,16,64,65536,262144,1048576,4194304,4294967296,8589934592,17179869184,34359738368,68719476736,137438953472,274877906944,2199023255552,4398046511104,8796093022208,35184372088832,281474976710656,562949953421312,1125899906842624,2251799813685248,4503599627370496,18014398509481984,72057594037927936,144115188075855872,288230376151711744,576460752303423488]
def stop_QM : List Nat := [1,2,8,32,128,256,512,1024,2048,4096,8192,16384,32768,131072,524288,2097152,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648,549755813888,1099511627776,17592186044416,70368744177664,140737488355328,9007199254740992,36028797018963968,1152921504606846976,2305843009213693952,4611686018427387904,9223372036854775808]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 1 1 68719476735 28 36 68719476736 (ofL [68719476737,281474976714752,16777216,68719476737,281474976714752,16777216,68719476737,281474976714752,16777216,68719476737,281474976714752,16777216,68719476737,281474976714752,16777216,68719476737,4096]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,281474976710655]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[0,1]]
def stop_d_9 : List (List Nat) := [[Ja,Jd,Je,Jb,Jc,0xffffffff00000000]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 2 [1]) stop_cfg (LevelN_nil true stop_T 8) rfl rfl (by decide +kernel)
def stop_x_9 := toC16 stop_d_9
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_9 : 1 = stop_d_9.length := rfl
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 10 := lowSearch stop_B stop_l_9 (by decide +kernel)

def T_raw : Nat := 1107655156357726292
def wit : Circuit := ⟨[⟨.or, [2,5]⟩,⟨.or, [1,4]⟩,⟨.or, [7,6]⟩,⟨.or, [0,7]⟩,⟨.and, [9,5]⟩,⟨.and, [2,7]⟩,⟨.not, [11]⟩,⟨.and, [12,10]⟩,⟨.or, [0,3]⟩,⟨.not, [14]⟩,⟨.or, [13,15]⟩,⟨.and, [16,8]⟩], 17⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 12 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 12 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 12) (p0 := 2) (p1 := 3) (p2 := 35) (p3 := 39) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 10; exact stop_L) h hlt
end PEqualNP.Outside.V_meta_130836__k12

theorem PEqualNP.Outside.V_meta_130836__k12 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1107655156357726292 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1107655156357726292 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_130836__k12.upper, PEqualNP.Outside.V_meta_130836__k12.lower⟩
