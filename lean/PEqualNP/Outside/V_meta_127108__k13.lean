import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127108__k13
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
def rowEq (vs : List Nat) (src dst r : Nat) : Nat :=
  if tbF (rowOf vs 0 r) src then Nat.lor (rowOf vs 0 r) (Nat.pow 2 dst) else rowOf vs 0 r
theorem rowEq_lt (vs : List Nat) (src dst r : Nat) (hv : ∀ v ∈ vs, v < 6) (hd : dst < 6) :
    rowEq vs src dst r < 64 := by
  have hq : rowOf vs 0 r < 2 ^ 6 := rowOf_lt vs 0 r (by decide) hv
  unfold rowEq
  split_ifs
  · exact Nat.or_lt_two_pow hq (Nat.pow_lt_pow_right (by omega) hd)
  · exact hq
theorem rowEq_tb_mem (vs : List Nat) (src dst r i : Nat) (hi : i ≠ dst) :
    (rowEq vs src dst r).testBit i = (rowOf vs 0 r).testBit i := by
  unfold rowEq
  split_ifs
  · rw [tb_lor]
    have hp : (Nat.pow 2 dst).testBit i = false := by
      have htb := tb_bit_add dst i true
      simp only [↓reduceIte, Bool.true_and, decide_eq_false hi] at htb
      exact htb
    rw [hp, Bool.or_false]
  · rfl
theorem rowEq_tb_dst (vs : List Nat) (src dst r : Nat) (hd : dst ∉ vs) :
    (rowEq vs src dst r).testBit dst = (rowOf vs 0 r).testBit src := by
  have h0 : (rowOf vs 0 r).testBit dst = false := by
    rw [rowOf_tb_not_mem vs 0 r dst hd]; exact Nat.zero_testBit dst
  unfold rowEq
  rw [tbF_eq]
  cases hb : (rowOf vs 0 r).testBit src
  · simp only [Bool.false_eq_true, ↓reduceIte, h0]
  · simp only [↓reduceIte, tb_lor]
    change ((rowOf vs 0 r).testBit dst || (2 ^ dst).testBit dst) = true
    rw [h0, Bool.false_or, Nat.testBit_two_pow_self]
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
theorem mkEqSlice {u R T E R' E' G d L vs src dst flip} (_hB : baseOK T R E = true) (hB' : baseOK G R' E' = true)
    (hL : LowN u R' G L) (h : eqSliceChk u R T R' G d vs src dst flip = true) : SliceProp u R T (d, L, vs, flip) := by
  have b' := baseOK_ok hB'
  simp only [eqSliceChk, tbF_eq, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq,
    Bool.not_eq_true', Nat.blt_eq, List.contains_eq_mem, decide_eq_true_eq, decide_eq_false_iff_not] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hfu, hdst⟩, hsrc⟩, hndst⟩, hR⟩, hvs⟩, hnd⟩, hR'⟩, hr⟩ := h
  have hv6 : ∀ v ∈ vs, v < 6 := fun v hv' => (hR v (hvs v hv')).1
  have nd_vs : vs.Nodup := nodupB_ok hnd
  let f : Row → Row := fun r => ⟨rowEq vs src dst r.val, rowEq_lt vs src dst r.val hv6 hdst⟩
  have fe (r : Row) (a : Nat) : bit (f r) (W a) = a.testBit (f r).val := bit_W _ _
  have hdom : ∀ r, bit (f r) (W d) = true := fun r => (fe r d).trans (hr r.val r.isLt).1
  have hav : ∀ a ∈ rootsW R, Available u ((rootsW R').map observe) (restrictRows f (observe a)) := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    obtain ⟨hi6, hid⟩ := hR i hi
    by_cases hiv : i ∈ vs
    · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hiv
      obtain ⟨hj6, hjR'⟩ := hR' j hj
      have hneq : vs[j] ≠ dst := fun e => hndst (e ▸ List.getElem_mem hj)
      have e : restrictRows f (observe (W (xN vs[j]))) = observe (W (xN j)) := by
        funext r
        change bit (f r) (W (xN vs[j])) = bit r (W (xN j))
        rw [fe, bit_W, xN_tb ⟨vs[j], hi6⟩ (f r), xN_tb ⟨j, hj6⟩ r]
        change (rowEq vs src dst r.val).testBit vs[j] = r.val.testBit j
        rw [rowEq_tb_mem vs src dst r.val vs[j] hneq]
        exact rowOf_tb_get vs 0 r.val j hj nd_vs (fun _ _ => Nat.zero_testBit _)
      rw [e]; exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hjR'))
    · have hidst : i = dst := by
        rcases hid with hm | he
        · exact absurd hm hiv
        · exact he
      obtain ⟨js, hjs, hs_eq⟩ := List.mem_iff_getElem.mp hsrc
      obtain ⟨hjs6, hjsR'⟩ := hR' js hjs
      have e : restrictRows f (observe (W (xN i))) = observe (W (xN js)) := by
        funext r
        change bit (f r) (W (xN i)) = bit r (W (xN js))
        rw [fe, bit_W, xN_tb ⟨i, hi6⟩ (f r), xN_tb ⟨js, hjs6⟩ r]
        change (rowEq vs src dst r.val).testBit i = r.val.testBit js
        rw [hidst, rowEq_tb_dst vs src dst r.val hndst, ← hs_eq]
        exact rowOf_tb_get vs 0 r.val js hjs nd_vs (fun _ _ => Nat.zero_testBit _)
      rw [e]; exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hjsR'))
  refine ⟨⟨f, rootsW R', hdom, hav, ?_, ?_⟩, fun v hv' => hvs v hv'⟩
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
def w0 : Nat := 12297829382473034410
def w1 : Nat := 18229723555195321596
def w2 : Nat := 14757395258967641292
def w3 : Nat := 868082074056920076
def w4 : Nat := 17361641481138401520
def w5 : Nat := 18374966859414961920
def w6 : Nat := 17216961135462248174
def w7 : Nat := 18085043209519168250
def w8 : Nat := 4919131752989213764
def w9 : Nat := 5787213827046133840
def w10 : Nat := 17940362863843014904
def w11 : Nat := 14178673876263027908
def w12 : Nat := 9838263505978427528
def w13 : Nat := 723401728380766730
def w14 : Nat := 18432388630850633676
def w15 : Nat := 18378344610675883788
def w16 : Nat := 18420003542893920160
def w17 : Nat := 6845575888801652480
def w18 : Nat := 17364456273855836410
def w19 : Nat := 17316604797659443280
def w20 : Nat := 18062524867779689130
def w21 : Nat := 768438411859724970
def w22 : Nat := 12295014589755599520
def w23 : Nat := 6147507294877799760
def w24 : Nat := 67555025218437360
def w25 : Nat := 1080880403494997760
def w26 : Nat := 11574427654092267680
def w27 : Nat := 12249977906276641280
def w28 : Nat := 18422818335611355050
def w29 : Nat := 47851476196393130
def w30 : Nat := 6124988953138320640
def w31 : Nat := 17294086455919964160
def w32 : Nat := 18442521884633399280
def w33 : Nat := 2459565876494606882
def w34 : Nat := 15914838024376868060
def w35 : Nat := 3472328296227680304
def w36 : Nat := 18413248040372076424
def w37 : Nat := 12153149036796881064
def w38 : Nat := 11577242446809702570
def w39 : Nat := 8102099357864587376
def w40 : Nat := 8574984534393648896
def w41 : Nat := 18377781652132396810
def w42 : Nat := 2814792717434890
def w43 : Nat := 18082228416801733360
def w44 : Nat := 11719107999768421026
def w45 : Nat := 2497847057451721386
def w46 : Nat := 18226345803934399728
def w47 : Nat := 14699973487531969536
def w48 : Nat := 12259548201515919906
def w49 : Nat := 17365019232399323388
def w50 : Nat := 57421771435671756
def w51 : Nat := 18446462603027742720
def w52 : Nat := 6076574518398440532
def w53 : Nat := 12297818344407081120
def w54 : Nat := 144680345676153346
def w55 : Nat := 18446727516610621680
def w56 : Nat := 18446473641093696010
def w57 : Nat := 3689330050029789730
def w58 : Nat := 18446650250148948650
def w59 : Nat := 37529424241186
def w60 : Nat := 187647121205930
def w61 : Nat := 3617008641903833650
def w62 : Nat := 275951648832250
def w63 : Nat := 17361377598347673840
def w64 : Nat := 18216212550151634124
def w65 : Nat := 18446687779573189836
def w66 : Nat := 13902824189954408688
def w67 : Nat := 280375465148160
def w68 : Nat := 3674993371882992384
def w69 : Nat := 3689292520605548544
def w70 : Nat := 17361588498421825728
def w71 : Nat := 13889366167627297008
def w72 : Nat := 3689345297163694080
def w73 : Nat := 67818908009165040
def w74 : Nat := 8377949044173206596
def w75 : Nat := 17601268306617320516
def w76 : Nat := 18216159773593488588
def w77 : Nat := 263882790727680
def w78 : Nat := 1152640029898506240
def w79 : Nat := 17650808658444174580
def w80 : Nat := 4326899365240912908
def w81 : Nat := 6148895926524396612
def w82 : Nat := 1152654100211371212
def w83 : Nat := 12297791853048793224
def w84 : Nat := 18446726485818470400
def w85 : Nat := 17348130476094714048
def w86 : Nat := 17361377392189243584
def w87 : Nat := 18446476673340607692
def w88 : Nat := 6072053257864496196
def w89 : Nat := 14987923264947342540
def w90 : Nat := 3458817291183992832
def w91 : Nat := 14916149568230969088
def w92 : Nat := 18446515585744318512
def w93 : Nat := 52982716575792
def w94 : Nat := 18446518678120772352
def w95 : Nat := 56075093029632
def w96 : Nat := 13527556026583976072
def w97 : Nat := 17361376567555522560
def w98 : Nat := 264913582878960
def w99 : Nat := 18374686483949813760
def w100 : Nat := 18374910784321932288
def w101 : Nat := 14700029562624999168
def w102 : Nat := 17293822573129236480
def w103 : Nat := 17650807902529930308
def w104 : Nat := 18229670572478745804
def w105 : Nat := 1081144286285725440
def w106 : Nat := 14757448241684217084
def w107 : Nat := 18374702976624234240
def w108 : Nat := 18432332555757604044
def w109 : Nat := 14757451334060670924
def w110 : Nat := 13889313184910721216
def w111 : Nat := 13455272147882261178
def w112 : Nat := 14974187289516638208
def w113 : Nat := 3526372316402430192
def w114 : Nat := 18446686903399861248
def w115 : Nat := 13522827173100698538
def w116 : Nat := 14771525306237779968
def w117 : Nat := 3459028397416574976
def w118 : Nat := 13902613083721826544
def w119 : Nat := 18216198479838769152
def w120 : Nat := 14770681912099602672
def w121 : Nat := 922126094231669964
def w122 : Nat := 18446740556131335372
def w123 : Nat := 1085311212017667276
def w124 : Nat := 72001295623376076
def w125 : Nat := 17361429550272098352
def w126 : Nat := 17294100526232829132
def w127 : Nat := 225176545447116
def w128 : Nat := 17524614461899665408
def w129 : Nat := 6072070850050544708
def w130 : Nat := 17524350579108937728
def w131 : Nat := 14757448035525786828
def w132 : Nat := 18446673709260324864
def w133 : Nat := 277953103592652
def w134 : Nat := 18446515379585888256
def w135 : Nat := 922337200464252108
def w136 : Nat := 6076556857492915268
def w137 : Nat := 4919149413894739028
def w138 : Nat := 14757183328101338124
def w139 : Nat := 6144110851919201348
def w140 : Nat := 14770959040569474300
def w141 : Nat := 18229670778637176060
def w142 : Nat := 18446537661876225092
def w143 : Nat := 13527405908887011328
def w144 : Nat := 4539697694678990592
def w145 : Nat := 18446674533894045888
def w146 : Nat := 3472540227093983472
def w147 : Nat := 3675217672255110912
def w148 : Nat := 14757170082422194176
def w149 : Nat := 18374742559042843392
def w150 : Nat := 13527593556008217258
def w151 : Nat := 13835269164735971328
def w152 : Nat := 18084954904991541930
def w153 : Nat := 18158790778715962368
def w154 : Nat := 17577817561837401072
def w155 : Nat := 17072280789786094828
def w156 : Nat := 17197820544983690922
def w157 : Nat := 18446722087771958272
def w158 : Nat := 18446722774966725792
def w159 : Nat := 17050888365133589664
def w160 : Nat := 18446463479201071308
def w161 : Nat := 18446474482907286222
def w162 : Nat := 3689294728218739202
def w163 : Nat := 11879879543502
def w164 : Nat := 17005851681654631424
def w165 : Nat := 14902075604643794638
def w166 : Nat := 18446650542206724846
def w167 : Nat := 187939178982126
def w168 : Nat := 18446727568150229244
def w169 : Nat := 778571665642490574
def w170 : Nat := 18446725308997431022
def w171 : Nat := 262705969688302
def w172 : Nat := 12316969972951591662
def w173 : Nat := 278159262022908
def w174 : Nat := 18446743708637331370
def w175 : Nat := 12297922840961417130
def w176 : Nat := 18446742978492890880
def w177 : Nat := 71776849222369450
def w178 : Nat := 18398892232440938240
def w179 : Nat := 6148820867675914240
def w180 : Nat := 6148914326164296960
def w181 : Nat := 18446743803126611904
def w182 : Nat := 18398798773952555520
def w183 : Nat := 15982393049595305420
def w184 : Nat := 23925373025976320
def w185 : Nat := 71776119077928960
def w186 : Nat := 18429010879589711808
def w187 : Nat := 18432107379212156928
def w188 : Nat := 281251638476748
def w189 : Nat := 1012762419733073422
def w190 : Nat := 15986934255957377024
def w191 : Nat := 18446649520004508160
def w192 : Nat := 6196671613727866880
def w193 : Nat := 18446463333172183210
def w194 : Nat := 18398611856975790080
def w195 : Nat := 17721934948970067440
def w196 : Nat := 18446556061516125440
def w197 : Nat := 18442240478376099840
def w198 : Nat := 18446479095702163200
def w199 : Nat := 18422724877122972330
def w200 : Nat := 48038393173158570
def w201 : Nat := 18442505391958978800
def w202 : Nat := 17361657973812822000
def w203 : Nat := 12321754755499010730
def w204 : Nat := 12297641735351828480
def w205 : Nat := 1085086035472220160
def w206 : Nat := 18444773718807347192
def w207 : Nat := 18446593444911478528
def w208 : Nat := 18446744069414584320
def w209 : Nat := 71777184229818616
def w210 : Nat := 69806859392385272
def w211 : Nat := 18084892602195931648
def w212 : Nat := 18302063706558561784
def w213 : Nat := 150598733302008
def w214 : Nat := 506381179801765632
def w215 : Nat := 15987089871212481928
def w216 : Nat := 18446470299609138944
def w217 : Nat := 8606510212828919664
def w218 : Nat := 18014673391583296000
def w219 : Nat := 574217714356717560
def w220 : Nat := 4278255360
def w221 : Nat := 273744035641592
def w222 : Nat := 9869789184413698296
def w223 : Nat := 9871608910517829632
def w224 : Nat := 18446736347063384312
def w225 : Nat := 17940212265109712896
def w226 : Nat := 18446744043644780536
def w227 : Nat := 130841883735808
def w228 : Nat := 18446735281911494656
def w229 : Nat := 18446463668179632376
def w230 : Nat := 9871759509251131640
def w231 : Nat := 4294967040
def w232 : Nat := 18446612720724707464
def w233 : Nat := 18300656331674680824
def w234 : Nat := 281440617037816
def w235 : Nat := 131322920073072
def w236 : Nat := 18446620417306103688
def w237 : Nat := 4260953592
def w238 : Nat := 6125174736243719672
def w239 : Nat := 8608480056630015744
def w240 : Nat := 4294508536
def w241 : Nat := 18446593925947815792
def w242 : Nat := 8608480537666353008
def w243 : Nat := 10342674360942759816
def w244 : Nat := 17942059444644806656
def w245 : Nat := 157814278360968
def w246 : Nat := 2408091528
def w247 : Nat := 6148826365234054400
def w248 : Nat := 9838271202559823752
def w249 : Nat := 8608472841084956784
def w250 : Nat := 10344644685780193160
def w251 : Nat := 8102107054445983600
def w252 : Nat := 17940370560424411128
def w253 : Nat := 1083132237668945672
def w254 : Nat := 18052954572540410504
def w255 : Nat := 4287168392
def w256 : Nat := 17361658008172560376
def w257 : Nat := 17866052336102733808
def w258 : Nat := 18446735213192017904
def w259 : Nat := 1085093732053616384
def w260 : Nat := 17361649177719797744
def w261 : Nat := 18446744009285042160
def w262 : Nat := 71777149870080240
def w263 : Nat := 275908699159280
def w264 : Nat := 364515592483308800
def w265 : Nat := 18374966855136706560
def w266 : Nat := 1085102528146640640
def w267 : Nat := 18085043166569495280
def w268 : Nat := 18085042135777344000
def w269 : Nat := 18374966857988876800
def w270 : Nat := 18446462603027808000
def w271 : Nat := 71776123356184320
def w272 : Nat := 17870556004450629632
def w273 : Nat := 504410854964332288
def w274 : Nat := 18446744069430837496
def w275 : Nat := 7696581396224
def w276 : Nat := 18374959162833565696
def w277 : Nat := 18374967924566851576
def w278 : Nat := 18374694180531209984
def w279 : Nat := 17940362863960457208
def w280 : Nat := 17940362859682201848
def w281 : Nat := 17868022660940167152
def w282 : Nat := 578729079286009608
def w283 : Nat := 578721382822055688
def w284 : Nat := 150117696995208
def w285 : Nat := 8608349214746310400
def w286 : Nat := 280959580700552
def w287 : Nat := 18446743562608443272
def w288 : Nat := 18446479130061901576
def w289 : Nat := 16527034158856
def w290 : Nat := 1085102562506379016
def w291 : Nat := 4294967176
def w292 : Nat := 272610164275184
def w293 : Nat := 18446738511726902000
def w294 : Nat := 243576185347464
def w295 : Nat := 15963252459116748168
def w296 : Nat := 3716734344
def w297 : Nat := 8608349214746279936
def w298 : Nat := 12297828652328593920
def w299 : Nat := 18446742974197923840
def w300 : Nat := 9838394347862163336
def w301 : Nat := 17361641481306176240
def w302 : Nat := 1426085120
def w303 : Nat := 17361641481390063600
def w304 : Nat := 18446727516610625520
def w305 : Nat := 1085086035472224000
def w306 : Nat := 18446744069425725610
def w307 : Nat := 1080880446444670730
def w308 : Nat := 4278255530
def w309 : Nat := 11038317612810
def w310 : Nat := 187651399417770
def w311 : Nat := 12297641735351872000
def w312 : Nat := 12297829383899119530
def w313 : Nat := 4294967280
def w314 : Nat := 9838263798036203724
def w315 : Nat := 18446462601601722880
def w316 : Nat := 9838263507974946696
def w317 : Nat := 2852170240
def w318 : Nat := 14738254668489084040
def w319 : Nat := 281105609588650
def w320 : Nat := 4289396650
def w321 : Nat := 281470681743530
def w322 : Nat := 9857404096456984780
def w323 : Nat := 14757320200119158920
def w324 : Nat := 18446744069431296170
def w325 : Nat := 18374967589559402410
def w326 : Nat := 18446744073709486080
def w327 : Nat := 14757394966909865096
def w328 : Nat := 4294967210
def w329 : Nat := 18446744069414584490
def w330 : Nat := 730144440490
def w331 : Nat := 14757394382794312704
def w332 : Nat := 876173328588
def w333 : Nat := 9838338272769133704
def w334 : Nat := 18085032214402887930
def w335 : Nat := 18229710361055785212
def w336 : Nat := 18446462603027786240
def w337 : Nat := 9838263507119295624
def w338 : Nat := 187647121227690
def w339 : Nat := 18446462603027764480
def w340 : Nat := 12297829379620864170
def w341 : Nat := 14757395255545037004
def w342 : Nat := 251662080
def w343 : Nat := 14757170082422246400
def w344 : Nat := 18374873400926579200
def w345 : Nat := 18374779942438196480
def w346 : Nat := 12297642465496268970
def w347 : Nat := 14757170958595522764
def w348 : Nat := 65280

def s0_T : Nat := 6221254864074593878
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[],[1]],[1,2,4],[0,3,5])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide)) (by decide +kernel)
def s0_PM : List Nat := [2,4,16]
def s0_QM : List Nat := [1,8,32]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 7 3 3 8 73 511 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := [[0,3,1,2,5]]
def s0_d_1 : List (List Nat) := [[w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_1 : LevelN true s0_T 1 s0_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 0) rfl rfl (by decide +kernel)
def s0_x_1 := toC16 s0_d_1
theorem s0_n_1 : 1 = s0_d_1.length := rfl
def s0_d_2 : List (List Nat) := [[w0,w2,w1],[w0,w1],[w3,w0,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 1) (nx := s0_x_1) (decHints s0_P 1 [0]) s0_cfg s0_l_1 s0_n_1 rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
theorem s0_n_2 : 3 = s0_d_2.length := rfl
def s0_d_3 : List (List Nat) := [[w0,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelN true s0_T 3 s0_d_3 := levelStep_fast (nl := 3) (nx := s0_x_2) (decHints s0_P 5 [274960]) s0_cfg s0_l_2 s0_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 4 := lowSearch s0_B s0_l_3 (by decide +kernel)

def s1_T : Nat := 6154825755943130474
def s1_R : List Nat := [0,1,2,3]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s1_s_0 : SliceProp true s1_R s1_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s1_B s0_B s0_L (by decide +kernel)
def s1_Z : List SliceD := [(14757395258967641292,4,[0,2,3],false)]
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := by
  intro s hs
  unfold s1_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s1_s_0
  exact absurd hs (by simp)
def s1_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[],[1,3,5,6,8,10,12],[0,2,4,7,9])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := [2,8,32,64,256,1024,4096]
def s1_QM : List Nat := [1,4,16,128,512]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 1 1 31 7 5 32 1108378657 34359738367 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := [[0]]
def s1_d_4 : List (List Nat) := [[w0,w2,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_4 : LevelN true s1_T 4 s1_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 2 [1760]) s1_cfg (LevelN_nil true s1_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 5 := lowSearch s1_B s1_l_4 (by decide +kernel)

def s2_T : Nat := 1446803456761533460
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceD := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[],[1]],[2,4],[0,3,5,6])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide)) (by decide +kernel)
def s2_PM : List Nat := [4,16]
def s2_QM : List Nat := [1,8,32,64]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 15 2 4 16 17 255 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[0,1,2,3]]
def s2_d_1 : List (List Nat) := [[w6,w7],[w8,w9]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_1 : LevelN true s2_T 1 s2_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 0) rfl rfl (by decide +kernel)
def s2_x_1 := toC16 s2_d_1
theorem s2_n_1 : 2 = s2_d_1.length := rfl
def s2_d_2 : List (List Nat) := [[w0,w2,w7],[w8,w0,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 2) (nx := s2_x_1) (decHints s2_P 2 [16]) s2_cfg s2_l_1 s2_n_1 rfl (by decide +kernel)
def s2_x_2 := toC16 s2_d_2
theorem s2_n_2 : 2 = s2_d_2.length := rfl
def s2_d_3 : List (List Nat) := [[w0,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 2) (nx := s2_x_2) (decHints s2_P 4 [12306]) s2_cfg s2_l_2 s2_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 4 := lowSearch s2_B s2_l_3 (by decide +kernel)

def s3_T : Nat := 3761688987579986996
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
def s3_Z : List SliceD := []
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := fun _ h => by cases h
def s3_C : List (Nat × List (Nat × Nat × Nat)) := []
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[2,4,5],[0,1,3,6,7])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide)) (by decide +kernel)
def s3_PM : List Nat := [4,16,32]
def s3_QM : List Nat := [1,2,8,64,128]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 0 0 31 3 5 32 1057 32767 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := [[0,1,2,3]]
def s3_d_1 : List (List Nat) := [[w2,w10],[w11,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_1 : LevelN true s3_T 1 s3_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 0) rfl rfl (by decide +kernel)
def s3_x_1 := toC16 s3_d_1
theorem s3_n_1 : 2 = s3_d_1.length := rfl
def s3_d_2 : List (List Nat) := [[w12,w2,w4],[w8,w2,w4],[w2,w4,w7],[w13,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_2 : LevelN true s3_T 2 s3_d_2 := levelStep_fast (nl := 2) (nx := s3_x_1) (decHints s3_P 2 [16]) s3_cfg s3_l_1 s3_n_1 rfl (by decide +kernel)
def s3_x_2 := toC16 s3_d_2
theorem s3_n_2 : 4 = s3_d_2.length := rfl
def s3_d_3 : List (List Nat) := [[w0,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := levelStep_fast (nl := 4) (nx := s3_x_2) (decHints s3_P 4 [12816]) s3_cfg s3_l_2 s3_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 4 := lowSearch s3_B s3_l_3 (by decide +kernel)

def s4_T : Nat := 8391460049216894068
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
def s4_Z : List SliceD := []
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := fun _ h => by cases h
def s4_C : List (Nat × List (Nat × Nat × Nat)) := []
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[],[2,4,5,6],[0,7])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide)) (by decide +kernel)
def s4_PM : List Nat := [4,16,32,64]
def s4_QM : List Nat := [1,128]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 0 0 3 4 2 4 85 255 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := []
def s4_d_2 : List (List Nat) := [[w0,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_2 : LevelN true s4_T 2 s4_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 3 := lowSearch s4_B s4_l_2 (by decide +kernel)

def s5_T : Nat := 519047777094993716
def s5_R : List Nat := [0,1,2,3]
def s5_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s5_s_0 : SliceProp true s5_R s5_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s5_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_s_1 : SliceProp true s5_R s5_T (6148914691236517205,4,[2,1,3],false) := mkSlice (w := 0) s5_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_s_2 : SliceProp true s5_R s5_T (71777214294589695,4,[0,1,2],false) := mkSlice (w := 0) s5_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_s_3 : SliceProp true s5_R s5_T (1085102592571150095,3,[0,1,3],false) := mkSlice (w := 0) s5_B s4_B s4_L (by decide +kernel)
def s5_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false),(6148914691236517205,4,[2,1,3],false),(71777214294589695,4,[0,1,2],false),(1085102592571150095,3,[0,1,3],false)]
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := by
  intro s hs
  unfold s5_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_3
  exact absurd hs (by simp)
def s5_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,0,1),(1,0,2)]),(1,[(1,1,2)]),(0,[(1,0,1)]),(1,[]),(0,[]),(2,[]),(0,[(1,0,2)]),(3,[])]
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[2,4,8,9,10],[0,1,3,6,7,11,12,13,14])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [4,16,256,512,1024]
def s5_QM : List Nat := [1,2,8,64,128,2048,4096,8192,16384]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 8 8 511 5 9 512 68853957121 35184372088831 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[3,5,1,4,7,8,10,6,9,0,2]]
def s5_d_3 : List (List Nat) := [[w0,w4,w1,w14],[w0,w2,w4,w15],[w3,w0,w4,w14]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 3 [553]) s5_cfg (LevelN_nil true s5_T 2) rfl rfl (by decide +kernel)
def s5_x_3 := toC16 s5_d_3
theorem s5_n_3 : 3 = s5_d_3.length := rfl
def s5_d_4 : List (List Nat) := [[w0,w2,w4,w1,w5],[w3,w0,w2,w4,w5],[w0,w2,w4,w14]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_4 : LevelN true s5_T 4 s5_d_4 := levelStep_fast (nl := 3) (nx := s5_x_3) (decHints s5_P 20 [2483486868481528586,71255]) s5_cfg s5_l_3 s5_n_3 rfl (by decide +kernel)
def s5_x_4 := toC16 s5_d_4
theorem s5_n_4 : 3 = s5_d_4.length := rfl
def s5_d_5 : List (List Nat) := [[w0,w2,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_5 : LevelN true s5_T 5 s5_d_5 := levelStep_fast (nl := 3) (nx := s5_x_4) (decHints s5_P 22 [1245337991002469088,336859414]) s5_cfg s5_l_4 s5_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 6 := lowSearch s5_B s5_l_5 (by decide +kernel)

def s6_T : Nat := 526929196703811408
def s6_R : List Nat := [0,1,2,3]
def s6_E : List (Nat × Nat × Nat) := [(0,4,5),(1,9,11),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s6_s_0 : SliceProp true s6_R s6_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s6_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_1 : SliceProp true s6_R s6_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s6_B s2_B s2_L (by decide +kernel)
def s6_Z : List SliceD := [(3689348814741910323,4,[0,2,3],false),(14757395258967641292,4,[0,2,3],false)]
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := by
  intro s hs
  unfold s6_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_1
  exact absurd hs (by simp)
def s6_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,0,1),(1,3,2)]),(0,[(2,0,2),(3,3,1)]),(1,[]),(0,[]),(0,[(0,0,1)]),(1,[(1,0,1)]),(0,[(3,0,1)]),(1,[(3,0,1)]),(0,[(1,0,2)]),(1,[(1,0,2)]),(0,[(2,0,2)]),(1,[(3,0,2)])]
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[4,6,9,10],[0,1,2,3,5,7,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [16,64,512,1024]
def s6_QM : List Nat := [1,2,4,8,32,128,2048,4096,8192,16384,32768]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 12 12 2047 4 11 2048 8594130945 17592186044415 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[2,3,20,12,13,14,15,16,17,18,19,0,1,4,5,6],[7,8,9,10,11,21,22,23]]
def s6_d_3 : List (List Nat) := [[w0,w2,w4,w16],[w17,w0,w2,w4],[w0,w2,w18,w5],[w0,w2,w19,w5],[w2,w4,w20,w5],[w21,w2,w4,w5],[w22,w2,w4,w5],[w23,w2,w4,w5],[w24,w25,w0,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 2 [6923]) s6_cfg (LevelN_nil true s6_T 2) rfl rfl (by decide +kernel)
def s6_x_3 := toC16 s6_d_3
theorem s6_n_3 : 9 = s6_d_3.length := rfl
def s6_d_4 : List (List Nat) := [[w26,w0,w2,w4,w5],[w0,w2,w4,w7,w5],[w13,w0,w2,w4,w5],[w9,w0,w2,w4,w5],[w27,w0,w2,w4,w5],[w0,w2,w4,w5,w28],[w29,w0,w2,w4,w5],[w30,w0,w2,w4,w5],[w0,w2,w31,w4,w5],[w0,w2,w4,w5,w32],[w24,w0,w2,w4,w5],[w25,w0,w2,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_4 : LevelN true s6_T 4 s6_d_4 := levelStep_fast (nl := 9) (nx := s6_x_3) (decHints s6_P 42 [5408824257271251728,10044452142471381339,1301542117948496656,32]) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
def s6_x_4 := toC16 s6_d_4
theorem s6_n_4 : 12 = s6_d_4.length := rfl
def s6_d_5 : List (List Nat) := [[w0,w2,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_5 : LevelN true s6_T 5 s6_d_5 := levelStep_fast (nl := 12) (nx := s6_x_4) (decHints s6_P 24 [2164710204891062288,57345763954397185]) s6_cfg s6_l_4 s6_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 6 := lowSearch s6_B s6_l_5 (by decide +kernel)

def s7_T : Nat := 8680820740569200760
def s7_R : List Nat := [0,1,2]
def s7_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
def s7_Z : List SliceD := []
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := fun _ h => by cases h
def s7_C : List (Nat × List (Nat × Nat × Nat)) := []
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[],[0]],[3,5,6],[1,2,7])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide)) (by decide +kernel)
def s7_PM : List Nat := [8,32,64]
def s7_QM : List Nat := [2,4,128]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 0 0 7 3 3 8 73 511 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[0,3,1,2,5]]
def s7_d_1 : List (List Nat) := [[w12,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_1 : LevelN true s7_T 1 s7_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelN_nil true s7_T 0) rfl rfl (by decide +kernel)
def s7_x_1 := toC16 s7_d_1
theorem s7_n_1 : 1 = s7_d_1.length := rfl
def s7_d_2 : List (List Nat) := [[w12,w0,w4],[w12,w4],[w33,w0,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_2 : LevelN true s7_T 2 s7_d_2 := levelStep_fast (nl := 1) (nx := s7_x_1) (decHints s7_P 1 [0]) s7_cfg s7_l_1 s7_n_1 rfl (by decide +kernel)
def s7_x_2 := toC16 s7_d_2
theorem s7_n_2 : 3 = s7_d_2.length := rfl
def s7_d_3 : List (List Nat) := [[w0,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 3) (nx := s7_x_2) (decHints s7_P 5 [274960]) s7_cfg s7_l_2 s7_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 4 := lowSearch s7_B s7_l_3 (by decide +kernel)

def s8_T : Nat := 8536140394893047414
def s8_R : List Nat := [0,1,2]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
def s8_Z : List SliceD := []
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := fun _ h => by cases h
def s8_C : List (Nat × List (Nat × Nat × Nat)) := []
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[0],[]],[1,2,4,5,6],[0,3,7])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide)) (by decide +kernel)
def s8_PM : List Nat := [2,4,16,32,64]
def s8_QM : List Nat := [1,8,128]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 0 0 7 5 3 8 4681 32767 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0,2,1,3]]
def s8_d_1 : List (List Nat) := [[w0,w34]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_1 : LevelN true s8_T 1 s8_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 0 []) s8_cfg (LevelN_nil true s8_T 0) rfl rfl (by decide +kernel)
def s8_x_1 := toC16 s8_d_1
theorem s8_n_1 : 1 = s8_d_1.length := rfl
def s8_d_2 : List (List Nat) := [[w0,w2,w7],[w35,w0,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_2 : LevelN true s8_T 2 s8_d_2 := levelStep_fast (nl := 1) (nx := s8_x_1) (decHints s8_P 1 [0]) s8_cfg s8_l_1 s8_n_1 rfl (by decide +kernel)
def s8_x_2 := toC16 s8_d_2
theorem s8_n_2 : 2 = s8_d_2.length := rfl
def s8_d_3 : List (List Nat) := [[w0,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 2) (nx := s8_x_2) (decHints s8_P 4 [12321]) s8_cfg s8_l_2 s8_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 4 := lowSearch s8_B s8_l_3 (by decide +kernel)

def s9_T : Nat := 15625477333024561368
def s9_R : List Nat := [0,1,2]
def s9_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
def s9_Z : List SliceD := []
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := fun _ h => by cases h
def s9_C : List (Nat × List (Nat × Nat × Nat)) := []
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[],[3,4,7],[1,2,5])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide)) (by decide +kernel)
def s9_PM : List Nat := [8,16,128]
def s9_QM : List Nat := [2,4,32]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 0 0 7 3 3 8 73 511 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := []
def s9_d_2 : List (List Nat) := [[w0,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_2 : LevelN true s9_T 2 s9_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 0 []) s9_cfg (LevelN_nil true s9_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 3 := lowSearch s9_B s9_l_2 (by decide +kernel)

def s10_T : Nat := 6329905862967580632
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s10_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_1 : SliceProp true s10_R s10_T (14757395258967641292,4,[0,3,2],false) := mkSlice (w := 2) s10_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_2 : SliceProp true s10_R s10_T (12297829382473034410,4,[2,3,1],false) := mkSlice (w := 1) s10_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_3 : SliceProp true s10_R s10_T (3689348814741910323,3,[0,2,3],false) := mkSlice (w := 0) s10_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_4 : SliceProp true s10_R s10_T (71777214294589695,3,[0,1,2],false) := mkSlice (w := 0) s10_B s9_B s9_L (by decide +kernel)
def s10_Z : List SliceD := [(1085102592571150095,4,[0,1,3],false),(14757395258967641292,4,[0,3,2],false),(12297829382473034410,4,[2,3,1],false),(3689348814741910323,3,[0,2,3],false),(71777214294589695,3,[0,1,2],false)]
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := by
  intro s hs
  unfold s10_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_4
  exact absurd hs (by simp)
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,0,1)]),(1,[]),(2,[]),(3,[]),(1,[(1,0,2)]),(1,[(3,0,2)]),(2,[(3,0,1)]),(0,[]),(1,[(1,1,2)]),(4,[]),(0,[(2,0,1)])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[3,4,6,7,8,9,10,12,14],[0,1,2,5,11,13,15])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [8,16,64,128,256,512,1024,4096,16384]
def s10_QM : List Nat := [1,2,4,32,2048,8192,32768]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 11 11 127 9 7 128 72624976668147841 9223372036854775807 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[1,2,3,7,0,9,6,4,11,13,14,12,8,19,20,21],[24,15,16,17,18,10,22,25,27,32,33,39,42,43,5,23],[26,28,29,30,31,34,35,36,37,38,40,41,44,45]]
def s10_d_3 : List (List Nat) := [[w0,w10,w5,w36],[w12,w37,w10,w5],[w12,w22,w4,w5],[w12,w38,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_3 : LevelN true s10_T 3 s10_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 1 [4]) s10_cfg (LevelN_nil true s10_T 2) rfl rfl (by decide +kernel)
def s10_x_3 := toC16 s10_d_3
theorem s10_n_3 : 4 = s10_d_3.length := rfl
def s10_d_4_0 : List (List Nat) := [[w0,w2,w4,w10,w5],[w0,w2,w10,w5],[w0,w2,w4,w5,w36],[w12,w0,w4,w10,w5],[w12,w0,w10,w5],[w39,w12,w0,w5],[w12,w0,w4,w5,w36],[w40,w12,w0,w4,w5],[w12,w0,w4,w5,w32],[w25,w12,w0,w4,w5],[w33,w0,w4,w5,w32],[w25,w33,w0,w4,w5],[w0,w2,w4,w5,w41],[w42,w0,w2,w4,w5],[w13,w0,w2,w5,w32],[w0,w2,w4,w43,w5],[w27,w0,w2,w4,w32],[w29,w0,w2,w18,w5],[w0,w2,w4,w18,w5],[w0,w2,w18,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_4_0 : LevelN true s10_T 4 s10_d_4_0 := levelStep_fast (nl := 4) (nx := s10_x_3) (decHints s10_P 45 [4918255433685275652,2180379984311644688,7363777508803773378]) s10_cfg s10_l_3 s10_n_3 rfl (by decide +kernel)
def s10_d_4_1 : List (List Nat) := [[w29,w0,w2,w19,w5],[w29,w0,w2,w4,w32],[w29,w25,w0,w2,w4],[w44,w0,w2,w4,w5],[w0,w2,w4,w5,w15],[w45,w0,w2,w4,w5],[w0,w2,w4,w46,w5],[w0,w2,w46,w5],[w0,w47,w2,w4,w32],[w48,w0,w2,w4,w5],[w0,w2,w4,w49,w5],[w50,w0,w2,w4,w32],[w50,w25,w0,w2,w4],[w22,w0,w2,w4,w5],[w38,w0,w2,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_4_1 : LevelN true s10_T 4 s10_d_4_1 := levelStep_fast (nl := 4) (nx := s10_x_3) (decHints s10_P 19 [145000411470889750,682267]) s10_cfg s10_l_3 s10_n_3 rfl (by decide +kernel)
def s10_d_4 : List (List Nat) := (s10_d_4_0 ++ s10_d_4_1)
theorem s10_l_4 : LevelN true s10_T 4 s10_d_4 := (LevelN_append s10_l_4_0 s10_l_4_1)
def s10_x_4 := toC16 s10_d_4
theorem s10_n_4 : 35 = s10_d_4.length := rfl
def s10_d_5 : List (List Nat) := [[w12,w0,w2,w4,w5],[w12,w0,w4,w5],[w33,w0,w4,w5],[w13,w0,w2,w4,w5],[w27,w0,w2,w4,w5],[w29,w0,w2,w4,w5],[w3,w0,w2,w4,w5],[w0,w47,w2,w4,w5],[w50,w0,w2,w4,w5],[w0,w2,w4,w5,w32],[w25,w0,w2,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_5 : LevelN true s10_T 5 s10_d_5 := levelStep_fast (nl := 35) (nx := s10_x_4) (decHints s10_P 229 [2964268095849562368,16149943586656431621,1851695399445117505,6773695569064123924,9354347313542625,12759033187113128210,4473013151453025596,8965595934328478485,12759069246992702348,3153082704884477886,2315356061694963749,152562951445660208,225411991140902156,12876567314985779232,1951660755604196148,3834026939566375107,4265811683641725267,14446673861621435]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_x_5 := toC16 s10_d_5
theorem s10_n_5 : 11 = s10_d_5.length := rfl
def s10_d_6 : List (List Nat) := [[w0,w2,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_6 : LevelN true s10_T 6 s10_d_6 := levelStep_fast (nl := 11) (nx := s10_x_5) (decHints s10_P 26 [8869471822032142520,3725324274304069681,75]) s10_cfg s10_l_5 s10_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 7 := lowSearch s10_B s10_l_6 (by decide +kernel)

def s11_T : Nat := 24581790057846018
def s11_R : List Nat := [0,1,2,3,4]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (3689348814741910323,6,[2,0,3,4],false) := mkSlice (w := 0) s11_B s5_B s5_L (by decide +kernel)
def s11_Z : List SliceD := [(3689348814741910323,6,[2,0,3,4],false)]
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := by
  intro s hs
  unfold s11_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_0
  exact absurd hs (by simp)
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[],[1,8,12,16,17,18],[0,2,3,4,5,9,13,19,21,24,26,28])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [2,256,4096,65536,131072,262144]
def s11_QM : List Nat := [1,4,8,16,32,512,8192,524288,2097152,16777216,67108864,268435456]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 1 1 4095 6 12 4096 1153203048319815681 (ofL [1152921504606846975,4095]) s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0]]
def s11_d_6 : List (List Nat) := [[w0,w2,w4,w5,w51]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_6 : LevelN true s11_T 6 s11_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 2 [155616]) s11_cfg (LevelN_nil true s11_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 7 := lowSearch s11_B s11_l_6 (by decide +kernel)

def s12_T : Nat := 6125551911681807618
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (3689348814741910323,4,[2,0,3],false) := mkSlice (w := 0) s12_B s3_B s3_L (by decide +kernel)
def s12_Z : List SliceD := [(3689348814741910323,4,[2,0,3],false)]
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := by
  intro s hs
  unfold s12_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_0
  exact absurd hs (by simp)
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[],[1,8,10,12],[0,2,3,4,5,9,11,13])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [2,256,1024,4096]
def s12_QM : List Nat := [1,4,8,16,32,512,2048,8192]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 1 1 255 4 8 256 16843009 4294967295 s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0]]
def s12_d_4 : List (List Nat) := [[w0,w2,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_4 : LevelN true s12_T 4 s12_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 2 [2784]) s12_cfg (LevelN_nil true s12_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 5 := lowSearch s12_B s12_l_4 (by decide +kernel)

def s13_T : Nat := 537062450486577012
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (6148914691236517205,4,[2,3,1],false) := mkSlice (w := 0) s13_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_1 : SliceProp true s13_R s13_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s13_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_2 : SliceProp true s13_R s13_T (1085102592571150095,3,[0,1,3],false) := mkSlice (w := 0) s13_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_3 : SliceProp true s13_R s13_T (71777214294589695,3,[0,1,2],false) := mkSlice (w := 0) s13_B s4_B s4_L (by decide +kernel)
def s13_Z : List SliceD := [(6148914691236517205,4,[2,3,1],false),(12297829382473034410,4,[1,2,3],false),(1085102592571150095,3,[0,1,3],false),(71777214294589695,3,[0,1,2],false)]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := by
  intro s hs
  unfold s13_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_3
  exact absurd hs (by simp)
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(3,0,2),(1,3,1)]),(0,[(1,0,2)]),(0,[]),(1,[]),(2,[]),(0,[(3,1,2)]),(3,[])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[],[2]],[2,4,5,6,8,9,10],[0,1,3,7,11,12,14])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [4,16,32,64,256,512,1024]
def s13_QM : List Nat := [1,2,8,128,2048,4096,16384]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 7 7 127 7 7 128 4432676798593 562949953421311 s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[2,4,6,3,8,0,1,5,7,11,10,9]]
def s13_d_3 : List (List Nat) := [[w0,w2,w4,w15]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_3 : LevelN true s13_T 3 s13_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 1 [5]) s13_cfg (LevelN_nil true s13_T 2) rfl rfl (by decide +kernel)
def s13_x_3 := toC16 s13_d_3
theorem s13_n_3 : 1 = s13_d_3.length := rfl
def s13_d_4 : List (List Nat) := [[w0,w2,w4,w1,w5],[w50,w0,w2,w4,w5],[w0,w2,w4,w5,w32]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_4 : LevelN true s13_T 4 s13_d_4 := levelStep_fast (nl := 1) (nx := s13_x_3) (decHints s13_P 7 [24199942]) s13_cfg s13_l_3 s13_n_3 rfl (by decide +kernel)
def s13_x_4 := toC16 s13_d_4
theorem s13_n_4 : 3 = s13_d_4.length := rfl
def s13_d_5 : List (List Nat) := [[w0,w2,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_5 : LevelN true s13_T 5 s13_d_5 := levelStep_fast (nl := 3) (nx := s13_x_4) (decHints s13_P 17 [1317902778045051616,8459]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 6 := lowSearch s13_B s13_l_5 (by decide +kernel)

def s14_T : Nat := 527489947634107728
def s14_R : List Nat := [0,1,2,3,4]
def s14_E : List (Nat × Nat × Nat) := [(0,4,5),(1,17,19),(2,0,4),(3,0,8),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (18446462603027742720,6,[1,0,2,3],false) := mkSlice (w := 16) s14_B s5_B s5_L (by decide +kernel)
def s14_Z : List SliceD := [(18446462603027742720,6,[1,0,2,3],false)]
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := by
  intro s hs
  unfold s14_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_0
  exact absurd hs (by simp)
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[],[4,8,17,25,26],[0,1,5,9,12,18,19,27,29,30])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [16,256,131072,33554432,67108864]
def s14_QM : List Nat := [1,2,32,512,4096,262144,524288,134217728,536870912,1073741824]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 1 1 1023 5 10 1024 1100586419201 1125899906842623 s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[0]]
def s14_d_6 : List (List Nat) := [[w0,w2,w4,w5,w51]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_6 : LevelN true s14_T 6 s14_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 2 [155616]) s14_cfg (LevelN_nil true s14_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 7 := lowSearch s14_B s14_l_6 (by decide +kernel)

def s15_T : Nat := 2238323168904224528
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (6148914691236517205,3,[1,2,3],false) := mkSlice (w := 0) s15_B s4_B s4_L (by decide +kernel)
def s15_Z : List SliceD := [(6148914691236517205,3,[1,2,3],false)]
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := by
  intro s hs
  unfold s15_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_0
  exact absurd hs (by simp)
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[],[4,8,9,12],[0,5,6,13,14])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [16,256,512,4096]
def s15_QM : List Nat := [1,32,64,8192,16384]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 1 1 31 4 5 32 33825 1048575 s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[0]]
def s15_d_3 : List (List Nat) := [[w0,w2,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_3 : LevelN true s15_T 3 s15_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 1 [0]) s15_cfg (LevelN_nil true s15_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 4 := lowSearch s15_B s15_l_3 (by decide +kernel)

def s16_T : Nat := 1230627376062533908
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s16_B s0_B s0_L (by decide +kernel)
def s16_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := by
  intro s hs
  unfold s16_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_0
  exact absurd hs (by simp)
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[],[2,4,8],[0,3,5,6,9,10])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [4,16,256]
def s16_QM : List Nat := [1,8,32,64,512,1024]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 1 1 63 3 6 64 4161 262143 s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[0]]
def s16_d_4 : List (List Nat) := [[w0,w2,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_4 : LevelN true s16_T 4 s16_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 2 [2272]) s16_cfg (LevelN_nil true s16_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 5 := lowSearch s16_B s16_l_4 (by decide +kernel)

def s17_T : Nat := 17795682518166861558
def s17_R : List Nat := [0,1,2]
def s17_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
def s17_Z : List SliceD := []
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := fun _ h => by cases h
def s17_C : List (Nat × List (Nat × Nat × Nat)) := []
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[],[0]],[1,2,4,7],[0,3])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide)) (by decide +kernel)
def s17_PM : List Nat := [2,4,16,128]
def s17_QM : List Nat := [1,8]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 0 0 3 4 2 4 85 255 s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[0,2,1,3]]
def s17_d_1 : List (List Nat) := [[w13,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_1 : LevelN true s17_T 1 s17_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 0 []) s17_cfg (LevelN_nil true s17_T 0) rfl rfl (by decide +kernel)
def s17_x_1 := toC16 s17_d_1
theorem s17_n_1 : 1 = s17_d_1.length := rfl
def s17_d_2 : List (List Nat) := [[w0,w4,w1],[w13,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_2 : LevelN true s17_T 2 s17_d_2 := levelStep_fast (nl := 1) (nx := s17_x_1) (decHints s17_P 2 [0]) s17_cfg s17_l_1 s17_n_1 rfl (by decide +kernel)
def s17_x_2 := toC16 s17_d_2
theorem s17_n_2 : 2 = s17_d_2.length := rfl
def s17_d_3 : List (List Nat) := [[w0,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_3 : LevelN true s17_T 3 s17_d_3 := levelStep_fast (nl := 2) (nx := s17_x_2) (decHints s17_P 4 [12321]) s17_cfg s17_l_2 s17_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 4 := lowSearch s17_B s17_l_3 (by decide +kernel)

def s18_T : Nat := 8589621456524310324
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_s_0 : SliceProp true s18_R s18_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s18_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_1 : SliceProp true s18_R s18_T (71777214294589695,4,[0,1,2],false) := mkSlice (w := 0) s18_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_2 : SliceProp true s18_R s18_T (1085102592571150095,3,[0,1,3],false) := mkSlice (w := 0) s18_B s4_B s4_L (by decide +kernel)
def s18_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false),(71777214294589695,4,[0,1,2],false),(1085102592571150095,3,[0,1,3],false)]
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := by
  intro s hs
  unfold s18_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_2
  exact absurd hs (by simp)
def s18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[(3,0,1)]),(1,[]),(2,[])]
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[2,4,5,8,9,13,14],[0,1,3,6,7,11,15])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [4,16,32,256,512,8192,16384]
def s18_QM : List Nat := [1,2,8,64,128,2048,32768]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 4 4 127 7 7 128 4432676798593 562949953421311 s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := [[0,2,3,1,4,5,6]]
def s18_d_3 : List (List Nat) := [[w52,w2,w4,w5],[w0,w2,w4,w15]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_3 : LevelN true s18_T 3 s18_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 0 []) s18_cfg (LevelN_nil true s18_T 2) rfl rfl (by decide +kernel)
def s18_x_3 := toC16 s18_d_3
theorem s18_n_3 : 2 = s18_d_3.length := rfl
def s18_d_4 : List (List Nat) := [[w8,w2,w4,w5],[w0,w2,w4,w1,w5],[w3,w0,w2,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_4 : LevelN true s18_T 4 s18_d_4 := levelStep_fast (nl := 2) (nx := s18_x_3) (decHints s18_P 8 [356528896]) s18_cfg s18_l_3 s18_n_3 rfl (by decide +kernel)
def s18_x_4 := toC16 s18_d_4
theorem s18_n_4 : 3 = s18_d_4.length := rfl
def s18_d_5 : List (List Nat) := [[w0,w2,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_5 : LevelN true s18_T 5 s18_d_5 := levelStep_fast (nl := 3) (nx := s18_x_4) (decHints s18_P 17 [1305501167620473568,4385]) s18_cfg s18_l_4 s18_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 6 := lowSearch s18_B s18_l_5 (by decide +kernel)

def s19_T : Nat := 6140188833812469046
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_s_0 : SliceProp true s19_R s19_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s19_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_1 : SliceProp true s19_R s19_T (3689348814741910323,4,[0,3,2],false) := mkSlice (w := 0) s19_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_2 : SliceProp true s19_R s19_T (71777214294589695,4,[1,0,2],false) := mkSlice (w := 0) s19_B s0_B s0_L (by decide +kernel)
def s19_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false),(3689348814741910323,4,[0,3,2],false),(71777214294589695,4,[1,0,2],false)]
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := by
  intro s hs
  unfold s19_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_2
  exact absurd hs (by simp)
def s19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[],[1,2,4,8,14],[0,3,6,9,15])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [2,4,16,256,16384]
def s19_QM : List Nat := [1,8,64,512,32768]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 3 3 31 5 5 32 1082401 33554431 s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := [[0,1,2]]
def s19_d_5 : List (List Nat) := [[w0,w2,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_5 : LevelN true s19_T 5 s19_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 10 [1092987878513632]) s19_cfg (LevelN_nil true s19_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 6 := lowSearch s19_B s19_l_5 (by decide +kernel)

def s20_T : Nat := 1519126196327351610
def s20_R : List Nat := [0,1,2,3,4]
def s20_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s20_s_0 : SliceProp true s20_R s20_T (6148914691236517205,6,[1,2,3,4],false) := mkSlice (w := 0) s20_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_1 : SliceProp true s20_R s20_T (3689348814741910323,6,[0,3,2,4],false) := mkSlice (w := 0) s20_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_2 : SliceProp true s20_R s20_T (71777214294589695,6,[1,2,0,4],false) := mkSlice (w := 0) s20_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_3 : SliceProp true s20_R s20_T (281470681808895,6,[1,2,3,0],false) := mkSlice (w := 0) s20_B s5_B s5_L (by decide +kernel)
def s20_Z : List SliceD := [(6148914691236517205,6,[1,2,3,4],false),(3689348814741910323,6,[0,3,2,4],false),(71777214294589695,6,[1,2,0,4],false),(281470681808895,6,[1,2,3,0],false)]
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := by
  intro s hs
  unfold s20_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_3
  exact absurd hs (by simp)
def s20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(3,0,1)]),(1,[]),(2,[(3,0,1)]),(3,[(3,0,1)]),(0,[]),(2,[]),(3,[])]
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[]],[1,3,4,5,8,16,26,28],[0,6,7,9,11,12,17,19,27,29,30])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [2,8,16,32,256,65536,67108864,268435456]
def s20_QM : List Nat := [1,64,128,512,2048,4096,131072,524288,134217728,536870912,1073741824]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 7 7 2047 8 11 2048 (ofL [36046397799139329,131136]) (ofL [1152921504606846975,268435455]) s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := [[1,0,2,4,3,5,6,7]]
def s20_d_6 : List (List Nat) := [[w35,w0,w4,w5,w51]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_6 : LevelN true s20_T 6 s20_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s20_P 21 [3017726493628301793,2346161660958]) s20_cfg (LevelN_nil true s20_T 5) rfl rfl (by decide +kernel)
def s20_x_6 := toC16 s20_d_6
theorem s20_n_6 : 1 = s20_d_6.length := rfl
def s20_d_7 : List (List Nat) := [[w0,w2,w4,w5,w51]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_7 : LevelN true s20_T 7 s20_d_7 := levelStep_fast (nl := 1) (nx := s20_x_6) (decHints s20_P 19 [2185899978157601248,22907539942]) s20_cfg s20_l_6 s20_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 8 := lowSearch s20_B s20_l_7 (by decide +kernel)

def s21_T : Nat := 18435766382111555544
def s21_R : List Nat := [0,1,2,3]
def s21_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
def s21_Z : List SliceD := []
theorem s21_Z_ok : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := fun _ h => by cases h
def s21_C : List (Nat × List (Nat × Nat × Nat)) := []
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[],[3,4,8,9],[0,1,2,5])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide)) (by decide +kernel)
def s21_PM : List Nat := [8,16,256,512]
def s21_QM : List Nat := [1,2,4,32]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 0 0 15 4 4 16 4369 65535 s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := []
def s21_d_3 : List (List Nat) := [[w0,w2,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_3 : LevelN true s21_T 3 s21_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s21_P 0 []) s21_cfg (LevelN_nil true s21_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 4 := lowSearch s21_B s21_l_3 (by decide +kernel)

def s22_T : Nat := 6130055580029703442
def s22_R : List Nat := [0,1,2,3]
def s22_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s22_s_0 : SliceProp true s22_R s22_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s22_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_1 : SliceProp true s22_R s22_T (1085102592571150095,4,[1,0,3],false) := mkSlice (w := 0) s22_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_2 : SliceProp true s22_R s22_T (71777214294589695,4,[1,0,2],false) := mkSlice (w := 0) s22_B s2_B s2_L (by decide +kernel)
def s22_Z : List SliceD := [(3689348814741910323,4,[0,2,3],false),(1085102592571150095,4,[1,0,3],false),(71777214294589695,4,[1,0,2],false)]
theorem s22_Z_ok : ∀ s ∈ s22_Z, SliceProp true s22_R s22_T s := by
  intro s hs
  unfold s22_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_2
  exact absurd hs (by simp)
def s22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[],[1,4,8,14],[0,3,5,6,9,15])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [2,16,256,16384]
def s22_QM : List Nat := [1,8,32,64,512,32768]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 3 3 63 4 6 64 266305 16777215 s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := [[0,1,2]]
def s22_d_5 : List (List Nat) := [[w0,w2,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_5 : LevelN true s22_T 5 s22_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s22_P 18 [666312135021024,1118737]) s22_cfg (LevelN_nil true s22_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 6 := lowSearch s22_B s22_l_5 (by decide +kernel)

def s23_T : Nat := 1374461295353598276
def s23_R : List Nat := [0,1,2,3,4]
def s23_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,17,21),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s23_s_0 : SliceProp true s23_R s23_T (1085102592571150095,6,[1,0,3,4],false) := mkSlice (w := 0) s23_B s22_B s22_L (by decide +kernel)
def s23_Z : List SliceD := [(1085102592571150095,6,[1,0,3,4],false)]
theorem s23_Z_ok : ∀ s ∈ s23_Z, SliceProp true s23_R s23_T s := by
  intro s hs
  unfold s23_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_0
  exact absurd hs (by simp)
def s23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[],[2,6,8,16,17,25,28],[0,3,9,10,14,18,21,22,27,29,30])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := [4,64,256,65536,131072,33554432,268435456]
def s23_QM : List Nat := [1,8,512,1024,16384,262144,2097152,4194304,134217728,536870912,1073741824]
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 1 1 2047 7 11 2048 (ofL [36046397799139329,64]) (ofL [1152921504606846975,131071]) s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := [[0]]
def s23_d_6 : List (List Nat) := [[w0,w2,w4,w5,w51]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_6 : LevelN true s23_T 6 s23_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s23_P 2 [135136]) s23_cfg (LevelN_nil true s23_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 7 := lowSearch s23_B s23_l_6 (by decide +kernel)

def s24_T : Nat := 16020111272008932946
def s24_R : List Nat := [0,1,2,3]
def s24_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s24_s_0 : SliceProp true s24_R s24_T (71777214294589695,4,[1,0,2],false) := mkSlice (w := 0) s24_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_1 : SliceProp true s24_R s24_T (1085102592571150095,3,[1,3,0],false) := mkSlice (w := 0) s24_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_2 : SliceProp true s24_R s24_T (18374966859414961920,4,[0,2,1],false) := mkSlice (w := 8) s24_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_3 : SliceProp true s24_R s24_T (12297829382473034410,3,[3,1,2],true) := mkSlice (w := 1) s24_B s4_B s4_L (by decide +kernel)
def s24_Z : List SliceD := [(71777214294589695,4,[1,0,2],false),(1085102592571150095,3,[1,3,0],false),(18374966859414961920,4,[0,2,1],false),(12297829382473034410,3,[3,1,2],true)]
theorem s24_Z_ok : ∀ s ∈ s24_Z, SliceProp true s24_R s24_T s := by
  intro s hs
  unfold s24_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_3
  exact absurd hs (by simp)
def s24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,0,1),(1,3,2)]),(0,[(2,0,2),(3,3,1)]),(1,[]),(0,[(0,0,1)]),(2,[]),(0,[]),(0,[(3,0,1)]),(3,[]),(0,[(1,0,2)]),(0,[(2,0,2)])]
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[[]],[1,6,9,10,11,15],[2,3,7,8,13])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := [2,64,512,1024,2048,32768]
def s24_QM : List Nat := [4,8,128,256,8192]
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 10 10 31 6 5 32 34636833 1073741823 s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_P : List (List Nat) := [[4,7,2,5,10,11,0,1,3,6,8,9,12,13,14]]
def s24_d_3 : List (List Nat) := [[w0,w2,w10,w5],[w44,w2,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_3 : LevelN true s24_T 3 s24_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s24_P 2 [118]) s24_cfg (LevelN_nil true s24_T 2) rfl rfl (by decide +kernel)
def s24_x_3 := toC16 s24_d_3
theorem s24_n_3 : 2 = s24_d_3.length := rfl
def s24_d_4 : List (List Nat) := [[w12,w0,w2,w4,w5],[w33,w0,w2,w4,w5],[w13,w0,w2,w4,w5],[w0,w2,w4,w1,w5],[w3,w0,w2,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_4 : LevelN true s24_T 4 s24_d_4 := levelStep_fast (nl := 2) (nx := s24_x_3) (decHints s24_P 13 [3185300781336612]) s24_cfg s24_l_3 s24_n_3 rfl (by decide +kernel)
def s24_x_4 := toC16 s24_d_4
theorem s24_n_4 : 5 = s24_d_4.length := rfl
def s24_d_5 : List (List Nat) := [[w0,w2,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_5 : LevelN true s24_T 5 s24_d_5 := levelStep_fast (nl := 5) (nx := s24_x_4) (decHints s24_P 24 [3107766322123117844,2208116703803]) s24_cfg s24_l_4 s24_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 6 := lowSearch s24_B s24_l_5 (by decide +kernel)

def s25_T : Nat := 8597502876133128016
def s25_R : List Nat := [0,1,2,3]
def s25_E : List (Nat × Nat × Nat) := [(0,4,5),(1,9,11),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
def s25_Z : List SliceD := []
theorem s25_Z_ok : ∀ s ∈ s25_Z, SliceProp true s25_R s25_T s := fun _ h => by cases h
def s25_C : List (Nat × List (Nat × Nat × Nat)) := []
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[],[4,6,8,9,10,13],[0,5,11])
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide)) (by decide +kernel)
def s25_PM : List Nat := [16,64,256,512,1024,8192]
def s25_QM : List Nat := [1,32,2048]
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 0 0 7 6 3 8 37449 262143 s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_P : List (List Nat) := []
def s25_d_3 : List (List Nat) := [[w0,w2,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_l_3 : LevelN true s25_T 3 s25_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s25_P 0 []) s25_cfg (LevelN_nil true s25_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 4 := lowSearch s25_B s25_l_3 (by decide +kernel)

def s26_T : Nat := 6633903476450548752
def s26_R : List Nat := [0,1,2,3]
def s26_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s26_s_0 : SliceProp true s26_R s26_T (6148914691236517205,3,[1,3,2],false) := mkSlice (w := 0) s26_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_1 : SliceProp true s26_R s26_T (18374966859414961920,3,[0,2,1],false) := mkSlice (w := 8) s26_B s4_B s4_L (by decide +kernel)
def s26_Z : List SliceD := [(6148914691236517205,3,[1,3,2],false),(18374966859414961920,3,[0,2,1],false)]
theorem s26_Z_ok : ∀ s ∈ s26_Z, SliceProp true s26_R s26_T s := by
  intro s hs
  unfold s26_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_1
  exact absurd hs (by simp)
def s26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[[]],[4,11,14],[0,3,5,6,9,15])
set_option maxHeartbeats 0 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := [16,2048,16384]
def s26_QM : List Nat := [1,8,32,64,512,32768]
def s26_C16 := toC16 s26_t.cuts
def s26_K16 := toC16 (s26_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 2 2 63 3 6 64 4161 262143 s26_PM s26_QM s26_C16 s26_K16 := mkDagCfg s26_B s26_tp (by decide +kernel)
def s26_P : List (List Nat) := [[0,2,3,1]]
def s26_d_3 : List (List Nat) := [[w9,w2,w4,w5],[w0,w47,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_3 : LevelN true s26_T 3 s26_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s26_P 0 []) s26_cfg (LevelN_nil true s26_T 2) rfl rfl (by decide +kernel)
def s26_x_3 := toC16 s26_d_3
theorem s26_n_3 : 2 = s26_d_3.length := rfl
def s26_d_4 : List (List Nat) := [[w0,w2,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_4 : LevelN true s26_T 4 s26_d_4 := levelStep_fast (nl := 2) (nx := s26_x_3) (decHints s26_P 4 [12816]) s26_cfg s26_l_3 s26_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 5 := lowSearch s26_B s26_l_4 (by decide +kernel)

def s27_T : Nat := 8454789230342009346
def s27_R : List Nat := [0,1,2,3,4]
def s27_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5),(3,4,12),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s27_s_0 : SliceProp true s27_R s27_T (3689348814741910323,6,[0,2,4,3],false) := mkSlice (w := 0) s27_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_1 : SliceProp true s27_R s27_T (1080880403494997760,4,[1,0,4],false) := mkSlice (w := 8) s27_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_2 : SliceProp true s27_R s27_T (4222189076152335,4,[1,0,4],false) := mkSlice (w := 0) s27_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_3 : SliceProp true s27_R s27_T (2459565876494606882,3,[3,2,4],true) := mkSlice (w := 1) s27_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_4 : SliceProp true s27_R s27_T (17361641481138401520,4,[0,1,4,3],false) := mkSlice (w := 4) s27_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_5 : SliceProp true s27_R s27_T (18374966859414961920,6,[1,0,4,2],false) := mkSlice (w := 8) s27_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_6 : SliceProp true s27_R s27_T (281470681808895,5,[1,2,0,3],false) := mkSlice (w := 0) s27_B s26_B s26_L (by decide +kernel)
def s27_Z : List SliceD := [(3689348814741910323,6,[0,2,4,3],false),(1080880403494997760,4,[1,0,4],false),(4222189076152335,4,[1,0,4],false),(2459565876494606882,3,[3,2,4],true),(17361641481138401520,4,[0,1,4,3],false),(18374966859414961920,6,[1,0,4,2],false),(281470681808895,5,[1,2,0,3],false)]
theorem s27_Z_ok : ∀ s ∈ s27_Z, SliceProp true s27_R s27_T s := by
  intro s hs
  unfold s27_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_6
  exact absurd hs (by simp)
def s27_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,1,3),(0,0,1)]),(1,[]),(0,[(0,0,1)]),(1,[(3,0,1)]),(2,[(3,0,1)]),(0,[(0,0,2)]),(0,[(0,1,3)]),(3,[]),(0,[]),(0,[(0,1,3),(2,0,1)]),(4,[]),(5,[(1,1,2),(2,4,0)]),(0,[(0,1,3),(1,1,2)]),(6,[(0,1,3)]),(5,[(3,0,1)]),(6,[(3,0,2)]),(2,[]),(6,[]),(0,[(2,0,1)]),(5,[(1,1,2)]),(0,[(2,0,2)]),(5,[(2,1,2)]),(0,[(1,1,2)]),(5,[])]
def s27_t : Tabs := (s27_C.map (mkCut true s27_Z),[],[[]],[1,9,12,13,14,18,20,22,24,29,30],[3,4,5,6,8,10,11,15,17,19,21,25,27,31])
set_option maxHeartbeats 0 in
theorem s27_tp : TabsP true s27_R s27_T s27_t := mkTabsP (cutsGood s27_Z_ok (by decide +kernel)) (by decide +kernel)
def s27_PM : List Nat := [2,512,4096,8192,16384,262144,1048576,4194304,16777216,536870912,1073741824]
def s27_QM : List Nat := [8,16,32,64,256,1024,2048,32768,131072,524288,2097152,33554432,134217728,2147483648]
def s27_C16 := toC16 s27_t.cuts
def s27_K16 := toC16 (s27_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s27_cfg : DagCfg true s27_R s27_T s27_E s27_t 24 24 16383 11 14 16384 (ofL [72061992352890881,4503874522055680,1048640]) (ofL [1152921504606846975,1152921504606846975,17179869183]) s27_PM s27_QM s27_C16 s27_K16 := mkDagCfg s27_B s27_tp (by decide +kernel)
def s27_P : List (List Nat) := [[1,8,7,3,17,10,16,6,24,26,25,27,28,29,30,14],[4,9,13,31,15,20,12,18,33,35,36,37,38,22,0,2],[5,11,32,34,19,21,39,23]]
def s27_d_3 : List (List Nat) := [[w33,w53,w31,w51]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_l_3 : LevelN true s27_T 3 s27_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s27_P 0 []) s27_cfg (LevelN_nil true s27_T 2) rfl rfl (by decide +kernel)
def s27_x_3 := toC16 s27_d_3
theorem s27_n_3 : 1 = s27_d_3.length := rfl
def s27_d_4 : List (List Nat) := [[w54,w33,w0,w31,w51],[w13,w33,w0,w31,w51],[w33,w0,w31,w51,w55],[w33,w53,w4,w5,w51],[w0,w2,w31,w51,w56],[w57,w0,w31,w4,w51],[w0,w2,w31,w58,w55],[w53,w0,w2,w31,w51]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_l_4 : LevelN true s27_T 4 s27_d_4 := levelStep_fast (nl := 1) (nx := s27_x_3) (decHints s27_P 6 [134252604]) s27_cfg s27_l_3 s27_n_3 rfl (by decide +kernel)
def s27_x_4 := toC16 s27_d_4
theorem s27_n_4 : 8 = s27_d_4.length := rfl
def s27_d_5 : List (List Nat) := [[w54,w33,w0,w4,w5,w51],[w59,w33,w0,w4,w5,w51],[w13,w33,w0,w4,w5,w51],[w60,w33,w0,w4,w5,w51],[w33,w0,w31,w4,w51],[w33,w0,w4,w5,w51,w55],[w61,w0,w4,w5,w51],[w62,w0,w2,w4,w5,w51],[w0,w2,w4,w5,w51,w56],[w13,w0,w2,w31,w51],[w57,w0,w4,w5,w51],[w0,w2,w31,w4,w51,w58],[w0,w2,w4,w5,w58,w55],[w60,w0,w2,w31,w4,w51],[w0,w2,w31,w51,w55],[w53,w0,w2,w4,w5,w51]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_l_5 : LevelN true s27_T 5 s27_d_5 := levelStep_fast (nl := 8) (nx := s27_x_4) (decHints s27_P 70 [9473222530967122764,1240100822513214371,13050030304150952755,266477003175166118,6392775806368613301,39137116474575797]) s27_cfg s27_l_4 s27_n_4 rfl (by decide +kernel)
def s27_x_5 := toC16 s27_d_5
theorem s27_n_5 : 16 = s27_d_5.length := rfl
def s27_d_6 : List (List Nat) := [[w33,w0,w4,w5,w51],[w0,w2,w4,w7,w5,w51],[w13,w0,w2,w4,w5,w51],[w0,w2,w4,w5,w51,w58],[w60,w0,w2,w4,w5,w51],[w0,w2,w31,w4,w51],[w0,w2,w4,w5,w51,w55]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_l_6 : LevelN true s27_T 6 s27_d_6 := levelStep_fast (nl := 16) (nx := s27_x_5) (decHints s27_P 212 [11716997564791402769,2356116130578534962,5448003919499440563,2378463561797219507,16168028224028287265,16150291654011040322,16150080562131132515,2613253550210289073,18130625186986332692,12327550924282462724,13453419769920553387,512036495205614144,4469735557080079198,13835089451525013511,1176093421441712818,18087928819362837,5113440]) s27_cfg s27_l_5 s27_n_5 rfl (by decide +kernel)
def s27_x_6 := toC16 s27_d_6
theorem s27_n_6 : 7 = s27_d_6.length := rfl
def s27_d_7 : List (List Nat) := [[w0,w2,w4,w5,w51]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_l_7 : LevelN true s27_T 7 s27_d_7 := levelStep_fast (nl := 7) (nx := s27_x_6) (decHints s27_P 32 [812337197687603681,12685725368181462043,6317059]) s27_cfg s27_l_6 s27_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 8 := lowSearch s27_B s27_l_7 (by decide +kernel)

def s28_T : Nat := 1531247238284580160
def s28_R : List Nat := [0,1,2,3]
def s28_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s28_B : baseOK s28_T s28_R s28_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s28_s_0 : SliceProp true s28_R s28_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s28_B s7_B s7_L (by decide +kernel)
def s28_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s28_Z_ok : ∀ s ∈ s28_Z, SliceProp true s28_R s28_T s := by
  intro s hs
  unfold s28_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_0
  exact absurd hs (by simp)
def s28_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s28_t : Tabs := (s28_C.map (mkCut true s28_Z),[],[],[6,10,12],[2,4,7,11,13,14])
set_option maxHeartbeats 0 in
theorem s28_tp : TabsP true s28_R s28_T s28_t := mkTabsP (cutsGood s28_Z_ok (by decide +kernel)) (by decide +kernel)
def s28_PM : List Nat := [64,1024,4096]
def s28_QM : List Nat := [4,16,128,2048,8192,16384]
def s28_C16 := toC16 s28_t.cuts
def s28_K16 := toC16 (s28_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s28_cfg : DagCfg true s28_R s28_T s28_E s28_t 1 1 63 3 6 64 4161 262143 s28_PM s28_QM s28_C16 s28_K16 := mkDagCfg s28_B s28_tp (by decide +kernel)
def s28_P : List (List Nat) := [[0]]
def s28_d_4 : List (List Nat) := [[w0,w2,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_l_4 : LevelN true s28_T 4 s28_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s28_P 2 [2272]) s28_cfg (LevelN_nil true s28_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_L : LowN true s28_R s28_T 5 := lowSearch s28_B s28_l_4 (by decide +kernel)

def s29_T : Nat := 18068717411758045888
def s29_R : List Nat := [0,1,2,3]
def s29_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s29_B : baseOK s29_T s29_R s29_E = true := by decide +kernel
def s29_Z : List SliceD := []
theorem s29_Z_ok : ∀ s ∈ s29_Z, SliceProp true s29_R s29_T s := fun _ h => by cases h
def s29_C : List (Nat × List (Nat × Nat × Nat)) := []
def s29_t : Tabs := (s29_C.map (mkCut true s29_Z),[],[],[6,7,11,12],[2,3,4,5,8])
set_option maxHeartbeats 0 in
theorem s29_tp : TabsP true s29_R s29_T s29_t := mkTabsP (cutsGood s29_Z_ok (by decide)) (by decide +kernel)
def s29_PM : List Nat := [64,128,2048,4096]
def s29_QM : List Nat := [4,8,16,32,256]
def s29_C16 := toC16 s29_t.cuts
def s29_K16 := toC16 (s29_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s29_cfg : DagCfg true s29_R s29_T s29_E s29_t 0 0 31 4 5 32 33825 1048575 s29_PM s29_QM s29_C16 s29_K16 := mkDagCfg s29_B s29_tp (by decide +kernel)
def s29_P : List (List Nat) := []
def s29_d_3 : List (List Nat) := [[w0,w2,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_l_3 : LevelN true s29_T 3 s29_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s29_P 0 []) s29_cfg (LevelN_nil true s29_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_L : LowN true s29_R s29_T 4 := lowSearch s29_B s29_l_3 (by decide +kernel)

def s30_T : Nat := 520011842634347524
def s30_R : List Nat := [0,1,2,3,4]
def s30_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,2,6),(3,4,12),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s30_B : baseOK s30_T s30_R s30_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s30_s_0 : SliceProp true s30_R s30_T (2459565876494606882,4,[2,3,4],false) := mkSlice (w := 1) s30_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_1 : SliceProp true s30_R s30_T (11574427654092267680,4,[1,3,4],false) := mkSlice (w := 5) s30_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_2 : SliceProp true s30_R s30_T (23925738098196565,3,[2,1,4],false) := mkSlice (w := 0) s30_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_3 : SliceProp true s30_R s30_T (6148914691236517205,7,[2,3,1,4],false) := mkSlice (w := 0) s30_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_4 : SliceProp true s30_R s30_T (17361641481138401520,6,[1,0,4,3],false) := mkSlice (w := 4) s30_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_5 : SliceProp true s30_R s30_T (18374966859414961920,6,[0,1,2,4],false) := mkSlice (w := 8) s30_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_6 : SliceProp true s30_R s30_T (281470681808895,5,[0,2,1,3],false) := mkSlice (w := 0) s30_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_7 : SliceProp true s30_R s30_T (12297829382473034410,5,[1,2,3,4],false) := mkSlice (w := 1) s30_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_8 : SliceProp true s30_R s30_T (1229782938247303441,4,[2,3,4],false) := mkSlice (w := 0) s30_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_9 : SliceProp true s30_R s30_T (4222189076152335,3,[0,1,4],false) := mkSlice (w := 0) s30_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_10 : SliceProp true s30_R s30_T (12249977906276641280,4,[1,2,4],false) := mkSlice (w := 9) s30_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_11 : SliceProp true s30_R s30_T (280375465148160,3,[0,1,2],false) := mkSlice (w := 8) s30_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_12 : SliceProp true s30_R s30_T (1080880403494997760,3,[0,1,4],false) := mkSlice (w := 8) s30_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_13 : SliceProp true s30_R s30_T (18446462603027742720,4,[0,3,2,1],true) := mkSlice (w := 16) s30_B s29_B s29_L (by decide +kernel)
def s30_Z : List SliceD := [(2459565876494606882,4,[2,3,4],false),(11574427654092267680,4,[1,3,4],false),(23925738098196565,3,[2,1,4],false),(6148914691236517205,7,[2,3,1,4],false),(17361641481138401520,6,[1,0,4,3],false),(18374966859414961920,6,[0,1,2,4],false),(281470681808895,5,[0,2,1,3],false),(12297829382473034410,5,[1,2,3,4],false),(1229782938247303441,4,[2,3,4],false),(4222189076152335,3,[0,1,4],false),(12249977906276641280,4,[1,2,4],false),(280375465148160,3,[0,1,2],false),(1080880403494997760,3,[0,1,4],false),(18446462603027742720,4,[0,3,2,1],true)]
theorem s30_Z_ok : ∀ s ∈ s30_Z, SliceProp true s30_R s30_T s := by
  intro s hs
  unfold s30_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_13
  exact absurd hs (by simp)
def s30_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,0,1)]),(1,[]),(2,[]),(3,[(0,0,1),(1,4,2)]),(4,[(2,0,1)]),(3,[(2,0,3),(1,4,2)]),(3,[(3,2,3),(1,0,2)]),(3,[(2,0,2),(1,2,3)]),(5,[(3,0,1)]),(3,[(2,1,3),(1,4,2)]),(5,[(0,0,1)]),(0,[]),(3,[]),(3,[(0,0,1),(3,2,3)]),(3,[(2,0,1),(3,2,3)]),(3,[(0,0,3),(3,2,3)]),(3,[(2,0,3),(3,2,3)]),(3,[(0,1,3),(3,2,3)]),(3,[(2,1,3),(3,2,3)]),(3,[(0,0,1),(1,2,3)]),(3,[(2,0,1),(1,2,3)]),(3,[(2,0,3),(1,2,3)]),(3,[(2,1,3),(1,2,3)]),(4,[(1,0,3),(0,0,1)]),(6,[(3,0,2)]),(3,[(2,0,2),(0,4,3)]),(3,[(2,0,2),(2,4,3)]),(7,[]),(8,[(0,0,1)]),(5,[(1,2,3)]),(9,[]),(10,[]),(5,[]),(4,[]),(0,[(2,0,1)]),(6,[(0,1,3)]),(3,[(0,0,1)]),(3,[(2,0,1)]),(5,[(2,1,3),(1,4,2)]),(11,[]),(5,[(2,1,2),(1,4,3)]),(5,[(2,1,2),(3,4,3)]),(4,[(2,0,3),(1,4,2)]),(4,[(0,2,3),(1,4,0)]),(4,[(1,2,3),(2,4,0)]),(4,[(3,2,3),(2,2,3)]),(4,[(0,0,1)]),(3,[(3,2,3)]),(3,[(1,2,3)]),(12,[]),(5,[(0,1,2)]),(4,[(1,0,2)]),(13,[]),(4,[(0,0,3)]),(3,[(2,0,2),(1,4,3)]),(4,[(2,0,2)]),(3,[(2,0,2),(3,4,3)]),(6,[]),(5,[(1,1,3)]),(3,[(2,1,2),(3,4,0)]),(4,[(3,0,3)]),(3,[(2,1,2),(1,4,3)]),(5,[(2,1,3)]),(3,[(2,1,2),(3,4,3)]),(5,[(0,1,3)]),(3,[(0,0,3),(1,2,3)]),(3,[(1,2,3),(0,4,0)]),(3,[(0,1,3),(1,2,3)]),(3,[(3,2,3),(3,4,0)]),(4,[(3,0,2)]),(5,[(3,1,3)]),(4,[(0,0,2)]),(5,[(1,1,2)]),(4,[(1,0,3)]),(5,[(2,1,2)]),(3,[(0,0,1),(1,4,3)]),(4,[(1,2,3)]),(4,[(0,2,3)]),(4,[(3,2,3)]),(4,[(2,2,3)]),(3,[(0,0,3),(1,4,2)]),(3,[(0,1,3),(1,4,2)]),(3,[(0,1,3),(3,4,0)]),(3,[(2,1,3),(3,4,0)]),(3,[(2,0,2)]),(3,[(2,1,2)]),(3,[(0,0,3)]),(3,[(2,0,3)]),(3,[(0,1,3)]),(3,[(2,1,3)])]
def s30_t : Tabs := (s30_C.map (mkCut true s30_Z),[],[[]],[2,10,12,13,14,16,18,20,21,24,25,26],[0,1,3,4,5,6,7,8,9,11,15,19,22,23,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s30_tp : TabsP true s30_R s30_T s30_t := mkTabsP (cutsGood s30_Z_ok (by decide +kernel)) (by decide +kernel)
def s30_PM : List Nat := [4,1024,4096,8192,16384,65536,262144,1048576,2097152,16777216,33554432,67108864]
def s30_QM : List Nat := [1,2,8,16,32,64,128,256,512,2048,32768,524288,4194304,8388608,134217728,268435456,536870912,1073741824,2147483648]
def s30_C16 := toC16 s30_t.cuts
def s30_K16 := toC16 (s30_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s30_cfg : DagCfg true s30_R s30_T s30_E s30_t 90 90 524287 12 19 524288 (ofL [144115462954287105,18014432869285888,2251804108660736,536871936]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,281474976710655]) s30_PM s30_QM s30_C16 s30_K16 := mkDagCfg s30_B s30_tp (by decide +kernel)
def s30_P : List (List Nat) := [[11,2,33,32,0,1,30,27,12,4,24,31,8,57,34,36],[35,52,39,58,51,5,70,19,37,13,49,62,90,3,26,64],[69,29,7,93,95,96,105,91,92,94,97,99,100,104,107,108],[109,14,15,20,98,101,102,113,114,115,119,16,103,106,118,50],[72,76,78,9,21,22,23,110,112,116,46,47,48,125,142,146],[152,168,189,77,10,18,111,117,43,120,128,129,130,134,135,136],[139,140,53,141,143,60,147,149,150,158,159,160,161,162,166,167],[170,171,172,190,28,121,122,123,124,126,127,131,132,133,137,138],[55,144,145,148,151,153,154,163,164,169,174,175,176,178,179,181],[182,184,186,187,201,203,81,38,40,41,54,61,155,156,157,165],[173,65,177,66,67,180,183,185,188,192,71,193,195,74,200,202],[206,207,215,223,79,80,84,85,6,17,25,42,44,45,56,59],[63,68,191,194,73,196,197,75,198,199,204,205,208,209,210,211],[212,213,214,216,217,218,219,220,221,222,224,225,226,227,228,229],[230,231,82,83,232,86,87,88,89]]
def s30_d_3 : List (List Nat) := [[w0,w63,w64,w65]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_l_3 : LevelN true s30_T 3 s30_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s30_P 1 [4]) s30_cfg (LevelN_nil true s30_T 2) rfl rfl (by decide +kernel)
def s30_x_3 := toC16 s30_d_3
theorem s30_n_3 : 1 = s30_d_3.length := rfl
def s30_d_4_0 : List (List Nat) := [[w8,w66,w2,w31,w51],[w67,w68,w69,w8,w4],[w8,w2,w31,w70,w51],[w8,w71,w2,w31,w51],[w72,w8,w4,w5,w51],[w73,w8,w2,w31,w51],[w8,w2,w31,w63,w51],[w74,w2,w31,w4,w51],[w2,w31,w4,w75,w51],[w8,w31,w4,w76,w51],[w72,w8,w31,w4,w51],[w77,w78,w8,w2,w4],[w2,w4,w79,w5,w51],[w80,w0,w31,w64,w51],[w81,w2,w31,w70,w51],[w67,w0,w4,w64,w65],[w67,w82,w0,w2,w4],[w73,w0,w2,w31,w65],[w0,w2,w31,w63,w65],[w77,w0,w4,w64,w65]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_l_4_0 : LevelN true s30_T 4 s30_d_4_0 := levelStep_fast (nl := 1) (nx := s30_x_3) (decHints s30_P 5 [471613893]) s30_cfg s30_l_3 s30_n_3 rfl (by decide +kernel)
def s30_d_4_1 : List (List Nat) := [[w77,w82,w0,w2,w4],[w83,w2,w31,w70,w51],[w12,w2,w31,w70,w51],[w12,w71,w2,w31,w51],[w0,w2,w63,w64,w51],[w12,w4,w64,w51,w84],[w12,w31,w85,w64,w51],[w0,w2,w31,w86,w87],[w88,w31,w4,w76,w51],[w77,w0,w2,w89,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_l_4_1 : LevelN true s30_T 4 s30_d_4_1 := levelStep_fast (nl := 1) (nx := s30_x_3) (decHints s30_P 5 [4463681]) s30_cfg s30_l_3 s30_n_3 rfl (by decide +kernel)
def s30_d_4 : List (List Nat) := (s30_d_4_0 ++ s30_d_4_1)
theorem s30_l_4 : LevelN true s30_T 4 s30_d_4 := (LevelN_append s30_l_4_0 s30_l_4_1)
def s30_x_4 := toC16 s30_d_4
theorem s30_n_4 : 30 = s30_d_4.length := rfl
def s30_d_5_0 : List (List Nat) := [[w90,w8,w2,w4,w5,w51],[w8,w2,w91,w4,w5,w51],[w8,w2,w4,w5,w51,w92],[w93,w8,w2,w4,w5,w51],[w35,w69,w8,w4,w5,w51],[w8,w66,w2,w4,w5,w51],[w8,w2,w4,w5,w51,w94],[w95,w8,w2,w4,w5,w51],[w68,w69,w8,w4,w5,w51],[w68,w8,w2,w31,w4,w51],[w67,w68,w8,w2,w4,w51],[w96,w2,w4,w5,w51,w65],[w8,w2,w31,w4,w51,w65],[w24,w8,w2,w4,w51,w65],[w8,w2,w97,w4,w5,w65],[w98,w8,w2,w4,w5,w65],[w8,w2,w70,w4,w5,w51],[w8,w2,w4,w99,w5,w65],[w67,w8,w2,w4,w5,w65],[w8,w2,w4,w100,w5,w51]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_l_5_0 : LevelN true s30_T 5 s30_d_5_0 := levelStep_fast (nl := 30) (nx := s30_x_4) (decHints s30_P 34 [1953603247236888876,8050151637760015,15018833843401312543,729332347865927575]) s30_cfg s30_l_4 s30_n_4 rfl (by decide +kernel)
def s30_d_5_1 : List (List Nat) := [[w8,w71,w2,w4,w5,w51],[w8,w101,w2,w4,w5,w51],[w69,w8,w2,w31,w4,w51],[w24,w69,w8,w2,w4,w51],[w98,w69,w8,w2,w4,w5],[w67,w69,w8,w2,w4,w5],[w8,w2,w4,w64,w5,w51],[w8,w2,w4,w5,w51,w84],[w77,w8,w2,w4,w5,w51],[w8,w2,w31,w4,w99,w51],[w67,w8,w2,w31,w4,w51],[w8,w2,w31,w4,w64,w51],[w90,w8,w2,w31,w4,w51],[w8,w2,w102,w31,w4,w51],[w8,w2,w31,w4,w51,w84],[w77,w8,w2,w31,w4,w51],[w78,w8,w2,w31,w4,w51],[w2,w4,w103,w5,w51],[w8,w2,w4,w104,w5,w51],[w105,w8,w2,w4,w5,w51]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_l_5_1 : LevelN true s30_T 5 s30_d_5_1 := levelStep_fast (nl := 30) (nx := s30_x_4) (decHints s30_P 43 [11599319414755412876,11284309865207107532,2088704529927219913,15770130164089935261,4160051338]) s30_cfg s30_l_4 s30_n_4 rfl (by decide +kernel)
def s30_d_5_2 : List (List Nat) := [[w8,w2,w106,w4,w5,w51],[w8,w2,w4,w107,w5,w51],[w8,w2,w4,w5,w108,w51],[w73,w8,w2,w4,w5,w51],[w8,w2,w109,w4,w5,w51],[w8,w2,w63,w4,w5,w51],[w0,w110,w31,w64,w51],[w0,w110,w2,w31,w51,w84],[w78,w0,w110,w2,w31,w51],[w111,w2,w4,w5,w51,w92],[w111,w2,w112,w4,w5,w51],[w69,w0,w2,w4,w5,w92],[w113,w0,w2,w31,w51],[w0,w2,w31,w4,w51,w114],[w115,w2,w4,w5,w51,w94],[w115,w2,w116,w4,w5,w51],[w0,w66,w2,w31,w51],[w69,w0,w2,w4,w5,w94],[w0,w2,w31,w4,w51,w94],[w67,w68,w0,w2,w4,w65]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_l_5_2 : LevelN true s30_T 5 s30_d_5_2 := levelStep_fast (nl := 30) (nx := s30_x_4) (decHints s30_P 45 [12436616814452096171,6968876513000442175,6126043667421549908,206445617601]) s30_cfg s30_l_4 s30_n_4 rfl (by decide +kernel)
def s30_d_5_3 : List (List Nat) := [[w67,w68,w69,w0,w2,w4],[w68,w0,w2,w4,w51,w84],[w117,w0,w2,w4,w51],[w0,w118,w2,w4,w51],[w0,w2,w4,w119,w5,w51],[w0,w2,w31,w4,w119,w51],[w0,w2,w4,w119,w51],[w0,w2,w120,w4,w51],[w81,w2,w31,w4,w51,w65],[w24,w81,w2,w4,w51,w65],[w81,w2,w97,w4,w5,w65],[w81,w2,w70,w4,w5,w51],[w81,w2,w4,w99,w5,w65],[w81,w2,w4,w100,w5,w51],[w0,w4,w64,w5,w51,w65],[w82,w0,w2,w4,w5,w51],[w0,w2,w31,w4,w99,w65],[w67,w0,w2,w31,w4,w65],[w0,w31,w4,w64,w51,w65],[w121,w0,w31,w4,w51,w65]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_l_5_3 : LevelN true s30_T 5 s30_d_5_3 := levelStep_fast (nl := 30) (nx := s30_x_4) (decHints s30_P 49 [4268114704732986560,3694556862002117441,1355824636640898619,18141428648919444417,6690240319776]) s30_cfg s30_l_4 s30_n_4 rfl (by decide +kernel)
def s30_d_5_4 : List (List Nat) := [[w0,w2,w102,w31,w4,w65],[w77,w0,w2,w31,w4,w65],[w0,w2,w31,w4,w51,w122],[w82,w0,w2,w31,w4,w51],[w0,w2,w31,w70,w51,w65],[w0,w2,w31,w70,w51],[w105,w0,w2,w4,w5,w65],[w123,w0,w2,w4,w5,w65],[w0,w2,w4,w107,w5,w65],[w73,w0,w2,w4,w5,w65],[w124,w0,w2,w4,w5,w65],[w0,w2,w63,w4,w5,w65],[w24,w0,w2,w125,w51],[w0,w2,w126,w4,w5,w51],[w127,w0,w4,w64,w5,w51],[w0,w2,w31,w126,w4,w51],[w127,w0,w31,w4,w64,w51],[w0,w71,w2,w31,w51],[w0,w2,w4,w128,w5,w51],[w77,w69,w0,w2,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_l_5_4 : LevelN true s30_T 5 s30_d_5_4 := levelStep_fast (nl := 30) (nx := s30_x_4) (decHints s30_P 55 [3840375269324832068,15056146746714309170,5549508083889624540,2572599984395630139,3684662258677709919,23298]) s30_cfg s30_l_4 s30_n_4 rfl (by decide +kernel)
def s30_d_5_5 : List (List Nat) := [[w67,w69,w0,w2,w31,w4],[w0,w2,w31,w4,w128,w51],[w77,w69,w0,w2,w31,w4],[w69,w0,w2,w4,w107,w5],[w129,w2,w4,w64,w5,w51],[w67,w0,w2,w4,w64,w51],[w0,w2,w31,w4,w5,w87],[w0,w2,w31,w4,w130,w5],[w72,w0,w2,w4,w5,w51],[w0,w2,w131,w4,w5,w51],[w0,w2,w31,w4,w108,w51],[w73,w0,w2,w31,w51],[w0,w2,w109,w31,w4,w51],[w0,w2,w31,w63,w51],[w0,w2,w31,w4,w51,w132],[w129,w2,w31,w4,w64,w51],[w0,w2,w4,w64,w51,w84],[w77,w0,w2,w4,w64,w51],[w0,w2,w31,w85,w64,w51],[w133,w0,w2,w31,w4,w51]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_l_5_5 : LevelN true s30_T 5 s30_d_5_5 := levelStep_fast (nl := 30) (nx := s30_x_4) (decHints s30_P 83 [10020328280888294011,16572507360633672971,4995166309898644615,7298946704657355300,5567607840360999954,15351439325024821883,1106590085484492494,9731544062]) s30_cfg s30_l_4 s30_n_4 rfl (by decide +kernel)
def s30_d_5_6 : List (List Nat) := [[w0,w2,w31,w4,w51,w87],[w0,w2,w31,w4,w87],[w0,w2,w31,w4,w130],[w121,w12,w31,w4,w51],[w0,w2,w31,w4,w51,w134],[w90,w0,w2,w4,w51,w84],[w0,w2,w31,w4,w76,w51],[w0,w31,w4,w76,w51],[w135,w0,w31,w4,w51],[w12,w2,w31,w4,w51,w84],[w9,w0,w2,w31,w51,w84],[w72,w0,w2,w31,w4,w51],[w0,w2,w131,w31,w4,w51],[w77,w78,w0,w2,w4],[w0,w2,w89,w31,w4,w51],[w78,w12,w2,w31,w4,w51],[w78,w9,w0,w2,w31,w51],[w136,w2,w4,w104,w5,w51],[w137,w2,w106,w4,w5,w51],[w98,w12,w138,w4,w5,w51]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_l_5_6 : LevelN true s30_T 5 s30_d_5_6 := levelStep_fast (nl := 30) (nx := s30_x_4) (decHints s30_P 85 [647426788287702054,4316124490734236388,4258123421366704987,17370707920967479505,12780737589696749872,5409261983814606547,12472085669280294501,9304386687665239569,702635]) s30_cfg s30_l_4 s30_n_4 rfl (by decide +kernel)
def s30_d_5_7 : List (List Nat) := [[w139,w2,w4,w5,w108,w51],[w0,w2,w140,w4,w5,w51],[w0,w2,w4,w141,w5,w51]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_l_5_7 : LevelN true s30_T 5 s30_d_5_7 := levelStep_fast (nl := 30) (nx := s30_x_4) (decHints s30_P 8 [662861953]) s30_cfg s30_l_4 s30_n_4 rfl (by decide +kernel)
def s30_d_5 : List (List Nat) := (((s30_d_5_0 ++ s30_d_5_1) ++ (s30_d_5_2 ++ s30_d_5_3)) ++ ((s30_d_5_4 ++ s30_d_5_5) ++ (s30_d_5_6 ++ s30_d_5_7)))
theorem s30_l_5 : LevelN true s30_T 5 s30_d_5 := (LevelN_append (LevelN_append (LevelN_append s30_l_5_0 s30_l_5_1) (LevelN_append s30_l_5_2 s30_l_5_3)) (LevelN_append (LevelN_append s30_l_5_4 s30_l_5_5) (LevelN_append s30_l_5_6 s30_l_5_7)))
def s30_x_5 := toC16 s30_d_5
set_option maxHeartbeats 0 in
theorem s30_n_5 : 143 = s30_d_5.length := by decide +kernel
def s30_d_6_0 : List (List Nat) := [[w8,w2,w4,w5,w51,w142],[w8,w143,w2,w4,w5,w51],[w35,w8,w2,w4,w5,w51],[w68,w8,w2,w4,w5,w51],[w8,w2,w4,w5,w51,w65],[w69,w8,w2,w4,w5,w51],[w8,w2,w31,w4,w5,w51],[w8,w2,w31,w4,w51],[w24,w8,w2,w4,w51],[w8,w2,w97,w4,w5,w51],[w98,w8,w2,w4,w5,w51],[w8,w2,w4,w99,w5,w51],[w67,w8,w2,w4,w5,w51],[w144,w0,w2,w4,w5,w51],[w0,w2,w4,w5,w51,w145],[w0,w110,w2,w31,w5,w51],[w0,w110,w2,w31,w51],[w35,w111,w2,w4,w5,w51],[w111,w2,w4,w5,w51],[w90,w0,w2,w4,w5,w51]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_l_6_0 : LevelN true s30_T 6 s30_d_6_0 := levelStep_fast (nl := 143) (nx := s30_x_5) (decHints s30_P 557 [5800777102540043527,8192243095429536046,11049582267628288631,2184253999873634485,14486284564782058251,5790095150357262769,17345930185744685321,11650984417422941073,16262527988505705644,15195177145003252992,15064467776154370554,6723097545152723906,11574566645130853403,5623622760991035289,15766487599873118444,2186873057022700973,944378548313972976,11068212893637515547,6132743746017106715,4558176217396798795,1102207761629527882,4549195548933561245,10511882382394859166,16509806686075205915,2205870674922905233,6149480521586438389,1953341411770298864,1364719706203656239,10398559868221497484,11072554726101815129,1508721317467590841,11655273113488866720,3388689388400160283,16265369051697450946,5556627262374875312,9761567704166047725,729496279861764914,542545079530643774,2576734541082271776,6076556929095774566,7224675626319557666,6144052714069435364,4991471921784964436,4913231769282814501,10979511205415417422,3415188007748856073,8680539241710983430,13252156371927951774,7001998464988053984,13120643898761720081,31]) s30_cfg s30_l_5 s30_n_5 rfl (by decide +kernel)
def s30_d_6_1 : List (List Nat) := [[w0,w2,w91,w4,w5,w51],[w35,w0,w2,w4,w5,w51,w92],[w0,w2,w4,w5,w51,w92],[w93,w0,w2,w4,w5,w51],[w35,w0,w2,w112,w4,w5,w51],[w35,w0,w2,w4,w5,w51,w65],[w35,w69,w0,w2,w4,w5,w51],[w113,w0,w2,w4,w5,w51],[w0,w2,w4,w5,w51,w114],[w0,w47,w2,w31,w4,w51],[w68,w115,w2,w4,w5,w51],[w115,w2,w4,w5,w51],[w0,w66,w2,w4,w5,w51],[w68,w0,w2,w4,w5,w51,w94],[w0,w2,w4,w5,w51,w94],[w95,w0,w2,w4,w5,w51],[w68,w0,w2,w116,w4,w5,w51],[w68,w0,w2,w4,w5,w51,w65],[w68,w69,w0,w2,w4,w5,w51],[w68,w0,w2,w31,w4,w51]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_l_6_1 : LevelN true s30_T 6 s30_d_6_1 := levelStep_fast (nl := 143) (nx := s30_x_5) (decHints s30_P 424 [3414346653929802945,1882417855872376759,10218491247964672758,17676382386460735367,9672660186747135572,3681247077624215414,4104520227880725345,3038640893331204715,161050030848328252,8110637853063000043,2747582814248011383,7142452127190137362,3594004959936851809,1235717369629962288,811866970457649457,4766006057963369227,2180100336485937654,12710654700190478643,800263076993978129,8608755048950849968,16509635352850701944,4295388372572168631,154846675253539387,17393943782834726586,1226938769346598465,17777827084072059674,1324727653838631090,1765823858286461697,2288123353206233103,12686694098406438134,2030854133519660732,3534106554896945939,13020281805357644241,1306625809038971700,796316561298244086,7123956021596190]) s30_cfg s30_l_5 s30_n_5 rfl (by decide +kernel)
def s30_d_6_2 : List (List Nat) := [[w67,w68,w0,w2,w4,w51],[w146,w0,w2,w4,w5,w51],[w147,w0,w2,w4,w5,w51],[w147,w0,w2,w4,w51],[w0,w148,w2,w31,w4,w5,w51],[w0,w148,w2,w31,w4,w51],[w24,w0,w148,w2,w4,w51],[w81,w2,w4,w5,w51,w65],[w81,w2,w4,w5,w51],[w0,w2,w31,w4,w5,w51,w65],[w0,w2,w31,w4,w51,w65],[w24,w0,w2,w4,w51,w65],[w0,w2,w97,w4,w5,w65],[w98,w0,w2,w4,w5,w65],[w0,w2,w70,w4,w5,w51,w65],[w0,w2,w70,w4,w5,w51],[w0,w2,w4,w99,w5,w65],[w67,w0,w2,w4,w5,w65],[w0,w2,w4,w100,w5,w51,w65],[w0,w2,w4,w100,w5,w51]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_l_6_2 : LevelN true s30_T 6 s30_d_6_2 := levelStep_fast (nl := 143) (nx := s30_x_5) (decHints s30_P 479 [3895632372337541121,3394898354794344723,1585269407569466108,7341045694208554271,441933524807158438,1495501159782822672,13953548121225125386,5695473229884164628,4993177747182534923,2617138133492395870,4272865305246479458,3725381737103182907,13104170569719041083,4286084810706920163,3431918840277295163,6247922008286294782,3213923037131327,2164857417366992775,15345253897748763104,2777391597901755056,16482553623386256191,17717993587921958065,13742088142071943009,1675082047652681909,7063332307141768559,10073298431587396018,12948147504267441035,13110811787747974579,7618322240604714931,193704704175485538,17490468025770897451,11212686481998949264,7753838491283226658,10447164827416789599,12837151995084148587,7779108579818047225,11180053592646547099,2306427061354797986,277375351882014566,3887374624769414896,4210598062021194559,3118169554870272003,13407019969372434571,10035136773480446134,7723827038922683243,12770154073405854091,10029519743333310744,1]) s30_cfg s30_l_5 s30_n_5 rfl (by decide +kernel)
def s30_d_6_3 : List (List Nat) := [[w0,w2,w125,w4,w5,w51],[w0,w2,w4,w149,w5,w51],[w127,w0,w2,w31,w4,w5,w51],[w127,w0,w2,w31,w4,w51],[w127,w24,w0,w2,w4,w51],[w150,w2,w4,w5,w51],[w0,w71,w2,w4,w5,w51],[w0,w101,w2,w4,w5,w51],[w69,w0,w2,w31,w4,w5,w51],[w69,w0,w2,w31,w4,w51],[w24,w69,w0,w2,w4,w51],[w98,w69,w0,w2,w4,w5],[w67,w69,w0,w2,w4,w5],[w0,w2,w31,w4,w64,w5,w51],[w0,w2,w4,w64,w5,w51],[w121,w0,w2,w31,w4,w5,w51],[w0,w2,w31,w4,w5,w51,w84],[w0,w2,w4,w5,w51,w84],[w77,w0,w2,w4,w5,w51],[w78,w0,w2,w31,w4,w5,w51]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_l_6_3 : LevelN true s30_T 6 s30_d_6_3 := levelStep_fast (nl := 143) (nx := s30_x_5) (decHints s30_P 482 [2314850725616711680,2189378799671645152,3458896970618680671,878208603361763376,17380306904315661361,8017608782226964581,8498825533530980684,12914929772563641316,17742812685906326877,16407752589095811925,12818826154617632690,9764332547543532000,1919163097089534199,7520842489933201715,1733669386285714086,6997380179158245907,3681166774198646177,6578496772144308129,10312317034502731093,9653003053534942647,13093190408531340100,4301883618855597787,13527664354244017083,15545790081713667035,16410227346972746344,3167989617709529008,68311005783564768,6655437345479266091,8911070542025489228,15717345248029424159,1534350576208509886,13917022596746973537,8680737228513546946,1446800503169382543,14133178886206651727,7755818898335682802,3684563251788577387,2878156472839022834,2290347742722443793,10306118951125878668,1563069180623479037,8651815322004812396,1639610847681114247,6563458930647741199,19220266168940]) s30_cfg s30_l_5 s30_n_5 rfl (by decide +kernel)
def s30_d_6_4 : List (List Nat) := [[w0,w2,w31,w4,w99,w51],[w67,w0,w2,w31,w4,w51],[w0,w151,w2,w31,w4,w51],[w0,w2,w31,w4,w64,w51],[w121,w0,w2,w31,w4,w51],[w90,w0,w2,w31,w4,w51],[w0,w2,w102,w31,w4,w51],[w0,w2,w31,w4,w51,w84],[w77,w0,w2,w31,w4,w51],[w78,w0,w2,w31,w4,w51],[w2,w4,w152,w5,w51],[w0,w2,w4,w104,w5,w51],[w105,w0,w2,w4,w5,w51],[w98,w0,w2,w106,w4,w5,w51],[w0,w2,w106,w4,w5,w51],[w98,w0,w138,w2,w4,w5,w51],[w0,w2,w4,w107,w5,w51],[w0,w2,w4,w5,w108,w51],[w73,w0,w2,w4,w5,w51],[w0,w2,w109,w4,w5,w51]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_l_6_4 : LevelN true s30_T 6 s30_d_6_4 := levelStep_fast (nl := 143) (nx := s30_x_5) (decHints s30_P 592 [2262297214937251793,2392356105713057608,17393219594307637537,1476974748401611413,11958765797249261844,17731092893355077939,3143812927836143472,4836694565712082251,13923742344237764495,5416787045286613698,3414876494938199221,1103653897742915140,3616847032168739909,6103981267885601346,3613051508045923509,5016828858770628420,5642836490349472244,5425453631261618815,12788517882498925249,17731869381069848341,12775394192343896439,11462956214245396820,17730977076133099034,18131229707727122837,9175157677976063955,17614691264812251125,7353915390271712473,16858182134858326819,2239994470607163713,8026530606335127826,13066271276036855326,2465174730718551876,17415305402300166419,17704031767594893124,2164857514177685127,2164927914919752672,12643988616674146943,4334339138723145330,8611445580077054386,2536108653321222920,11628711047023231729,12322115123383283814,8336013894954856222,3682293469875988028,5401516578900550145,9763890951000893179,2747485985231141639,18113215996883046753,12643988676789203381,4033714407526440821,228429249506584203,1590059199810205744,17460309465007989346,7114176035324046133,8896993559184603151,1382994477999398423,50272863024]) s30_cfg s30_l_5 s30_n_5 rfl (by decide +kernel)
def s30_d_6_5 : List (List Nat) := [[w0,w2,w63,w4,w5,w51]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_l_6_5 : LevelN true s30_T 6 s30_d_6_5 := levelStep_fast (nl := 143) (nx := s30_x_5) (decHints s30_P 42 [17327714424340019375,8882776849928642714,17393520928262067729,530000320165]) s30_cfg s30_l_5 s30_n_5 rfl (by decide +kernel)
def s30_d_6 : List (List Nat) := ((s30_d_6_0 ++ (s30_d_6_1 ++ s30_d_6_2)) ++ (s30_d_6_3 ++ (s30_d_6_4 ++ s30_d_6_5)))
theorem s30_l_6 : LevelN true s30_T 6 s30_d_6 := (LevelN_append (LevelN_append s30_l_6_0 (LevelN_append s30_l_6_1 s30_l_6_2)) (LevelN_append s30_l_6_3 (LevelN_append s30_l_6_4 s30_l_6_5)))
def s30_x_6 := toC16 s30_d_6
set_option maxHeartbeats 0 in
theorem s30_n_6 : 101 = s30_d_6.length := by decide +kernel
def s30_d_7 : List (List Nat) := [[w8,w2,w4,w5,w51],[w0,w110,w2,w4,w5,w51],[w35,w0,w2,w4,w5,w51],[w0,w47,w2,w4,w5,w51],[w68,w0,w2,w4,w5,w51],[w0,w148,w2,w4,w5,w51],[w0,w2,w4,w5,w51,w65],[w127,w0,w2,w4,w5,w51],[w69,w0,w2,w4,w5,w51],[w0,w2,w31,w4,w5,w51],[w0,w2,w31,w4,w51],[w24,w0,w2,w4,w51],[w0,w2,w97,w4,w5,w51],[w98,w0,w2,w4,w5,w51],[w0,w2,w4,w99,w5,w51],[w67,w0,w2,w4,w5,w51]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_l_7 : LevelN true s30_T 7 s30_d_7 := levelStep_fast (nl := 101) (nx := s30_x_6) (decHints s30_P 971 [2049339159016470664,630980795981958343,15680719850689904876,6341556259771719056,5773087301647685639,216174989228920912,2499497986464222979,7413524202271465534,5581039142328820751,15429365482859232373,18095229570912576357,5790361395666933456,14230345428284662492,1067459742888231511,828938788657835535,12682330111973832711,3688641656139221760,848556422340608,16158407351915774735,3976510449194892594,8122874688835387678,2388698989416990705,15275153490369033206,53056945380073969,12755006731330882571,208013721374558992,17734665362112188223,577326007349081762,5693115108004661255,2661995716979924480,2518040144078970624,3147856997920326447,315604855466539,14631263675557661676,13188811269009885952,17080376871965651084,16334558803666077872,10055239398232621552,3416995381118613551,14801970467571038649,13488117654848975515,12835095354448774392,2585207406522916920,10732130894754279456,17662883606961397504,7722359424396561572,642621025735617387,13294661196056033067,3110340010928370354,3960831913096880751,16937679482872000992,4134226818174640,12686392810398609500,13528584457424994994,1437411079039484923,5425608569640397738,8468094789217965237,13063626280290792162,15061286014390567252,212482809043008549,16299339543827640879,5720118275883346705,3836842454157238974,14216549783802625843,13063617805684528319,17439625848288657236,3433139498541769248,3887274392834482991,15842289315150180834,2727877017895525813,16286136996419874590,8469596720121706449,2172802289215631147,17487659310884836733,8897813112822967109,2500108720933907366,3147494281202328250,12354910391454120482,896160690446200936,8500040953908044466,16293278763468894754,2172330801359444657,13166607122931105718,8049672110569821170,800181342637322539,2177221595426721969,101365634654998705,13411212476192153387,17736911541878079986,7502893501960626646,8122263036483545914,2445861381264119563,4053066020818980987,13621999904784245547,6967362269970370737,13236412655346972431,3908898249815864054,208057526073226782]) s30_cfg s30_l_6 s30_n_6 rfl (by decide +kernel)
def s30_x_7 := toC16 s30_d_7
theorem s30_n_7 : 16 = s30_d_7.length := rfl
def s30_d_8 : List (List Nat) := [[w0,w2,w4,w5,w51]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_l_8 : LevelN true s30_T 8 s30_d_8 := levelStep_fast (nl := 16) (nx := s30_x_7) (decHints s30_P 31 [10150025922414232296,2093503110350433331,14063933560391380274,59]) s30_cfg s30_l_7 s30_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_L : LowN true s30_R s30_T 9 := lowSearch s30_B s30_l_8 (by decide +kernel)

def s31_T : Nat := 18407618454937206644
def s31_R : List Nat := [0,1,2,3]
def s31_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s31_B : baseOK s31_T s31_R s31_E = true := by decide +kernel
def s31_Z : List SliceD := []
theorem s31_Z_ok : ∀ s ∈ s31_Z, SliceProp true s31_R s31_T s := fun _ h => by cases h
def s31_C : List (Nat × List (Nat × Nat × Nat)) := []
def s31_t : Tabs := (s31_C.map (mkCut true s31_Z),[],[],[2,4,5,8,9,11],[0,1,3,7])
set_option maxHeartbeats 0 in
theorem s31_tp : TabsP true s31_R s31_T s31_t := mkTabsP (cutsGood s31_Z_ok (by decide)) (by decide +kernel)
def s31_PM : List Nat := [4,16,32,256,512,2048]
def s31_QM : List Nat := [1,2,8,128]
def s31_C16 := toC16 s31_t.cuts
def s31_K16 := toC16 (s31_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s31_cfg : DagCfg true s31_R s31_T s31_E s31_t 0 0 15 6 4 16 1118481 16777215 s31_PM s31_QM s31_C16 s31_K16 := mkDagCfg s31_B s31_tp (by decide +kernel)
def s31_P : List (List Nat) := []
def s31_d_3 : List (List Nat) := [[w0,w2,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_l_3 : LevelN true s31_T 3 s31_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s31_P 0 []) s31_cfg (LevelN_nil true s31_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_L : LowN true s31_R s31_T 4 := lowSearch s31_B s31_l_3 (by decide +kernel)

def s32_T : Nat := 16127636353814945744
def s32_R : List Nat := [0,1,2,3]
def s32_E : List (Nat × Nat × Nat) := [(0,4,5),(1,5,7),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s32_B : baseOK s32_T s32_R s32_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s32_s_0 : SliceProp true s32_R s32_T (12297829382473034410,3,[2,1,3],false) := mkSlice (w := 1) s32_B s9_B s9_L (by decide +kernel)
def s32_Z : List SliceD := [(12297829382473034410,3,[2,1,3],false)]
theorem s32_Z_ok : ∀ s ∈ s32_Z, SliceProp true s32_R s32_T s := by
  intro s hs
  unfold s32_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_0
  exact absurd hs (by simp)
def s32_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s32_t : Tabs := (s32_C.map (mkCut true s32_Z),[],[],[4,7,8,9],[0,1,2,5])
set_option maxHeartbeats 0 in
theorem s32_tp : TabsP true s32_R s32_T s32_t := mkTabsP (cutsGood s32_Z_ok (by decide +kernel)) (by decide +kernel)
def s32_PM : List Nat := [16,128,256,512]
def s32_QM : List Nat := [1,2,4,32]
def s32_C16 := toC16 s32_t.cuts
def s32_K16 := toC16 (s32_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s32_cfg : DagCfg true s32_R s32_T s32_E s32_t 1 1 15 4 4 16 4369 65535 s32_PM s32_QM s32_C16 s32_K16 := mkDagCfg s32_B s32_tp (by decide +kernel)
def s32_P : List (List Nat) := [[0]]
def s32_d_3 : List (List Nat) := [[w0,w2,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_l_3 : LevelN true s32_T 3 s32_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s32_P 1 [0]) s32_cfg (LevelN_nil true s32_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_L : LowN true s32_R s32_T 4 := lowSearch s32_B s32_l_3 (by decide +kernel)

def s33_T : Nat := 3699151111229670998
def s33_R : List Nat := [0,1,2,3,4]
def s33_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,4,12),(4,8,24)]
set_option maxHeartbeats 0 in
theorem s33_B : baseOK s33_T s33_R s33_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s33_s_0 : SliceProp true s33_R s33_T (361700864190383365,4,[3,4,1],false) := mkSlice (w := 0) s33_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_1 : SliceProp true s33_R s33_T (1080880403494997760,4,[1,0,4],false) := mkSlice (w := 8) s33_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_2 : SliceProp true s33_R s33_T (71776119077928960,4,[0,1,2],false) := mkSlice (w := 16) s33_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_3 : SliceProp true s33_R s33_T (3689348814741910323,6,[2,3,0,4],false) := mkSlice (w := 0) s33_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_4 : SliceProp true s33_R s33_T (18374966859414961920,6,[1,2,0,4],false) := mkSlice (w := 8) s33_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_5 : SliceProp true s33_R s33_T (281470681808895,6,[3,2,0,1],false) := mkSlice (w := 0) s33_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_6 : SliceProp true s33_R s33_T (6148914691236517205,7,[3,4,2,1],false) := mkSlice (w := 0) s33_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_7 : SliceProp true s33_R s33_T (18446462603027742720,6,[1,0,2,3],false) := mkSlice (w := 16) s33_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_8 : SliceProp true s33_R s33_T (17361641481138401520,4,[4,1,3,0],true) := mkSlice (w := 4) s33_B s32_B s32_L (by decide +kernel)
def s33_Z : List SliceD := [(361700864190383365,4,[3,4,1],false),(1080880403494997760,4,[1,0,4],false),(71776119077928960,4,[0,1,2],false),(3689348814741910323,6,[2,3,0,4],false),(18374966859414961920,6,[1,2,0,4],false),(281470681808895,6,[3,2,0,1],false),(6148914691236517205,7,[3,4,2,1],false),(18446462603027742720,6,[1,0,2,3],false),(17361641481138401520,4,[4,1,3,0],true)]
theorem s33_Z_ok : ∀ s ∈ s33_Z, SliceProp true s33_R s33_T s := by
  intro s hs
  unfold s33_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_8
  exact absurd hs (by simp)
def s33_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,0,1)]),(1,[]),(2,[(1,1,2)]),(3,[(0,1,3),(2,0,1)]),(4,[]),(5,[(0,0,1),(1,4,2)]),(3,[]),(6,[(2,0,3),(1,2,3)]),(6,[(1,2,3),(0,0,2)]),(3,[(2,0,1)]),(6,[(1,2,3),(0,0,1)]),(6,[(0,0,1)]),(5,[(1,1,3)]),(3,[(0,1,3)]),(5,[]),(2,[]),(7,[(1,0,2)]),(3,[(2,1,3)]),(7,[]),(6,[(2,0,1),(1,2,3)]),(6,[(2,0,1)]),(8,[]),(6,[]),(6,[(2,0,3),(1,4,2)]),(0,[]),(6,[(0,0,2),(0,0,1)]),(5,[(0,0,1)]),(6,[(1,2,3)]),(6,[(2,2,3)]),(7,[(3,0,2)]),(6,[(2,0,3)]),(6,[(0,0,2)]),(6,[(2,0,2)])]
def s33_t : Tabs := (s33_C.map (mkCut true s33_Z),[],[[]],[1,2,4,6,9,10,17,18,22,24,28,29],[0,3,5,8,11,12,13,14,16,21,23,26,30,31])
set_option maxHeartbeats 0 in
theorem s33_tp : TabsP true s33_R s33_T s33_t := mkTabsP (cutsGood s33_Z_ok (by decide +kernel)) (by decide +kernel)
def s33_PM : List Nat := [2,4,16,64,512,1024,131072,262144,4194304,16777216,268435456,536870912]
def s33_QM : List Nat := [1,8,32,256,2048,4096,8192,16384,65536,2097152,8388608,67108864,1073741824,2147483648]
def s33_C16 := toC16 s33_t.cuts
def s33_K16 := toC16 (s33_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s33_cfg : DagCfg true s33_R s33_T s33_E s33_t 33 33 16383 12 14 16384 (ofL [72061992352890881,4503874522055680,17180917824]) (ofL [1152921504606846975,1152921504606846975,281474976710655]) s33_PM s33_QM s33_C16 s33_K16 := mkDagCfg s33_B s33_tp (by decide +kernel)
def s33_P : List (List Nat) := [[1,4,6,2,14,18,22,0,15,25,12,10,11,13,5,16],[26,33,20,27,34,24,35,17,21,36,28,19,37,38,31,7],[30,39,42,32,3,8,9,23,29,40,41]]
def s33_d_4 : List (List Nat) := [[w2,w20,w1,w99]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_l_4 : LevelN true s33_T 4 s33_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s33_P 10 [220976054391]) s33_cfg (LevelN_nil true s33_T 3) rfl rfl (by decide +kernel)
def s33_x_4 := toC16 s33_d_4
theorem s33_n_4 : 1 = s33_d_4.length := rfl
def s33_d_5 : List (List Nat) := [[w2,w20,w1,w5,w51],[w0,w2,w31,w1,w99],[w0,w2,w4,w153,w1,w99],[w2,w4,w20,w99]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_l_5 : LevelN true s33_T 5 s33_d_5 := levelStep_fast (nl := 1) (nx := s33_x_4) (decHints s33_P 52 [12713669113989423223,3475019913272700934,16407148904785641731,8607425004503252481]) s33_cfg s33_l_4 s33_n_4 rfl (by decide +kernel)
def s33_x_5 := toC16 s33_d_5
theorem s33_n_5 : 4 = s33_d_5.length := rfl
def s33_d_6 : List (List Nat) := [[w68,w0,w4,w1,w5,w51],[w0,w2,w31,w1,w5,w51],[w25,w0,w2,w1,w5,w51],[w0,w2,w4,w153,w1,w5,w51],[w0,w2,w4,w1,w99,w5],[w67,w0,w2,w4,w1,w5],[w0,w2,w4,w154,w5,w51],[w2,w4,w20,w5,w51],[w0,w2,w4,w64,w5,w51],[w0,w2,w31,w4,w99]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_l_6 : LevelN true s33_T 6 s33_d_6 := levelStep_fast (nl := 4) (nx := s33_x_5) (decHints s33_P 277 [343173113943425072,12393923848364368432,230492959580096176,3458935144566685884,2162572255212740610,86134649999332147,13405838450310036403,12910415711962860288,11817615846693088002,13020082517628205898,12685562236812088076,14645156988322296007,13602800988669939712,2382970452173787661,13454222440546714964,4025659185117126778,7689384054460777399,2450541043744014507,16936068004968682816,699149317419144672,22605963649243904,1456]) s33_cfg s33_l_5 s33_n_5 rfl (by decide +kernel)
def s33_x_6 := toC16 s33_d_6
theorem s33_n_6 : 10 = s33_d_6.length := rfl
def s33_d_7 : List (List Nat) := [[w0,w2,w4,w1,w5,w51],[w35,w0,w2,w4,w5,w51],[w68,w0,w2,w4,w5,w51],[w0,w2,w31,w4,w5,w51],[w25,w0,w2,w4,w5,w51],[w0,w2,w4,w99,w5],[w67,w0,w2,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_l_7 : LevelN true s33_T 7 s33_d_7 := levelStep_fast (nl := 10) (nx := s33_x_6) (decHints s33_P 347 [6969513986988114402,12682339654143019915,2315417430315544760,43630969175042862,642788448914836400,5356105191828336897,70656816967254474,282574519927392,16211551413103559940,16180905842390334324,2776528305051798981,4837464169400238113,1174414765997642579,2395394598428182574,10649111066744840526,16168029229051568188,1134942683787701779,3700584572893470210,1442564770397020507,6930503014416572478,16222106595820077056,13315653181926277377,12684444983409641674,3319179534873460747,3320248443137298912,4747108743175219995,1520498228344635710,3171063035908333179,6164683]) s33_cfg s33_l_6 s33_n_6 rfl (by decide +kernel)
def s33_x_7 := toC16 s33_d_7
theorem s33_n_7 : 7 = s33_d_7.length := rfl
def s33_d_8 : List (List Nat) := [[w0,w2,w4,w5,w51]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_l_8 : LevelN true s33_T 8 s33_d_8 := levelStep_fast (nl := 7) (nx := s33_x_7) (decHints s33_P 28 [5961394994725727718,1352282015668497218,5829]) s33_cfg s33_l_7 s33_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_L : LowN true s33_R s33_T 9 := lowSearch s33_B s33_l_8 (by decide +kernel)

def s34_T : Nat := 1229766673206149702
def s34_R : List Nat := [0,1,2,3,4]
def s34_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,2,10),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s34_B : baseOK s34_T s34_R s34_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s34_s_0 : SliceProp true s34_R s34_T (1095216660735,4,[2,0,1],false) := mkSlice (w := 0) s34_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_1 : SliceProp true s34_R s34_T (16557098929935,4,[3,1,0],false) := mkSlice (w := 0) s34_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_2 : SliceProp true s34_R s34_T (5787213827046133840,4,[3,1,4],false) := mkSlice (w := 4) s34_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_3 : SliceProp true s34_R s34_T (3674993371882992384,4,[2,0,4],false) := mkSlice (w := 8) s34_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_4 : SliceProp true s34_R s34_T (14355442858917939,4,[2,0,4],false) := mkSlice (w := 0) s34_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_5 : SliceProp true s34_R s34_T (67555025218437360,4,[0,1,4],false) := mkSlice (w := 4) s34_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_6 : SliceProp true s34_R s34_T (1080880403494997760,4,[1,0,4],false) := mkSlice (w := 8) s34_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_7 : SliceProp true s34_R s34_T (361700864190383365,4,[3,1,4],false) := mkSlice (w := 0) s34_B s3_B s3_L (by decide +kernel)
def s34_Z : List SliceD := [(1095216660735,4,[2,0,1],false),(16557098929935,4,[3,1,0],false),(5787213827046133840,4,[3,1,4],false),(3674993371882992384,4,[2,0,4],false),(14355442858917939,4,[2,0,4],false),(67555025218437360,4,[0,1,4],false),(1080880403494997760,4,[1,0,4],false),(361700864190383365,4,[3,1,4],false)]
theorem s34_Z_ok : ∀ s ∈ s34_Z, SliceProp true s34_R s34_T s := by
  intro s hs
  unfold s34_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_7
  exact absurd hs (by simp)
def s34_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,0,1)]),(1,[(0,0,1)]),(2,[]),(3,[]),(2,[(0,0,1)]),(4,[(0,0,1)]),(5,[]),(6,[]),(3,[(3,0,1)]),(4,[]),(1,[]),(2,[(0,0,1),(1,3,2)]),(0,[]),(2,[(3,0,1)]),(4,[(1,0,2)]),(3,[(2,0,2)]),(2,[(1,0,2)]),(2,[(2,0,2)]),(7,[(2,0,2)]),(7,[])]
def s34_t : Tabs := (s34_C.map (mkCut true s34_Z),[],[[],[0,2]],[1,2,6,9,16,28],[0,3,4,5,7,8,10,11,12,13,14,17,18,21,22,25,26,29,30])
set_option maxHeartbeats 0 in
theorem s34_tp : TabsP true s34_R s34_T s34_t := mkTabsP (cutsGood s34_Z_ok (by decide +kernel)) (by decide +kernel)
def s34_PM : List Nat := [2,4,64,512,65536,268435456]
def s34_QM : List Nat := [1,8,16,32,128,256,1024,2048,4096,8192,16384,131072,262144,2097152,4194304,33554432,67108864,536870912,1073741824]
def s34_C16 := toC16 s34_t.cuts
def s34_K16 := toC16 (s34_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s34_cfg : DagCfg true s34_R s34_T s34_E s34_t 20 20 524287 6 19 524288 (ofL [144115462954287105,34359803904]) (ofL [1152921504606846975,18014398509481983]) s34_PM s34_QM s34_C16 s34_K16 := mkDagCfg s34_B s34_tp (by decide +kernel)
def s34_P : List (List Nat) := [[2,9,10,3,7,5,6,12,1,4,13,26,20,23,21,27],[30,22,24,35,29,33,15,0,28,37,42,31,19,8,25,11],[39,32,16,17,34,44,14,18,49,48,53]]
def s34_d_3 : List (List Nat) := [[w155,w156,w51],[w0,w155,w114],[w0,w155,w157],[w0,w2,w158],[w0,w2,w159,w158],[w0,w2,w160,w56],[w0,w2,w51,w161],[w50,w162,w0,w51],[w163,w0,w2,w51]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_l_3 : LevelN true s34_T 3 s34_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s34_P 2 [2251]) s34_cfg (LevelN_nil true s34_T 2) rfl rfl (by decide +kernel)
def s34_x_3 := toC16 s34_d_3
theorem s34_n_3 : 9 = s34_d_3.length := rfl
def s34_d_4 : List (List Nat) := [[w6,w4,w5,w58,w65],[w26,w2,w156,w51],[w0,w164,w155,w51],[w26,w0,w2,w114],[w0,w2,w159,w51],[w0,w165,w5,w51,w65],[w0,w2,w4,w51,w166],[w167,w0,w2,w4,w51],[w50,w0,w2,w51,w56],[w0,w2,w4,w160,w58],[w162,w0,w2,w5,w51],[w0,w2,w51,w160,w168],[w169,w0,w2,w51],[w50,w57,w0,w4,w51]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_l_4 : LevelN true s34_T 4 s34_d_4 := levelStep_fast (nl := 9) (nx := s34_x_3) (decHints s34_P 57 [10789702669323426096,9608069527389713817,10774910261599122822,809542685415734100,940786889035]) s34_cfg s34_l_3 s34_n_3 rfl (by decide +kernel)
def s34_x_4 := toC16 s34_d_4
theorem s34_n_4 : 14 = s34_d_4.length := rfl
def s34_d_5 : List (List Nat) := [[w0,w6,w4,w5,w51,w65],[w0,w2,w4,w5,w51,w170],[w171,w0,w2,w4,w5,w51],[w0,w2,w155,w5,w51],[w0,w155,w5,w51],[w0,w2,w4,w114],[w26,w0,w47,w2,w51],[w0,w172,w2,w4,w51],[w0,w2,w4,w51,w160],[w50,w13,w0,w2,w51],[w50,w0,w2,w4,w51,w58],[w50,w0,w2,w51,w55],[w173,w0,w2,w5,w51],[w0,w2,w4,w5,w58,w65],[w57,w0,w2,w4,w5,w51],[w0,w2,w4,w51,w58,w174],[w0,w175,w2,w4,w51]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_l_5 : LevelN true s34_T 5 s34_d_5 := levelStep_fast (nl := 14) (nx := s34_x_4) (decHints s34_P 202 [16154695747868033459,2617121710315976023,1721030660444643358,1678845165162379294,6159609911728040062,4276525099493198676,11946433397606023909,13813747395186107409,1243209499140688761,14214762938207857764,12299630447130237794,14297374400718326372,13502883203196650571,12327198816979788475,2191215492696131527,2077059988590967]) s34_cfg s34_l_4 s34_n_4 rfl (by decide +kernel)
def s34_x_5 := toC16 s34_d_5
theorem s34_n_5 : 17 = s34_d_5.length := rfl
def s34_d_6 : List (List Nat) := [[w0,w2,w6,w4,w5,w51],[w26,w0,w2,w5,w51],[w50,w0,w2,w4,w51],[w0,w2,w4,w28,w51],[w35,w0,w2,w5,w51],[w0,w2,w4,w5,w51,w58],[w0,w2,w4,w51,w176],[w98,w0,w2,w5,w51]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_l_6 : LevelN true s34_T 6 s34_d_6 := levelStep_fast (nl := 17) (nx := s34_x_5) (decHints s34_P 252 [1058349279687479296,1360122392393879886,3584907856615510814,16211598427277704705,12760916921009524751,8402342810985676308,19211510180051547,1373933320844447235,4450087514715390739,4476878407050732032,16222001115226443792,8215131273273872697,144125913600273243,1662825730572943904,3666752660783173635,1382942718102279982,4804742301815089,2026062255302508578,5134668755322014640,516638]) s34_cfg s34_l_5 s34_n_5 rfl (by decide +kernel)
def s34_x_6 := toC16 s34_d_6
theorem s34_n_6 : 8 = s34_d_6.length := rfl
def s34_d_7 : List (List Nat) := [[w0,w2,w4,w5,w51]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_l_7 : LevelN true s34_T 7 s34_d_7 := levelStep_fast (nl := 8) (nx := s34_x_6) (decHints s34_P 52 [12898409389337149872,2309221946891878658,1304549753095827835,1203323440447103024,907]) s34_cfg s34_l_6 s34_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_L : LowN true s34_R s34_T 8 := lowSearch s34_B s34_l_7 (by decide +kernel)

def s35_T : Nat := 6567666422076738
def s35_R : List Nat := [0,1,2,3,4]
def s35_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s35_B : baseOK s35_T s35_R s35_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s35_s_0 : SliceProp true s35_R s35_T (23925738098196565,4,[1,2,4],false) := mkSlice (w := 0) s35_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_1 : SliceProp true s35_R s35_T (3472328296227680304,4,[0,3,4],false) := mkSlice (w := 4) s35_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_2 : SliceProp true s35_R s35_T (4919131752989213764,4,[4,2,3],false) := mkSlice (w := 2) s35_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_3 : SliceProp true s35_R s35_T (57421771435671756,4,[0,2,4],false) := mkSlice (w := 2) s35_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_4 : SliceProp true s35_R s35_T (5787213827046133840,4,[4,1,3],false) := mkSlice (w := 4) s35_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_5 : SliceProp true s35_R s35_T (3689348814741910323,6,[2,0,3,4],false) := mkSlice (w := 0) s35_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_6 : SliceProp true s35_R s35_T (56294136361779,4,[2,0,3],false) := mkSlice (w := 0) s35_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_7 : SliceProp true s35_R s35_T (4222189076152335,3,[1,0,4],false) := mkSlice (w := 0) s35_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_8 : SliceProp true s35_R s35_T (1085102592571150095,6,[1,0,3,4],false) := mkSlice (w := 0) s35_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_9 : SliceProp true s35_R s35_T (16557098929935,4,[1,0,3],false) := mkSlice (w := 0) s35_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_10 : SliceProp true s35_R s35_T (868082074056920076,4,[0,3,4],false) := mkSlice (w := 2) s35_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_11 : SliceProp true s35_R s35_T (217020518514230019,4,[3,0,4],false) := mkSlice (w := 0) s35_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_12 : SliceProp true s35_R s35_T (67555025218437360,4,[0,1,4],false) := mkSlice (w := 4) s35_B s2_B s2_L (by decide +kernel)
def s35_Z : List SliceD := [(23925738098196565,4,[1,2,4],false),(3472328296227680304,4,[0,3,4],false),(4919131752989213764,4,[4,2,3],false),(57421771435671756,4,[0,2,4],false),(5787213827046133840,4,[4,1,3],false),(3689348814741910323,6,[2,0,3,4],false),(56294136361779,4,[2,0,3],false),(4222189076152335,3,[1,0,4],false),(1085102592571150095,6,[1,0,3,4],false),(16557098929935,4,[1,0,3],false),(868082074056920076,4,[0,3,4],false),(217020518514230019,4,[3,0,4],false),(67555025218437360,4,[0,1,4],false)]
theorem s35_Z_ok : ∀ s ∈ s35_Z, SliceProp true s35_R s35_T s := by
  intro s hs
  unfold s35_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_12
  exact absurd hs (by simp)
def s35_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[(1,0,1),(1,0,2)]),(2,[(1,1,2)]),(3,[]),(4,[]),(5,[]),(4,[(1,1,2)]),(6,[(1,0,2)]),(1,[]),(5,[(1,0,2)]),(7,[]),(8,[]),(2,[]),(5,[(1,1,2),(1,1,3)]),(8,[(1,1,2),(1,1,3)]),(6,[]),(5,[(1,1,2),(1,0,2)]),(5,[(1,0,2),(1,1,3)]),(8,[(3,1,3),(1,1,3)]),(9,[]),(4,[(2,1,2)]),(8,[(2,0,2),(1,1,3)]),(5,[(1,1,3)]),(8,[(3,1,3)]),(8,[(1,0,2)]),(8,[(1,2,3)]),(8,[(3,2,3)]),(10,[]),(8,[(2,0,2)]),(5,[(1,1,2)]),(8,[(1,1,2)]),(8,[(1,1,3)]),(11,[]),(12,[])]
def s35_t : Tabs := (s35_C.map (mkCut true s35_Z),[],[[],[1]],[1,6,8,10,12,14,16,17,18,20],[0,2,3,4,5,7,9,11,13,15,19,21,22,24,25,26,28,30])
set_option maxHeartbeats 0 in
theorem s35_tp : TabsP true s35_R s35_T s35_t := mkTabsP (cutsGood s35_Z_ok (by decide +kernel)) (by decide +kernel)
def s35_PM : List Nat := [2,64,256,1024,4096,16384,65536,131072,262144,1048576]
def s35_QM : List Nat := [1,4,8,16,32,128,512,2048,8192,32768,524288,2097152,4194304,16777216,33554432,67108864,268435456,1073741824]
def s35_C16 := toC16 s35_t.cuts
def s35_K16 := toC16 (s35_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s35_cfg : DagCfg true s35_R s35_T s35_E s35_t 34 34 262143 10 18 262144 (ofL [18014467229220865,281476050456576,4398063288384]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975]) s35_PM s35_QM s35_C16 s35_K16 := mkDagCfg s35_B s35_tp (by decide +kernel)
def s35_P : List (List Nat) := [[0,3,4,8,5,11,15,7,9,2,12,10,6,17,19,21],[22,35,36,34,44,23,25,46,55,57,39,43,45,51,56,33],[37,13,38,48,49,50,58,26,28,31,1,14,73,47,52,53],[54,24,59,60,64,67,40,41,42,75,18,20,61,62,63,93],[29,70,71,74,65,16,94,27,30,66,72,77,76,78,82,84],[85,90,100,106,107,113,120,122,126,127,134,135,68,69,141,144],[145,32,79,80,81,151,86,155,156,89,159,88,92,83,163,95],[96,97,98,152,158,167,99,101,153]]
def s35_d_4 : List (List Nat) := [[w177,w2,w4,w178,w58],[w179,w14,w32,w58],[w177,w180,w2,w4,w58],[w0,w14,w32,w51,w181]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s35_l_4 : LevelN true s35_T 4 s35_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s35_P 2 [0]) s35_cfg (LevelN_nil true s35_T 3) rfl rfl (by decide +kernel)
def s35_x_4 := toC16 s35_d_4
theorem s35_n_4 : 4 = s35_d_4.length := rfl
def s35_d_5_0 : List (List Nat) := [[w2,w28,w32,w51,w58],[w177,w2,w4,w28,w51,w58],[w2,w28,w32,w58],[w177,w2,w4,w28,w58],[w180,w2,w4,w5,w51,w174],[w177,w0,w2,w4,w51,w174],[w2,w4,w5,w182,w51,w58],[w2,w4,w5,w182,w58],[w0,w183,w32,w51],[w2,w4,w5,w178,w58],[w179,w2,w5,w32,w58],[w179,w2,w4,w5,w58,w174],[w177,w179,w2,w4,w5,w58],[w0,w14,w32,w51,w58],[w180,w2,w4,w5,w51,w58],[w177,w0,w2,w4,w51,w176],[w180,w2,w4,w5,w58,w176],[w180,w2,w4,w5,w58],[w177,w0,w2,w4,w58,w176],[w0,w14,w32,w58]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s35_l_5_0 : LevelN true s35_T 5 s35_d_5_0 := levelStep_fast (nl := 4) (nx := s35_x_4) (decHints s35_P 91 [16158388873718647292,2172389372169297443,135545612767601305,10018026481725596030,10016007770407474144,1952612707264590304,8894050987030983470,135589477933254576]) s35_cfg s35_l_4 s35_n_4 rfl (by decide +kernel)
def s35_d_5_1 : List (List Nat) := [[w180,w2,w4,w5,w58,w174],[w177,w0,w2,w4,w58,w174],[w184,w177,w2,w4,w5,w58],[w179,w0,w14,w32,w51],[w179,w0,w14,w32],[w0,w14,w32,w51,w176],[w185,w0,w14,w32,w51],[w0,w186,w14,w32,w51],[w0,w187,w14,w32,w51],[w188,w0,w14,w32,w51],[w0,w14,w32,w51]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s35_l_5_1 : LevelN true s35_T 5 s35_d_5_1 := levelStep_fast (nl := 4) (nx := s35_x_4) (decHints s35_P 134 [10455395743819302832,16789537547672564507,2169361251128435121,12790646339073381856,9302218020297060576,10379514079756727095,13098457319614257552,9734417965756049520,799117973349339320,9790911453162703752,506651016]) s35_cfg s35_l_4 s35_n_4 rfl (by decide +kernel)
def s35_d_5 : List (List Nat) := (s35_d_5_0 ++ s35_d_5_1)
theorem s35_l_5 : LevelN true s35_T 5 s35_d_5 := (LevelN_append s35_l_5_0 s35_l_5_1)
def s35_x_5 := toC16 s35_d_5
theorem s35_n_5 : 31 = s35_d_5.length := rfl
def s35_d_6_0 : List (List Nat) := [[w189,w0,w2,w5,w51],[w171,w0,w2,w4,w5,w51],[w0,w2,w4,w5,w51,w56],[w0,w2,w4,w5,w56],[w0,w2,w190,w4,w5],[w0,w2,w43,w5,w51],[w0,w2,w4,w5,w51,w191],[w0,w2,w4,w5,w191],[w192,w0,w2,w4,w5],[w2,w4,w5,w28,w51,w58],[w2,w4,w5,w28,w58],[w0,w2,w28,w32,w51],[w0,w2,w4,w5,w51,w174],[w0,w2,w4,w5,w51,w193],[w0,w2,w4,w5,w193],[w0,w2,w4,w5,w194],[w29,w2,w4,w5,w51,w58],[w29,w2,w4,w5,w58],[w0,w2,w195,w5,w51],[w0,w2,w4,w5,w51,w196]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s35_l_6_0 : LevelN true s35_T 6 s35_d_6_0 := levelStep_fast (nl := 31) (nx := s35_x_5) (decHints s35_P 404 [1432811062381384163,16236379635225739454,3458852826405280419,239625240581510174,4468101911614128414,135422457254117859,2165071565384835454,1519364626252369937,1446849643970171363,1288238483639493137,2166761398222446654,1288132924329038816,7829156147369739006,4468148214885298218,509189775535026433,14258586678726895296,963215823337057446,1226718550834553042,556388068611854608,17411181284005253422,135703945598534048,3833970744010767360,11096870586688712704,239625236286543002,4468100812102500638,6926501171974675098,4470237643730199008,12222782378401989090,14829791799263764489,2171826399940051426,1432177743627162080,16221457133271588190,3833989435709537795,1505]) s35_cfg s35_l_5 s35_n_5 rfl (by decide +kernel)
def s35_d_6_1 : List (List Nat) := [[w30,w0,w2,w32,w51],[w179,w0,w2,w4,w5],[w179,w0,w2,w4,w5,w58],[w179,w2,w4,w5,w58],[w0,w2,w5,w32,w51,w58],[w50,w0,w4,w5,w51,w58],[w0,w2,w4,w5,w51,w58,w176],[w0,w2,w4,w5,w58,w176],[w185,w0,w2,w4,w5,w58],[w0,w2,w4,w5,w51,w58,w174],[w177,w0,w2,w4,w5,w51,w58],[w177,w0,w2,w4,w5,w51],[w0,w2,w5,w32,w58],[w50,w0,w4,w5,w58],[w0,w2,w4,w5,w58,w174],[w177,w0,w2,w4,w5,w58],[w0,w2,w4,w5,w51,w58],[w0,w2,w4,w5,w58],[w0,w2,w4,w5,w178,w51],[w179,w0,w2,w5,w32,w51]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s35_l_6_1 : LevelN true s35_T 6 s35_d_6_1 := levelStep_fast (nl := 31) (nx := s35_x_5) (decHints s35_P 484 [423659292933885969,2853435397040890238,13371954615846559774,16149943931891621410,3346702418104121715,11684340771246704162,15686611973073005984,14628184376311874495,3245248819463490304,16149934757570489088,12727175996581613585,8099510629960133474,219322566358136320,11247331077305467166,3218998436967809040,2644258397053594368,4503672742727937,5413998251222261872,12721573907258621446,278298148819370255,13056872177758900475,13249762100004126991,2441035699095043591,16293462703357897502,12727272788720295425,5421778277170853298,6701854186871762959,12847362992176300076,271307634004459556,15801761423808867078,987098430830920416,1482450821700413278,80505499730182164,10571039170459991553,72407246826244395,6003299683074575456,504685732871276291,8349712407068770584,2348511760896032923,1974752]) s35_cfg s35_l_5 s35_n_5 rfl (by decide +kernel)
def s35_d_6_2 : List (List Nat) := [[w179,w0,w2,w4,w5,w176],[w179,w0,w2,w4,w5,w178],[w179,w0,w2,w5,w32],[w50,w179,w0,w4,w5],[w0,w2,w14,w32,w51],[w188,w0,w2,w4,w5,w51],[w0,w5,w14,w32,w51],[w0,w14,w32,w51],[w50,w0,w5,w32,w51],[w25,w0,w4,w14,w51],[w0,w2,w5,w32,w51,w176],[w185,w0,w2,w5,w32,w51],[w0,w2,w5,w197,w32,w51],[w188,w0,w4,w5,w14,w51],[w0,w2,w5,w32,w51],[w50,w24,w0,w5,w51],[w50,w0,w4,w5,w51,w176],[w0,w2,w154,w5,w51],[w0,w2,w4,w5,w51,w198],[w2,w4,w5,w199,w51]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s35_l_6_2 : LevelN true s35_T 6 s35_d_6_2 := levelStep_fast (nl := 31) (nx := s35_x_5) (decHints s35_P 493 [3075968962767360262,8710084827864826539,11170900334894647673,711007861849168240,16149470658628280508,465683169266792049,10583890236369535230,9836293252025692208,9620120368962439297,16231159982125356312,1918833900347675745,9835302901143560545,1788229755898089752,653306767541985665,1134039612139772675,3751237970071328785,78224329890347791,1288906985604776209,16221408274886615297,72586588816752129,1995402601553531198,77497224622708497,1157798066703636510,8149013666298925312,4679436971987182091,8120846996959926323,807000898495000119,2022021786645173313,77097828727264015,6478600792667193617,3539280518173548885,1432177794640363704,806339032221226078,1288063033214963987,6262277170052272385,1446005133155383377,1519139369530888468,567858956922259966,62]) s35_cfg s35_l_5 s35_n_5 rfl (by decide +kernel)
def s35_d_6_3 : List (List Nat) := [[w200,w2,w4,w5,w51],[w0,w2,w5,w201,w51],[w0,w2,w4,w5,w51,w176,w174],[w180,w0,w2,w4,w5,w51,w176],[w180,w0,w2,w4,w5,w51],[w0,w2,w202,w5,w51],[w0,w2,w4,w5,w51,w176],[w0,w203,w2,w4,w5,w51]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s35_l_6_3 : LevelN true s35_T 6 s35_d_6_3 := levelStep_fast (nl := 31) (nx := s35_x_5) (decHints s35_P 127 [3450106967335240161,1251404202926743072,1288201549849501205,3837370381015435968,13970183705009848659,135422457222660808,135422660965163326,1239955619878015294,1244808655292952945,16146213977697104724,3]) s35_cfg s35_l_5 s35_n_5 rfl (by decide +kernel)
def s35_d_6 : List (List Nat) := ((s35_d_6_0 ++ s35_d_6_1) ++ (s35_d_6_2 ++ s35_d_6_3))
theorem s35_l_6 : LevelN true s35_T 6 s35_d_6 := (LevelN_append (LevelN_append s35_l_6_0 s35_l_6_1) (LevelN_append s35_l_6_2 s35_l_6_3))
def s35_x_6 := toC16 s35_d_6
set_option maxHeartbeats 0 in
theorem s35_n_6 : 68 = s35_d_6.length := by decide +kernel
def s35_d_7_0 : List (List Nat) := [[w0,w2,w6,w4,w5,w51],[w13,w0,w2,w4,w5,w51],[w27,w0,w2,w4,w5,w51],[w0,w2,w4,w5,w28,w51],[w29,w0,w2,w4,w5,w51],[w30,w0,w2,w4,w5,w51],[w204,w0,w2,w4,w5,w51],[w0,w2,w4,w5,w51,w58],[w0,w2,w4,w5,w58],[w60,w0,w2,w4,w5,w51],[w179,w0,w2,w4,w5,w51],[w179,w0,w2,w4,w5],[w0,w2,w4,w1,w5,w51],[w0,w2,w4,w5,w14,w51],[w0,w2,w5,w32,w51],[w50,w0,w4,w5,w51],[w25,w0,w2,w4,w5,w51],[w0,w2,w4,w5,w51,w65],[w205,w0,w2,w4,w5,w51],[w0,w2,w4,w99,w5,w51]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s35_l_7_0 : LevelN true s35_T 7 s35_d_7_0 := levelStep_fast (nl := 68) (nx := s35_x_6) (decHints s35_P 1124 [11537679099512492516,16434448765873859082,7932273476265922836,1423405101148213526,5788252524951983390,2163354762803863568,16164914764892373494,5788566104210349655,10516205575775313998,5900273175057678817,16275272250834112021,3450106971628314113,1158234417838235168,17429101033765921024,72517123881115984,1517454753905250624,5778206287143371265,1157425297762356992,16230991843231052256,3264552277498987521,1237928118428229772,2441000115280871680,16145863851978592545,1243276140631679505,4409328686921265649,16240280754726457825,17717510583116439041,12829381042547188161,288512968323359008,6917861084531524357,8349706839992819931,723441275771947385,27022336511181314,2278999677941277638,7684749181971365229,16281563519800074660,2682776401029033056,6917827600885896115,1125073946797998607,698060150024052233,11574855493452283948,2352491280557522719,210594684798422543,72343595946803503,85006563953280260,2172427160316240112,2162258052192510944,2698906808800907110,73886147927171875,7189502033488448030,7436280856176885995,13452764504311625328,1107887890800731907,7684954053394460680,2351054957094548006,17745020403226632224,4901376181249638401,2513291533031392321,1460648785548812769,1231292584154191844,3477926889513686575,11575061390492243664,1577408052116892170,17379691421849895236,15234887338717012257,1670572773737776182,217809962445312385,17402224644786732034,11741220647218982689,1449901060257224728,3422247271439463711,9007480857496133197,3448686334676263085,1231195870865405470,2170505295813415184,4544436953876337988,1225280249371431185,6778549787527822849,3716001985408079189,11736663923270163994,7166600589611373540,3766308993183585555,6066684273261490736,16381088500000428883,16378522150256123473,1686164119300158804,1158567565821337630,1230659261080410895,4545000286352315199,3321135788797007124,31547670]) s35_cfg s35_l_6 s35_n_6 rfl (by decide +kernel)
def s35_d_7_1 : List (List Nat) := [[w0,w2,w4,w5,w51,w176],[w67,w0,w2,w4,w5,w51],[w185,w0,w2,w4,w5,w51]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s35_l_7_1 : LevelN true s35_T 7 s35_d_7_1 := levelStep_fast (nl := 68) (nx := s35_x_6) (decHints s35_P 197 [14992485062266609936,14651317930174714104,17370772695477010176,6995323192086753667,12795847717327474964,14248039869974295483,1226071112888488244,1459695848485110017,17501363214732964117,16230412173472555377,28113828142166063,8390735275833672694,1231487547612558181,6922034603015303440,2107421941507228175,4308909050576705302,1707979937990257]) s35_cfg s35_l_6 s35_n_6 rfl (by decide +kernel)
def s35_d_7 : List (List Nat) := (s35_d_7_0 ++ s35_d_7_1)
theorem s35_l_7 : LevelN true s35_T 7 s35_d_7 := (LevelN_append s35_l_7_0 s35_l_7_1)
def s35_x_7 := toC16 s35_d_7
theorem s35_n_7 : 23 = s35_d_7.length := rfl
def s35_d_8 : List (List Nat) := [[w0,w2,w4,w5,w51]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s35_l_8 : LevelN true s35_T 8 s35_d_8 := levelStep_fast (nl := 23) (nx := s35_x_7) (decHints s35_P 46 [6664015450710198452,2061255401231219580,2133658453976370356,17362938286467531460,14822987754845042092,3]) s35_cfg s35_l_7 s35_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_L : LowN true s35_R s35_T 9 := lowSearch s35_B s35_l_8 (by decide +kernel)

def stop_T : Nat := 1971390073245176
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8),(4,0,16),(5,8,40)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (16711935,5,[4,0,1,2],false) := mkSlice (w := 0) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (47851476196393130,4,[4,1,2],false) := mkSlice (w := 1) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (71777214277877760,5,[4,0,1,2],false) := mkSlice (w := 32) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (1229782938247303441,6,[5,3,2,4],false) := mkSlice (w := 0) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (723401728380766730,6,[3,5,4,1],false) := mkSlice (w := 1) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (252645135,7,[0,1,3,4],false) := mkSlice (w := 0) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (3689348814741910323,7,[3,0,5,2,4],false) := mkSlice (w := 0) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (361700864190383365,3,[5,3,4],false) := mkSlice (w := 0) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (858993459,6,[0,3,2,4],false) := mkSlice (w := 0) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (56294136361779,5,[3,0,5,2],false) := mkSlice (w := 0) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (3689348813882916864,4,[3,2,4],false) := mkSlice (w := 32) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (868082074056920076,6,[5,3,0,4],false) := mkSlice (w := 2) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (4222189076152335,4,[0,1,4],false) := mkSlice (w := 0) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (12273903644374837845,7,[0,5,4,2,1],false) := mkEqSlice (src := 0) (dst := 3) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (93823560602965,4,[5,3,2],false) := mkSlice (w := 0) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (217020518514230019,4,[0,5,3,4],false) := mkSlice (w := 0) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (12297829379609722880,5,[3,4,1,2],false) := mkSlice (w := 33) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (4919131752989213764,6,[5,3,2,4],false) := mkSlice (w := 2) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (6148914689804861440,4,[3,2,4],false) := mkSlice (w := 32) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (225176545447116,6,[5,3,2,0],false) := mkSlice (w := 2) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (14757395258967641292,8,[4,5,3,2,0],false) := mkSlice (w := 2) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (14699973487531969536,4,[0,4,2,5],true) := mkSlice (w := 10) stop_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (12297829382473034410,7,[3,4,5,2,1],false) := mkSlice (w := 1) stop_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23 : SliceProp true stop_R stop_T (281470681808895,8,[3,5,0,1,2],false) := mkSlice (w := 0) stop_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24 : SliceProp true stop_R stop_T (1085102592571150095,9,[5,3,0,1,4],false) := mkSlice (w := 0) stop_B s30_B s30_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25 : SliceProp true stop_R stop_T (65535,6,[3,0,2,1],false) := mkSlice (w := 0) stop_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26 : SliceProp true stop_R stop_T (2459565876494606882,4,[3,2,4],false) := mkSlice (w := 1) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27 : SliceProp true stop_R stop_T (1431655765,4,[2,3,4],false) := mkSlice (w := 0) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_28 : SliceProp true stop_R stop_T (57421771435671756,4,[4,0,2],false) := mkSlice (w := 2) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_29 : SliceProp true stop_R stop_T (280375465148160,4,[1,0,2,5],true) := mkSlice (w := 8) stop_B s31_B s31_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_30 : SliceProp true stop_R stop_T (1085086035472220160,4,[1,5,3,0],true) := mkSlice (w := 16) stop_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_31 : SliceProp true stop_R stop_T (4278255360,4,[1,4,0,2],true) := mkSlice (w := 8) stop_B s32_B s32_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_32 : SliceProp true stop_R stop_T (16557098929935,5,[5,0,3,1],false) := mkSlice (w := 0) stop_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_33 : SliceProp true stop_R stop_T (4294967295,9,[2,4,3,0,1],false) := mkSlice (w := 0) stop_B s33_B s33_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_34 : SliceProp true stop_R stop_T (2863311530,6,[4,3,2,1],false) := mkSlice (w := 1) stop_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_35 : SliceProp true stop_R stop_T (1085102592318504960,5,[3,0,1,4],false) := mkSlice (w := 32) stop_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_36 : SliceProp true stop_R stop_T (12297735558912431445,8,[0,3,1,5,2],false) := mkEqSlice (src := 0) (dst := 4) stop_B s34_B s34_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_37 : SliceProp true stop_R stop_T (14757395256390660915,9,[3,0,1,2,4],false) := mkEqSlice (src := 1) (dst := 5) stop_B s35_B s35_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_38 : SliceProp true stop_R stop_T (14757395255531667456,5,[3,4,0,2],false) := mkSlice (w := 34) stop_B s16_B s16_L (by decide +kernel)
def stop_Z : List SliceD := [(16711935,5,[4,0,1,2],false),(47851476196393130,4,[4,1,2],false),(71777214277877760,5,[4,0,1,2],false),(1229782938247303441,6,[5,3,2,4],false),(723401728380766730,6,[3,5,4,1],false),(252645135,7,[0,1,3,4],false),(3689348814741910323,7,[3,0,5,2,4],false),(361700864190383365,3,[5,3,4],false),(858993459,6,[0,3,2,4],false),(56294136361779,5,[3,0,5,2],false),(3689348813882916864,4,[3,2,4],false),(868082074056920076,6,[5,3,0,4],false),(4222189076152335,4,[0,1,4],false),(12273903644374837845,7,[0,5,4,2,1],false),(93823560602965,4,[5,3,2],false),(217020518514230019,4,[0,5,3,4],false),(12297829379609722880,5,[3,4,1,2],false),(4919131752989213764,6,[5,3,2,4],false),(6148914689804861440,4,[3,2,4],false),(225176545447116,6,[5,3,2,0],false),(14757395258967641292,8,[4,5,3,2,0],false),(14699973487531969536,4,[0,4,2,5],true),(12297829382473034410,7,[3,4,5,2,1],false),(281470681808895,8,[3,5,0,1,2],false),(1085102592571150095,9,[5,3,0,1,4],false),(65535,6,[3,0,2,1],false),(2459565876494606882,4,[3,2,4],false),(1431655765,4,[2,3,4],false),(57421771435671756,4,[4,0,2],false),(280375465148160,4,[1,0,2,5],true),(1085086035472220160,4,[1,5,3,0],true),(4278255360,4,[1,4,0,2],true),(16557098929935,5,[5,0,3,1],false),(4294967295,9,[2,4,3,0,1],false),(2863311530,6,[4,3,2,1],false),(1085102592318504960,5,[3,0,1,4],false),(12297735558912431445,8,[0,3,1,5,2],false),(14757395256390660915,9,[3,0,1,2,4],false),(14757395255531667456,5,[3,4,0,2],false)]
theorem stop_Z_ok : ∀ s ∈ stop_Z, SliceProp true stop_R stop_T s := by
  intro s hs
  unfold stop_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_15
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_16
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_17
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_18
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_19
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_20
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_21
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_22
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_23
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_24
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_25
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_26
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_27
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_28
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_29
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_30
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_31
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_32
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_33
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_34
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_35
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_36
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_37
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_38
  exact absurd hs (by simp)
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,1,2),(1,4,3)]),(1,[(1,1,2)]),(2,[(0,1,2),(1,4,3)]),(3,[(1,1,3)]),(4,[(2,0,3),(1,4,2)]),(5,[(0,0,1)]),(3,[]),(4,[(2,0,3),(3,4,2)]),(6,[(1,0,4),(1,0,3)]),(7,[]),(8,[(1,1,3),(1,0,2)]),(9,[]),(3,[(3,1,3)]),(6,[(1,1,3),(1,0,3)]),(8,[]),(8,[(1,1,3),(2,4,0)]),(3,[(1,1,3),(2,4,0)]),(10,[]),(4,[(3,1,3)]),(5,[(0,0,1),(3,0,2)]),(3,[(1,1,2)]),(3,[(1,1,2),(1,1,3)]),(3,[(2,1,2),(1,4,3)]),(11,[(2,1,2),(1,4,3)]),(8,[(1,1,3)]),(11,[(2,1,3),(1,4,2)]),(12,[(0,0,1)]),(11,[(2,1,2)]),(13,[(0,0,4),(3,0,3)]),(3,[(0,0,1),(1,1,3)]),(14,[(3,0,1)]),(11,[(1,1,2)]),(4,[(2,0,3)]),(4,[(2,2,3)]),(15,[]),(6,[]),(16,[(1,2,3)]),(8,[(3,1,2)]),(3,[(3,0,1)]),(17,[(1,1,2),(2,4,0)]),(8,[(1,1,2)]),(18,[]),(4,[(1,0,3),(2,4,1)]),(4,[(1,2,3)]),(17,[(3,1,2),(1,4,0)]),(17,[(2,1,2),(1,4,3)]),(6,[(2,0,3),(1,5,4)]),(19,[(1,2,3)]),(6,[(2,0,3),(1,0,4)]),(20,[(3,1,2),(1,3,4)]),(4,[(1,0,3)]),(19,[(2,1,3),(1,2,3)]),(8,[(3,1,3)]),(19,[(3,0,1),(1,2,3)]),(5,[(1,2,3),(0,0,1)]),(9,[(2,0,2)]),(17,[(1,1,3)]),(0,[(1,1,3)]),(17,[(3,0,1)]),(21,[]),(3,[(2,1,3)]),(8,[(1,0,2)]),(6,[(1,0,3)]),(3,[(1,2,3)]),(8,[(1,2,3)]),(8,[(2,2,3)]),(22,[(1,3,4),(1,1,4)]),(9,[(1,1,3)]),(8,[(3,0,1)]),(9,[(2,0,1)]),(6,[(2,0,1),(1,5,3)]),(8,[(3,0,1),(1,4,2)]),(22,[(1,0,3),(1,5,4)]),(8,[(1,0,2),(1,1,2)]),(8,[(3,1,2),(1,0,2)]),(3,[(2,1,2)]),(8,[(2,1,2)]),(11,[(1,2,3)]),(0,[(0,1,2)]),(2,[(0,1,2)]),(23,[(0,2,3)]),(8,[(2,1,3)]),(16,[(1,0,3)]),(22,[]),(8,[(1,0,2),(0,4,1)]),(20,[]),(4,[(1,2,3),(2,4,0)]),(14,[]),(24,[(0,2,3),(0,1,2)]),(20,[(0,1,2),(1,3,4)]),(8,[(0,0,1),(1,4,2)]),(4,[(3,0,2)]),(25,[(0,1,3),(2,0,1)]),(26,[]),(27,[]),(25,[(0,1,3),(0,0,1)]),(22,[(2,0,2),(2,3,4)]),(5,[(0,0,1),(3,2,3)]),(4,[(2,0,1)]),(1,[]),(4,[(1,0,2),(2,4,1)]),(4,[(1,0,2)]),(5,[]),(22,[(1,3,4)]),(20,[(2,2,4),(1,3,4)]),(28,[(1,1,2)]),(17,[(0,1,2)]),(6,[(2,0,3)]),(17,[(1,1,2)]),(22,[(1,3,4),(2,5,0)]),(3,[(3,1,2)]),(17,[(3,1,2)]),(17,[(2,1,2)]),(3,[(2,2,3)]),(5,[(2,2,3),(0,0,1)]),(23,[]),(29,[]),(30,[]),(16,[]),(0,[]),(20,[(2,2,4),(1,5,0)]),(2,[]),(19,[(3,0,1)]),(31,[]),(12,[]),(20,[(3,1,2)]),(5,[(1,2,3)]),(28,[]),(24,[(0,2,3),(1,1,4)]),(24,[(2,1,4),(0,2,3)]),(24,[(3,0,1),(0,2,3)]),(11,[]),(32,[(0,1,3)]),(23,[(0,2,3),(1,2,4)]),(23,[(0,2,3),(1,0,4)]),(23,[(0,2,3),(2,0,2)]),(23,[(0,2,3),(0,0,2)]),(33,[(0,3,4),(0,2,3)]),(4,[]),(18,[(1,0,2)]),(16,[(1,0,1)]),(34,[(1,0,1)]),(23,[(0,2,3),(0,0,1)]),(23,[(0,2,3),(2,0,1)]),(33,[(0,3,4),(2,2,3)]),(2,[(2,1,2)]),(33,[(2,3,4),(2,1,2)]),(23,[(2,2,3),(2,0,1)]),(17,[(1,1,3),(2,4,0)]),(23,[(0,0,2),(1,5,4)]),(24,[(0,1,2),(1,1,4)]),(24,[(0,1,2),(3,1,4)]),(35,[]),(23,[(3,0,2),(1,5,1)]),(33,[(1,1,2),(3,5,3)]),(23,[(1,0,2),(2,5,1)]),(25,[]),(3,[(3,0,1),(1,1,3)]),(5,[(1,2,3),(0,4,0)]),(36,[(3,0,1)]),(33,[(1,1,2),(0,5,3)]),(23,[(0,0,2),(0,0,1)]),(33,[(0,3,4),(1,1,2)]),(33,[(1,1,2),(1,5,4)]),(22,[(2,0,1)]),(4,[(2,0,1),(1,4,2)]),(33,[(1,1,2),(0,2,3)]),(3,[(3,0,1),(1,4,2)]),(32,[(3,0,2)]),(11,[(3,0,1)]),(24,[(0,2,3)]),(20,[(1,3,4)]),(13,[]),(20,[(1,2,4)]),(24,[(0,2,3),(1,5,1)]),(37,[(2,0,2)]),(20,[(2,2,4)]),(24,[(0,2,3),(3,5,1)]),(24,[(0,2,3),(1,5,4)]),(20,[(1,0,4)]),(20,[(1,0,2)]),(20,[(3,0,2)]),(24,[(2,2,3),(1,1,4)]),(23,[(2,2,3)]),(33,[(2,3,4),(1,1,2)]),(33,[(2,3,4)]),(24,[(2,2,3),(2,1,4)]),(24,[(2,2,3),(3,0,1)]),(33,[(0,3,4)]),(4,[(2,0,2)]),(24,[(0,1,2)]),(33,[(0,2,3),(1,5,0)]),(24,[(0,1,2),(1,5,4)]),(33,[(0,2,3),(1,5,1)]),(23,[(2,0,2)]),(23,[(3,0,2)]),(33,[(3,2,3)]),(20,[(1,2,4),(2,5,0)]),(23,[(1,0,2)]),(33,[(1,2,3),(2,5,1)]),(24,[(3,1,2),(1,5,4)]),(33,[(3,2,3),(1,5,1)]),(24,[(3,1,2),(1,5,0)]),(24,[(1,1,4),(3,1,2)]),(33,[(3,2,3),(1,1,2)]),(24,[(2,1,4),(3,1,2)]),(33,[(1,2,3)]),(24,[(3,0,1),(3,1,2)]),(33,[(2,2,3),(1,5,1)]),(23,[(0,0,2)]),(23,[(2,0,1)]),(24,[(2,2,4),(1,5,1)]),(33,[(3,1,3),(1,5,2)]),(24,[(2,2,4),(3,5,1)]),(24,[(2,2,4),(1,1,4)]),(33,[(3,1,3),(1,1,2)]),(24,[(2,2,4),(3,0,1)]),(24,[(0,1,3),(1,5,4)]),(24,[(0,1,3),(1,1,4)]),(24,[(3,1,3),(1,5,4)]),(24,[(1,1,4),(3,1,3)]),(37,[(1,0,4)]),(24,[(2,1,4),(3,1,3)]),(33,[(1,2,4)]),(24,[(3,0,1),(3,1,3)]),(24,[(2,3,4),(1,1,4)]),(24,[(2,3,4),(3,0,1)]),(24,[(2,1,4),(1,1,4)]),(24,[(3,0,1),(1,1,4)]),(24,[(1,1,4),(2,5,0)]),(38,[]),(33,[(2,2,3)]),(33,[(0,2,3)]),(24,[(2,2,3)]),(17,[]),(24,[(3,1,2)]),(33,[(1,1,3)]),(24,[(2,2,4)]),(33,[(3,1,3)]),(24,[(0,1,3)]),(24,[(3,1,3)]),(37,[]),(19,[]),(24,[(2,3,4)]),(24,[(1,1,4)]),(33,[(1,1,2)]),(24,[(2,1,4)]),(33,[(3,1,2)]),(24,[(3,0,1)]),(24,[]),(33,[])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[3,5,8,10,11,15,16,17,18,24,26,35,36,37,38,39,48,49,50],[0,1,2,9,12,13,14,19,21,22,23,25,27,28,31,32,33,34,40,41,42,43,44,45,47,51,52,53,55,56,57,58,59,61])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [8,32,256,1024,2048,32768,65536,131072,262144,16777216,67108864,34359738368,68719476736,137438953472,274877906944,549755813888,281474976710656,562949953421312,1125899906842624]
def stop_QM : List Nat := [1,2,4,512,4096,8192,16384,524288,2097152,4194304,8388608,33554432,134217728,268435456,2147483648,4294967296,8589934592,17179869184,1099511627776,2199023255552,4398046511104,8796093022208,17592186044416,35184372088832,140737488355328,2251799813685248,4503599627370496,9007199254740992,36028797018963968,72057594037927936,144115188075855872,288230376151711744,576460752303423488,2305843009213693952]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 251 251 17179869183 19 34 17179869184 (ofL [17179869185,4398046511360,1125899906908160,288230376168488960,4294967296,1099511627840,281474976727040,72057594042122240,1073741824,274877906960,4096]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,70368744177663]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[6,14,11,1,38,3,35,99,0,59,83,24,5,85,115,102],[26,78,41,80,32,34,2,60,17,79,55,16,143,101,116,138],[4,119,68,118,141,9,117,98,36,125,210,127,124,54,50,123],[12,87,20,40,114,121,164,180,170,62,135,181,136,69,162,128],[63,129,29,43,61,88,107,122,30,156,188,46,64,137,130,52],[103,91,149,183,251,256,145,31,196,19,10,37,56,66,67,294],[75,81,144,58,259,65,287,253,255,15,276,244,245,252,13,258],[262,263,274,277,185,186,229,254,257,264,266,273,275,278,286,289],[309,311,76,318,329,330,336,344,353,395,131,176,194,198,246,248],[7,21,27,260,261,283,284,288,292,296,297,304,308,310,320,323],[327,328,334,338,341,343,350,351,363,364,120,126,397,150,195,209],[232,18,33,42,48,265,269,270,271,280,281,282,285,291,293,302],[305,307,314,325,331,340,345,357,358,359,360,89,369,383,388,399],[415,421,140,173,182,189,228,249,250,22,47,267,268,290,295,317],[319,322,324,326,332,333,335,347,348,349,361,362,100,392,394,400],[414,427,438,139,160,172,190,214,233,272,279,298,299,300,301,303],[306,73,313,316,321,337,339,342,346,352,355]]
def stop_d_4 : List (List Nat) := [[w7,w5,w206,w207,w208],[w209,w0,w10,w207,w208],[w210,w7,w5,w207,w208],[w10,w211,w5,w207,w208],[w10,w212,w5,w207,w208],[w213,w214,w0,w5,w208],[w215,w10,w5,w216,w208],[w217,w218,w36,w51,w208]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 4 [965432]) stop_cfg (LevelN_nil true stop_T 3) rfl rfl (by decide +kernel)
def stop_x_4 := toC16 stop_d_4
theorem stop_n_4 : 8 = stop_d_4.length := rfl
def stop_d_5_0 : List (List Nat) := [[w209,w30,w2,w10,w51,w208],[w219,w0,w2,w5,w51,w208],[w220,w209,w0,w2,w10,w51],[w221,w214,w0,w2,w5,w208],[w0,w10,w5,w206,w207,w208],[w40,w7,w5,w206,w51,w208],[w222,w0,w10,w5,w207,w208],[w222,w223,w0,w10,w5,w208],[w40,w10,w7,w5,w207,w208],[w180,w40,w10,w5,w207,w208],[w210,w40,w0,w10,w207,w208],[w10,w7,w5,w51,w207,w208],[w180,w10,w5,w51,w207,w208],[w0,w10,w5,w207,w224,w208],[w221,w0,w10,w5,w207,w208],[w10,w7,w5,w207,w208],[w180,w10,w5,w207,w208],[w210,w0,w10,w5,w207,w208],[w0,w225,w10,w5,w207,w208],[w0,w10,w5,w207,w226,w208]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_0 : LevelN true stop_T 5 stop_d_5_0 := levelStep_fast (nl := 8) (nx := stop_x_4) (decHints stop_P 72 [10516393004737333535,6670382313032237832,14436289564262283400,3427790538371965946,17527762756303059084,6643755834965253330,6393847400992050101,3145875292]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_1 : List (List Nat) := [[w213,w0,w10,w5,w207,w208],[w214,w0,w10,w5,w207,w208],[w227,w10,w7,w5,w51,w208],[w40,w223,w10,w7,w5,w208],[w210,w40,w223,w0,w10,w208],[w210,w40,w7,w5,w51,w208],[w40,w10,w7,w51,w176,w208],[w67,w40,w10,w7,w51,w208],[w40,w0,w10,w51,w228,w208],[w40,w0,w10,w51,w229,w208],[w230,w0,w10,w5,w51,w208],[w209,w40,w0,w10,w51,w208],[w221,w40,w0,w10,w176,w208],[w180,w40,w10,w51,w176,w208],[w231,w40,w0,w10,w51,w176],[w7,w5,w206,w51,w232,w208],[w210,w7,w5,w51,w232,w208],[w10,w218,w5,w51,w232,w208],[w220,w10,w7,w5,w51,w232],[w10,w233,w5,w51,w232,w208]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_1 : LevelN true stop_T 5 stop_d_5_1 := levelStep_fast (nl := 8) (nx := stop_x_4) (decHints stop_P 30 [6132673394549847388,10101349631024203103,13970993031215521708,897024]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_2 : List (List Nat) := [[w221,w30,w10,w5,w232,w208],[w220,w30,w10,w5,w51,w232],[w234,w0,w10,w5,w232,w208],[w235,w0,w10,w5,w51,w208],[w0,w10,w5,w216,w232,w208],[w0,w10,w5,w51,w236,w208],[w220,w221,w0,w10,w5,w232],[w237,w12,w10,w233,w5,w51],[w220,w12,w10,w233,w5,w51],[w209,w30,w12,w10,w51,w208],[w238,w12,w10,w5,w51,w208],[w30,w239,w10,w5,w51,w208],[w219,w12,w0,w5,w51,w208],[w217,w7,w5,w206,w51,w208],[w240,w217,w0,w10,w5,w51],[w0,w10,w5,w51,w241,w208],[w217,w0,w10,w51,w176,w208],[w67,w217,w0,w10,w51,w208],[w12,w7,w206,w51,w176,w208],[w67,w12,w7,w206,w51,w208]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_2 : LevelN true stop_T 5 stop_d_5_2 := levelStep_fast (nl := 8) (nx := stop_x_4) (decHints stop_P 10 [15617178258442288048,26103]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_3 : List (List Nat) := [[w240,w12,w7,w5,w206,w51],[w242,w0,w10,w5,w51,w208],[w243,w0,w10,w5,w216,w208],[w243,w0,w10,w244,w5,w208],[w245,w0,w10,w5,w51,w208],[w246,w243,w0,w10,w5,w51],[w243,w0,w10,w51,w176,w208],[w67,w243,w0,w10,w51,w208],[w0,w10,w5,w216,w236,w208],[w12,w10,w7,w5,w216,w208],[w247,w12,w10,w5,w216,w208],[w248,w0,w10,w5,w51,w208],[w220,w249,w0,w10,w5,w51],[w220,w209,w12,w0,w10,w51],[w221,w239,w0,w10,w5,w208],[w221,w214,w12,w0,w5,w208],[w180,w239,w10,w5,w51,w208],[w231,w239,w0,w10,w5,w51],[w239,w10,w7,w5,w51,w208],[w220,w239,w0,w10,w5,w51]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_3 : LevelN true stop_T 5 stop_d_5_3 := levelStep_fast (nl := 8) (nx := stop_x_4) (decHints stop_P 18 [13735850992565205179,6539426071042919931,8]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_4 : List (List Nat) := [[w250,w0,w10,w5,w51,w208],[w251,w0,w10,w5,w51,w208],[w12,w252,w7,w5,w51,w208],[w4,w7,w5,w36,w207,w208],[w180,w4,w5,w36,w207,w208],[w0,w4,w5,w206,w207,w208],[w253,w0,w4,w5,w207,w208],[w217,w7,w5,w36,w51,w208],[w12,w218,w36,w206,w51,w208],[w12,w254,w5,w206,w51,w208],[w255,w12,w7,w5,w206,w51],[w12,w256,w7,w5,w51,w208],[w0,w257,w10,w5,w207,w208],[w12,w257,w7,w5,w207,w208],[w12,w223,w257,w7,w5,w208],[w12,w257,w7,w51,w176,w208],[w67,w12,w257,w7,w51,w208],[w0,w10,w5,w207,w55,w208],[w0,w10,w5,w32,w207,w208],[w0,w10,w5,w207,w258,w208]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_4 : LevelN true stop_T 5 stop_d_5_4 := levelStep_fast (nl := 8) (nx := stop_x_4) (decHints stop_P 40 [17547019341836188592,9635274673272206737,12805360329572611135,6348812724666391643,24792236892]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_5 : List (List Nat) := [[w259,w0,w10,w5,w207,w208],[w210,w0,w4,w5,w207,w208],[w12,w7,w5,w32,w207,w208],[w12,w4,w211,w5,w207,w208],[w12,w260,w7,w5,w51,w208],[w12,w223,w7,w5,w32,w208],[w220,w209,w12,w0,w4,w51],[w12,w43,w5,w51,w261,w208],[w262,w12,w43,w5,w51,w208],[w263,w12,w43,w5,w176,w208],[w12,w43,w32,w51,w176,w208],[w264,w12,w43,w5,w51,w208],[w12,w43,w265,w51,w176],[w266,w12,w43,w5,w51,w208],[w221,w239,w0,w4,w5,w208],[w12,w267,w32,w51,w176,w208],[w266,w12,w267,w5,w51,w208],[w67,w12,w7,w32,w176,w208],[w231,w12,w7,w32,w51,w176],[w231,w12,w4,w268,w5,w51]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_5 : LevelN true stop_T 5 stop_d_5_5 := levelStep_fast (nl := 8) (nx := stop_x_4) (decHints stop_P 31 [13564622802315584965,13458365764792465547,6565809486701203333,46314360654]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_6 : List (List Nat) := [[w12,w4,w269,w51,w270],[w271,w0,w2,w43,w51,w176]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_6 : LevelN true stop_T 5 stop_d_5_6 := levelStep_fast (nl := 8) (nx := stop_x_4) (decHints stop_P 7 [58812775423221467]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5 : List (List Nat) := ((stop_d_5_0 ++ (stop_d_5_1 ++ stop_d_5_2)) ++ ((stop_d_5_3 ++ stop_d_5_4) ++ (stop_d_5_5 ++ stop_d_5_6)))
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := (LevelN_append (LevelN_append stop_l_5_0 (LevelN_append stop_l_5_1 stop_l_5_2)) (LevelN_append (LevelN_append stop_l_5_3 stop_l_5_4) (LevelN_append stop_l_5_5 stop_l_5_6)))
def stop_x_5 := toC16 stop_d_5
set_option maxHeartbeats 0 in
theorem stop_n_5 : 122 = stop_d_5.length := by decide +kernel
def stop_d_6_0 : List (List Nat) := [[w30,w2,w10,w5,w206,w51,w208],[w210,w30,w2,w10,w5,w51,w208],[w30,w2,w10,w5,w51,w224,w208],[w221,w30,w2,w10,w5,w51,w208],[w30,w2,w10,w5,w51,w176,w208],[w0,w2,w10,w5,w51,w228,w208],[w0,w2,w272,w5,w206,w51,w208],[w23,w2,w10,w5,w206,w51,w208],[w273,w0,w2,w5,w206,w51,w208],[w0,w2,w10,w206,w51,w176,w208],[w67,w0,w2,w10,w206,w51,w208],[w220,w0,w2,w10,w5,w206,w51],[w0,w2,w10,w5,w51,w226,w208],[w234,w0,w2,w10,w5,w51,w208],[w240,w0,w2,w10,w5,w206,w51],[w240,w0,w2,w10,w5,w51],[w0,w2,w10,w5,w51,w229,w208],[w0,w2,w10,w5,w51,w274],[w210,w273,w0,w2,w5,w51,w208],[w220,w210,w0,w2,w10,w5,w51]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_0 : LevelN true stop_T 6 stop_d_6_0 := levelStep_fast (nl := 122) (nx := stop_x_5) (decHints stop_P 90 [13477505514205809695,9643825910255186056,4573395164064079621,1004792884871535362,17769803013360382592,2368642448904428481,1954205386860453319,13294500462464826139,12351139078241909691,16121685637087542188,2590046680581323808,297016205]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_1 : List (List Nat) := [[w273,w0,w2,w10,w5,w216,w208],[w0,w2,w10,w5,w51,w216,w208],[w0,w2,w10,w5,w216,w208],[w275,w0,w2,w10,w5,w51,w208],[w273,w0,w2,w10,w244,w5,w208],[w273,w0,w2,w10,w51,w176,w208],[w67,w273,w0,w2,w10,w51,w208],[w0,w2,w10,w276,w5,w51,w208],[w209,w0,w2,w10,w5,w51,w208],[w220,w0,w2,w10,w5,w51,w224],[w0,w2,w10,w5,w277,w51,w208],[w0,w2,w10,w278,w5,w51,w208],[w221,w0,w2,w10,w5,w176,w208],[w220,w221,w0,w2,w10,w5,w51],[w180,w2,w10,w5,w51,w176,w208],[w214,w0,w2,w10,w5,w51,w208],[w67,w0,w2,w10,w5,w176,w208],[w220,w0,w2,w10,w5,w51,w176],[w231,w0,w2,w10,w5,w51,w176],[w231,w0,w2,w10,w5,w51]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_1 : LevelN true stop_T 6 stop_d_6_1 := levelStep_fast (nl := 122) (nx := stop_x_5) (decHints stop_P 103 [2292910493351616735,13526718294391177712,143306907583250939,18009929459095026619,12936179479326360050,14049294717081624329,11198676299781705201,4540175989606308891,14857149830761814812,2241433888674464253,13889577549246280516,845475320452657341,845475015462427579,51467979565]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_2 : List (List Nat) := [[w0,w2,w10,w252,w5,w51,w208],[w220,w0,w2,w10,w279,w5,w51],[w220,w0,w2,w280,w10,w5,w51],[w220,w0,w2,w10,w5,w51,w270],[w253,w0,w2,w4,w51,w176,w208],[w67,w253,w0,w2,w4,w51,w208],[w220,w253,w0,w2,w4,w5,w51],[w255,w253,w0,w2,w4,w5,w51],[w2,w4,w7,w5,w207,w208],[w0,w2,w4,w257,w51,w176,w208],[w40,w2,w4,w7,w51,w176,w208],[w220,w2,w4,w7,w5,w51,w232],[w220,w0,w2,w4,w5,w51,w224],[w231,w239,w0,w2,w4,w5,w51],[w0,w2,w4,w281,w5,w51,w208],[w214,w0,w2,w4,w5,w51,w208],[w239,w2,w4,w7,w5,w51,w208],[w220,w239,w0,w2,w4,w5,w51],[w231,w0,w2,w4,w10,w5,w51],[w282,w0,w2,w4,w5,w51,w208]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_2 : LevelN true stop_T 6 stop_d_6_2 := levelStep_fast (nl := 122) (nx := stop_x_5) (decHints stop_P 54 [12960052490989715958,3521551795915660097,17709654649625483249,3700994681951580429,13344508949449355487,15209554102244368560,178]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_3 : List (List Nat) := [[w220,w283,w0,w2,w4,w5,w51],[w220,w284,w0,w2,w4,w5,w51],[w220,w285,w0,w2,w4,w5,w51],[w40,w0,w10,w5,w206,w51,w208],[w40,w222,w0,w10,w5,w51,w208],[w40,w0,w10,w5,w51,w207,w208],[w40,w0,w10,w5,w207,w208],[w0,w10,w5,w51,w207,w208],[w0,w10,w5,w207,w208],[w227,w0,w10,w5,w51,w208],[w40,w223,w0,w10,w5,w208],[w40,w10,w7,w5,w51,w208],[w40,w0,w272,w10,w51,w208],[w210,w40,w0,w10,w5,w51,w208],[w210,w40,w0,w10,w51,w208],[w40,w0,w10,w5,w51,w224,w208],[w221,w40,w0,w10,w5,w51,w208],[w40,w0,w10,w5,w51,w176,w208],[w40,w0,w10,w51,w176,w208],[w67,w40,w0,w10,w51,w208]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_3 : LevelN true stop_T 6 stop_d_6_3 := levelStep_fast (nl := 122) (nx := stop_x_5) (decHints stop_P 374 [11171356984481624443,18248446844746152632,2919327185642756931,9622085063048628264,16725855817075492232,9837538914930627313,9607295673919968760,17460656137098646824,7361224488201650147,17676822842298237491,12623124135305106931,9344919716647449984,12734187420393143167,12734072567470643328,17907763620257398912,17896610599671483140,9826137453307109955,1983897763886040536,12432376444388751903,4541034971753164544,12367441685709295863,4592470449778773807,7534275009577166072,13297066652895026822,17418526698942036986,12749034357978509082,13452722574727318202,13455261792099402010,10341689677033241531,9199588069913334256,11171322199550589642,6358838743473525560,11957708726305050706,1797236083180874667,2920603224723424865,143438415]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_4 : List (List Nat) := [[w10,w7,w5,w51,w232,w208],[w30,w10,w5,w51,w232,w208],[w0,w272,w10,w5,w51,w232,w208],[w0,w10,w5,w206,w51,w232,w208],[w210,w0,w10,w5,w51,w232,w208],[w273,w0,w10,w5,w51,w232,w208],[w221,w0,w10,w5,w232,w208],[w220,w0,w10,w5,w51,w232],[w12,w10,w233,w5,w51,w208],[w30,w12,w10,w5,w206,w51,w208],[w210,w30,w12,w10,w5,w51,w208],[w30,w12,w10,w5,w51,w224,w208],[w221,w30,w12,w10,w5,w51,w208],[w30,w12,w10,w5,w51,w176,w208],[w220,w30,w12,w10,w5,w51],[w12,w0,w10,w5,w51,w228,w208],[w12,w0,w272,w5,w206,w51,w208],[w217,w0,w10,w5,w206,w51,w208],[w217,w0,w10,w5,w51,w208],[w12,w10,w7,w5,w206,w51,w208]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_4 : LevelN true stop_T 6 stop_d_6_4 := levelStep_fast (nl := 122) (nx := stop_x_5) (decHints stop_P 212 [1953343617325289216,10446397435073985631,1080939747058447151,16298245726577594617,6672972292980668353,2520814781256924296,2562304298311424800,8874359567794508847,3341428683644646129,12442226850687269552,17724531109441761935,15417022532772027355,1263289502382666212,13502932918741773979,8362604016281184443,14948588446576332731,10065694544937856129,6631617464864571272,16770143387252019855,9863437075408025540,17904050062161857887,11204119083158045709,12803904198564351403,15689340109438383713,7564563822916777943,12442209652894445935,8067968]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_5 : List (List Nat) := [[w12,w7,w5,w206,w51,w208],[w23,w12,w10,w5,w206,w51,w208],[w273,w12,w0,w5,w206,w51,w208],[w12,w0,w10,w206,w51,w176,w208],[w67,w12,w0,w10,w206,w51,w208],[w220,w12,w0,w10,w5,w206,w51],[w12,w0,w10,w5,w51,w226,w208],[w234,w12,w0,w10,w5,w51,w208],[w240,w12,w0,w10,w5,w206,w51],[w12,w0,w10,w5,w51,w229,w208],[w210,w12,w7,w5,w51,w208],[w210,w273,w12,w0,w5,w51,w208],[w220,w210,w12,w0,w10,w5,w51],[w273,w243,w0,w10,w5,w51,w208],[w243,w0,w10,w5,w51,w208],[w273,w12,w0,w10,w5,w216,w208],[w12,w0,w10,w5,w51,w216,w208],[w12,w0,w10,w5,w216,w208],[w275,w12,w0,w10,w5,w51,w208],[w273,w12,w0,w10,w244,w5,w208]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_5 : LevelN true stop_T 6 stop_d_6_5 := levelStep_fast (nl := 122) (nx := stop_x_5) (decHints stop_P 167 [11214512001253241663,14069083552922005615,13527608217974647946,5723216624422812346,7562028508155326598,17469206709656879327,13380338657576311554,17694391392390834097,13454082767371139940,12336479484470014177,12372231703914851342,17526808776118255839,1959982491763574860,5979575759957633928,12906751791594145792,2251091434209523535,5713654757193398412,17302613106727121720,6655451566878426853,17541445485497528200,3727779399540377833,554736080254639]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_6 : List (List Nat) := [[w273,w12,w10,w7,w5,w51,w208],[w273,w12,w0,w10,w51,w176,w208],[w67,w273,w12,w0,w10,w51,w208],[w249,w0,w10,w5,w51,w224,w208],[w249,w0,w10,w5,w51,w208],[w12,w10,w7,w5,w51,w224,w208],[w12,w0,w10,w276,w5,w51,w208],[w209,w12,w0,w10,w5,w51,w208],[w220,w12,w0,w10,w5,w51,w224],[w12,w0,w10,w5,w277,w51,w208],[w12,w0,w10,w278,w5,w51,w208],[w221,w12,w0,w10,w5,w176,w208],[w220,w221,w12,w0,w10,w5,w51],[w239,w0,w10,w5,w51,w176,w208],[w239,w0,w10,w5,w51,w208],[w180,w12,w10,w5,w51,w176,w208],[w214,w12,w0,w10,w5,w51,w208],[w67,w12,w0,w10,w5,w176,w208],[w220,w12,w0,w10,w5,w51,w176],[w231,w12,w0,w10,w5,w51,w176]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_6 : LevelN true stop_T 6 stop_d_6_6 := levelStep_fast (nl := 122) (nx := stop_x_5) (decHints stop_P 141 [8499188834913959741,1982985380910222072,13482400180847968427,2267550383536046011,1005550739821580529,8034202418809372628,8859371054313222299,12806461196910670959,6846022426896131031,17722820236801968378,7999913497115711058,12732279939086883589,17460654923943613680,6266014920308886408,12610634968490429999,5354516844058778408,13890912193892381107,13]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_7 : List (List Nat) := [[w12,w0,w10,w252,w5,w51,w208],[w0,w4,w5,w36,w51,w207,w208],[w0,w4,w5,w36,w207,w208],[w40,w4,w7,w5,w36,w51,w208],[w40,w0,w4,w5,w206,w51,w208],[w253,w40,w0,w4,w5,w51,w208],[w40,w0,w4,w36,w51,w176,w208],[w4,w7,w5,w36,w51,w232,w208],[w30,w4,w5,w36,w51,w232,w208],[w0,w4,w5,w206,w51,w232,w208],[w253,w0,w4,w5,w51,w232,w208],[w220,w0,w4,w5,w36,w51,w232],[w286,w0,w4,w5,w36,w232,w208],[w255,w0,w4,w5,w36,w51,w232],[w12,w7,w5,w36,w32,w51,w208],[w12,w7,w5,w36,w206,w51,w208],[w12,w4,w218,w36,w51,w208],[w12,w4,w254,w5,w36,w51,w208],[w12,w4,w7,w36,w51,w176,w208],[w67,w12,w4,w7,w36,w51,w208]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_7 : LevelN true stop_T 6 stop_d_6_7 := levelStep_fast (nl := 122) (nx := stop_x_5) (decHints stop_P 122 [6300266959341287855,17657412327645218181,12901417868287725492,4074103408632443056,18072667165273313051,15280136631639956306,10016937440665860367,12976611926116208779,3744407775274043135,17901705105931967259,14923641614181765052,14920052318537553654,10306746593422928587,6824840544769460938,42877179315535]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_8 : List (List Nat) := [[w12,w4,w7,w5,w51,w287,w208],[w286,w12,w4,w7,w5,w51,w208],[w255,w12,w4,w7,w5,w36,w51],[w30,w12,w4,w36,w51,w176,w208],[w30,w12,w4,w5,w51,w287,w208],[w286,w30,w12,w4,w5,w51,w208],[w217,w0,w4,w5,w36,w51,w208],[w253,w12,w0,w5,w32,w51,w208],[w255,w12,w0,w4,w5,w32,w51],[w25,w12,w0,w5,w206,w51,w208],[w253,w12,w0,w5,w206,w51,w208],[w255,w12,w0,w4,w5,w206,w51],[w217,w0,w4,w5,w206,w51,w208],[w12,w0,w4,w206,w51,w176,w208],[w67,w12,w0,w4,w206,w51,w208],[w220,w12,w0,w4,w5,w206,w51],[w12,w0,w4,w5,w51,w226,w208],[w234,w12,w0,w4,w5,w51,w208],[w240,w12,w0,w4,w5,w206,w51],[w255,w253,w12,w0,w4,w5,w51]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_8 : LevelN true stop_T 6 stop_d_6_8 := levelStep_fast (nl := 122) (nx := stop_x_5) (decHints stop_P 61 [13771756752665164460,6186748239471941361,15553303546744395712,4778564512153044407,13674220333433383132,10039922151948879602,8870862781843436143,205942737489691]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_9 : List (List Nat) := [[w12,w0,w4,w5,w51,w288,w208],[w289,w12,w0,w4,w5,w51,w208],[w253,w12,w0,w4,w51,w176,w208],[w67,w253,w12,w0,w4,w51,w208],[w220,w253,w12,w0,w4,w5,w51],[w255,w12,w0,w4,w5,w51,w55],[w239,w0,w4,w5,w36,w51,w208],[w67,w12,w0,w4,w36,w176,w208],[w220,w12,w0,w4,w36,w51,w176],[w286,w12,w0,w4,w5,w176,w208],[w255,w12,w0,w4,w5,w51,w176],[w239,w0,w4,w36,w51,w176,w208],[w180,w12,w4,w36,w51,w176,w208],[w286,w12,w0,w4,w36,w176,w208],[w255,w12,w0,w4,w36,w51,w176],[w231,w12,w0,w4,w36,w51,w176],[w255,w67,w12,w0,w4,w36,w51],[w220,w12,w0,w4,w5,w51,w287],[w220,w286,w12,w0,w4,w5,w51],[w286,w12,w0,w4,w5,w287,w208]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_9 : LevelN true stop_T 6 stop_d_6_9 := levelStep_fast (nl := 122) (nx := stop_x_5) (decHints stop_P 40 [17441127795689881504,6756597845028244289,4662385797458362549,194574109027076881]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_10 : List (List Nat) := [[w255,w12,w0,w4,w5,w51,w287],[w239,w0,w4,w5,w51,w287,w208],[w180,w12,w4,w5,w51,w287,w208],[w290,w12,w0,w4,w5,w51,w208],[w291,w12,w0,w4,w5,w51,w287],[w255,w286,w12,w0,w4,w5,w51],[w12,w0,w4,w256,w5,w51,w208],[w12,w0,w4,w257,w5,w207,w208],[w12,w223,w0,w4,w257,w5,w208],[w40,w0,w257,w10,w5,w51,w208],[w40,w12,w257,w7,w5,w51,w208],[w12,w257,w7,w5,w51,w208],[w12,w0,w4,w5,w51,w258,w208],[w292,w12,w0,w4,w5,w51,w208],[w12,w0,w4,w257,w51,w176,w208],[w67,w12,w0,w4,w257,w51,w208],[w12,w0,w4,w5,w51,w216,w208],[w12,w0,w4,w5,w216,w208],[w273,w12,w0,w4,w51,w176,w208],[w40,w0,w4,w10,w5,w207,w208]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_10 : LevelN true stop_T 6 stop_d_6_10 := levelStep_fast (nl := 122) (nx := stop_x_5) (decHints stop_P 92 [15916550893019612191,5739552744810486688,13327759192960552747,9345965043532259165,3743477148473607416,1947854151554908059,18289043025936559131,2279044602908390346,14888768488364701120,9975341820352902597,991291165593436]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_11 : List (List Nat) := [[w40,w12,w4,w7,w5,w207,w208],[w180,w40,w12,w4,w5,w207,w208],[w0,w4,w10,w5,w51,w207,w208],[w12,w4,w7,w5,w51,w207,w208],[w180,w12,w4,w5,w51,w207,w208],[w12,w0,w4,w5,w207,w55,w208],[w259,w12,w0,w4,w5,w51,w208],[w0,w4,w10,w5,w207,w208],[w12,w4,w7,w5,w207,w208],[w180,w12,w4,w5,w207,w208],[w12,w0,w4,w5,w32,w207,w208],[w12,w0,w4,w5,w207,w258,w208],[w259,w12,w0,w4,w5,w207,w208],[w12,w0,w4,w260,w5,w51,w208],[w227,w0,w4,w10,w5,w51,w208],[w227,w12,w4,w7,w5,w51,w208],[w40,w223,w0,w4,w10,w5,w208],[w40,w12,w223,w4,w7,w5,w208],[w40,w0,w10,w5,w32,w51,w208],[w40,w0,w10,w5,w51,w55,w208]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_11 : LevelN true stop_T 6 stop_d_6_11 := levelStep_fast (nl := 122) (nx := stop_x_5) (decHints stop_P 159 [9885222547354875759,4555495845984700547,12417534345954914901,6150967232579387146,14233720476707798876,17710507698889576629,13040184865279925430,6653328750246313679,2159623138169935727,6653438700386278438,789754311743998044,17488883281420857173,8024019648109764564,12808184318698806363,357222518830944081,13327620646301425541,10281624733262316895,2256577032721873328,1]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_12 : List (List Nat) := [[w210,w40,w0,w4,w5,w51,w208],[w40,w0,w4,w10,w51,w176,w208],[w67,w40,w0,w4,w10,w51,w208],[w40,w12,w7,w5,w32,w51,w208],[w40,w12,w4,w7,w51,w176,w208],[w67,w40,w12,w4,w7,w51,w208],[w180,w40,w12,w4,w51,w176,w208],[w231,w40,w12,w0,w4,w51,w176],[w0,w10,w5,w32,w51,w232,w208],[w25,w0,w10,w5,w51,w232,w208],[w210,w0,w4,w5,w51,w232,w208],[w220,w0,w4,w10,w5,w51,w232],[w12,w7,w5,w32,w51,w232,w208],[w12,w4,w218,w5,w51,w232,w208],[w220,w12,w4,w7,w5,w51,w232],[w220,w30,w12,w4,w5,w51,w232],[w235,w12,w0,w4,w5,w51,w208],[w243,w0,w4,w5,w51,w232,w208],[w12,w0,w4,w5,w51,w236,w208],[w209,w12,w0,w4,w5,w51,w208]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_12 : LevelN true stop_T 6 stop_d_6_12 := levelStep_fast (nl := 122) (nx := stop_x_5) (decHints stop_P 73 [1177761186774316781,7052589714788627023,9507995864325988852,2373437671311613868,17297227755303402335,6873107691406029346,3815025747169062766,15417034342737626608,8870862829566755887,56565822543067914]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_13 : List (List Nat) := [[w220,w12,w0,w4,w5,w51,w224],[w12,w43,w5,w51,w293,w208],[w263,w12,w43,w5,w51,w208],[w12,w43,w5,w51,w176,w208],[w12,w43,w265,w5,w51],[w220,w12,w43,w5,w51],[w12,w4,w43,w5,w51,w176,w208],[w12,w27,w4,w32,w51,w176,w208],[w12,w27,w4,w5,w51,w261,w208],[w266,w12,w27,w4,w5,w51,w208],[w12,w27,w4,w265,w51,w176],[w294,w12,w295,w4,w5,w51,w208],[w296,w12,w4,w5,w51],[w220,w12,w295,w4,w5,w51],[w30,w239,w12,w4,w5,w51,w208],[w220,w30,w297,w12,w4,w5,w51],[w231,w12,w0,w4,w5,w51,w287],[w291,w12,w0,w4,w5,w51,w176],[w180,w239,w12,w4,w5,w51,w208],[w231,w239,w12,w0,w4,w5,w51]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_13 : LevelN true stop_T 6 stop_d_6_13 := levelStep_fast (nl := 122) (nx := stop_x_5) (decHints stop_P 283 [17316604797739059443,15634261970623769680,13526751337074387192,11599210695208124555,12433237596593375404,4491696000411331886,12463983370947219536,6732185143021849999,13296514775080721261,8915979077505432507,13284312109865613240,11893432363821544885,16103646372002379899,13284312166042405456,13094316365202555365,5208513417827015557,13293365749234763704,6582998098803965511,7780801478393980344,13123397947231145900,18270923011768432309,13191015778348677217,13092499643594141941,5827477083023726325,13641649050019358140,13671729707753387979,13095829706380130251,14396798441990372795,13150343767664348087,10164549505129539579,14395897941879192712,5258117322143807623,10573819438262239425,1810946587383541]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_14 : List (List Nat) := [[w12,w0,w4,w281,w5,w51,w208],[w214,w12,w0,w4,w5,w51,w208],[w239,w0,w4,w10,w5,w51,w208],[w239,w12,w4,w7,w5,w51,w208],[w220,w239,w12,w0,w4,w5,w51],[w12,w4,w267,w5,w51,w176,w208],[w12,w298,w4,w32,w51,w176,w208],[w25,w12,w298,w4,w51,w176,w208],[w12,w298,w4,w5,w51,w261,w208],[w266,w12,w298,w4,w5,w51,w208],[w67,w12,w298,w4,w5,w176,w208],[w12,w298,w4,w265,w5,w51,w176],[w220,w12,w298,w4,w5,w51,w176],[w12,w298,w4,w5,w51,w299,w176],[w231,w12,w298,w4,w5,w51,w176],[w67,w180,w12,w4,w5,w176,w208],[w231,w180,w12,w4,w5,w51,w176],[w67,w39,w12,w0,w5,w176,w208],[w67,w12,w4,w7,w5,w176,w208],[w67,w13,w12,w4,w5,w176,w208]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_14 : LevelN true stop_T 6 stop_d_6_14 := levelStep_fast (nl := 122) (nx := stop_x_5) (decHints stop_P 51 [6435452216236714912,17524795832858927583,12463181981835976612,14613725453348048378,1108412863677271541,14857163312303502171,1949182305821330928,7255219995]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_15 : List (List Nat) := [[w67,w12,w0,w4,w32,w176,w208],[w220,w39,w12,w0,w5,w51,w176],[w220,w13,w12,w4,w5,w51,w176],[w220,w12,w0,w4,w32,w51,w176],[w220,w12,w0,w4,w5,w51,w261],[w220,w266,w12,w0,w4,w5,w51],[w231,w39,w12,w0,w5,w51,w176],[w231,w12,w4,w7,w5,w51,w176],[w231,w13,w12,w4,w5,w51,w176],[w231,w12,w0,w4,w32,w51,w176],[w231,w25,w12,w0,w4,w51,w176],[w231,w12,w0,w4,w5,w51,w261],[w231,w266,w12,w0,w4,w5,w51],[w231,w12,w0,w4,w5,w32,w51],[w12,w0,w4,w252,w5,w51,w208],[w282,w12,w0,w4,w5,w51,w208],[w12,w300,w4,w7,w5,w51,w208],[w220,w12,w301,w5,w51],[w302,w12,w4,w5,w51,w270],[w12,w0,w4,w303,w5,w51,w270]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_15 : LevelN true stop_T 6 stop_d_6_15 := levelStep_fast (nl := 122) (nx := stop_x_5) (decHints stop_P 92 [16070547663047651807,3753202671281783136,16076146090592443188,12798979386866778737,17415909869801750975,10452285943414793485,13320396147974585007,13280793752892070797,6594877031750274493,15806469052366698526,15055794909264960475,8888825731903921883,27]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_16 : List (List Nat) := [[w220,w12,w0,w4,w5,w51,w304],[w220,w305,w12,w0,w4,w5,w51],[w220,w266,w33,w0,w4,w5,w51],[w231,w25,w33,w0,w4,w51,w176],[w231,w266,w33,w0,w4,w5,w51],[w33,w0,w4,w303,w5,w51,w270],[w220,w33,w0,w4,w5,w51,w304],[w220,w305,w33,w0,w4,w5,w51],[w263,w0,w2,w43,w5,w293,w208],[w263,w0,w2,w43,w5,w176,w208],[w264,w0,w2,w43,w5,w51,w208],[w0,w2,w43,w265,w51,w176],[w266,w0,w2,w4,w5,w51,w306],[w231,w0,w2,w4,w18,w5,w51],[w220,w307,w0,w2,w4,w5,w51],[w308,w307,w0,w2,w4,w5,w51],[w220,w60,w0,w2,w4,w32,w176],[w220,w309,w0,w2,w4,w5,w51],[w60,w310,w0,w2,w4,w5,w270],[w60,w0,w2,w4,w303,w5,w270]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_16 : LevelN true stop_T 6 stop_d_6_16 := levelStep_fast (nl := 122) (nx := stop_x_5) (decHints stop_P 35 [13803422546169639988,18261939220422326709,16649650485111230320,3779047266509502320,1907]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_17 : List (List Nat) := [[w220,w60,w13,w2,w4,w5,w270],[w220,w60,w311,w2,w4,w5,w270],[w231,w0,w2,w4,w49,w5,w51],[w127,w0,w312,w2,w4,w5,w270],[w127,w0,w2,w4,w303,w5,w270],[w0,w2,w267,w32,w51,w176,w208],[w266,w0,w2,w267,w5,w51,w208],[w231,w0,w2,w4,w267,w5,w51],[w298,w2,w7,w32,w51,w176,w208],[w231,w298,w2,w4,w7,w5,w51],[w313,w298,w0,w2,w4,w5,w51],[w67,w314,w0,w4,w5,w176,w208],[w231,w314,w0,w4,w5,w51,w176],[w0,w312,w148,w2,w4,w5,w270],[w0,w2,w4,w5,w315,w51,w270],[w204,w0,w2,w4,w303,w5,w270],[w0,w148,w2,w4,w303,w5,w270],[w220,w305,w0,w2,w5,w51,w55]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_17 : LevelN true stop_T 6 stop_d_6_17 := levelStep_fast (nl := 122) (nx := stop_x_5) (decHints stop_P 16 [16080995711027634011,1087191653237112673,79019965]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6 : List (List Nat) := ((((stop_d_6_0 ++ stop_d_6_1) ++ (stop_d_6_2 ++ stop_d_6_3)) ++ ((stop_d_6_4 ++ stop_d_6_5) ++ (stop_d_6_6 ++ (stop_d_6_7 ++ stop_d_6_8)))) ++ (((stop_d_6_9 ++ stop_d_6_10) ++ (stop_d_6_11 ++ stop_d_6_12)) ++ ((stop_d_6_13 ++ stop_d_6_14) ++ (stop_d_6_15 ++ (stop_d_6_16 ++ stop_d_6_17)))))
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_6_0 stop_l_6_1) (LevelN_append stop_l_6_2 stop_l_6_3)) (LevelN_append (LevelN_append stop_l_6_4 stop_l_6_5) (LevelN_append stop_l_6_6 (LevelN_append stop_l_6_7 stop_l_6_8)))) (LevelN_append (LevelN_append (LevelN_append stop_l_6_9 stop_l_6_10) (LevelN_append stop_l_6_11 stop_l_6_12)) (LevelN_append (LevelN_append stop_l_6_13 stop_l_6_14) (LevelN_append stop_l_6_15 (LevelN_append stop_l_6_16 stop_l_6_17)))))
def stop_x_6 := toC16 stop_d_6
set_option maxHeartbeats 0 in
theorem stop_n_6 : 358 = stop_d_6.length := by decide +kernel
def stop_d_7_0 : List (List Nat) := [[w30,w2,w10,w5,w51,w208],[w0,w2,w272,w10,w5,w51,w208],[w0,w2,w10,w5,w206,w51,w208],[w210,w0,w2,w10,w5,w51,w208],[w273,w0,w2,w10,w5,w51,w208],[w0,w2,w10,w5,w51,w224,w208],[w221,w0,w2,w10,w5,w51,w208],[w0,w2,w10,w5,w51,w176,w208],[w67,w0,w2,w10,w5,w51,w208],[w220,w0,w2,w10,w5,w51],[w0,w2,w4,w36,w51,w176,w208],[w67,w0,w2,w4,w36,w51,w208],[w220,w0,w2,w4,w5,w36,w51],[w0,w2,w4,w5,w51,w287,w208],[w286,w0,w2,w4,w5,w51,w208],[w255,w0,w2,w4,w5,w36,w51],[w0,w2,w4,w5,w51,w207,w208],[w0,w2,w4,w5,w207,w208],[w40,w0,w2,w4,w51,w176,w208],[w220,w0,w2,w4,w5,w51,w232]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 358) (nx := stop_x_6) (decHints stop_P 904 [5906561036890480384,2243065645319028736,16184580299869898885,52686434164736130,18171779271590748032,10173500423139364803,13297265887971934735,9807434471852182459,12806015646916066235,13527594635424729786,1957581631075061419,4231902881019309020,11171126725963144915,16057541406276975024,15487156562321866451,17133397159501499902,1122234947892669837,17897212197496263419,15196260318746480021,13780889137350554040,13453941671492037377,12623256512067449057,12329431017404967600,13646152803630652331,12695369114058100218,18068266745055801578,3434842419992898306,508332854593243120,3415611959742692111,5758975271142866649,13676800614201258992,12752993171012563185,13527600452469754011,9511373405261737899,698272300022166067,18010599638036455323,2236599748971079202,17743941679245369889,1993738383339274099,7062121060620169503,9199484466823344566,12367713276388768447,11744331296526746139,3039686730411878959,3125395829468310194,1798349145324203861,2175132116949447967,2355558500976976485,13132403767669618783,6848605227216680186,800263093396123436,917802054807761999,17478377110323603042,15914625055508835187,9411726881529311771,3111750121100065570,1377560368210719538,4824215135926343155,3760985299599892403,1954020468040195891,1229817907873243419,13114059881977959411,371922107602695163,10819425188363417861,4279467734585020939,1203036774582171195,1236557397227471249,2480125217418820786,14280698071862199019,5022046083474111923,10609938736230908740,11508826936697394353,3144274687527418684,10716644491267547802,13020110108659727435,13117473111002550452,7366564887332086450,11291170627732056379,5627161817256846066,1233621143724638539,14959137109107270123,14208773029462053136,2793002116990718555,5414958161794872878,13131197351617907644,13020102283691716787,5895024041317937328,5939212534416364238,13098374016776086821,2689177549598868934,3238770027049115826,14939040551732067180,12854999712293474899,1279288019790799030,3595078615889562929,16283641983549574964,12939962455197794227,287]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 : List (List Nat) := [[w30,w12,w2,w4,w5,w51,w176,w208],[w239,w0,w2,w4,w5,w51,w176,w208],[w239,w0,w2,w4,w5,w51,w208],[w180,w12,w2,w4,w5,w51,w176,w208],[w67,w12,w0,w2,w4,w5,w176,w208],[w220,w12,w0,w2,w4,w5,w51,w176],[w231,w12,w0,w2,w4,w5,w51,w176],[w231,w12,w0,w2,w4,w5,w51],[w300,w0,w2,w4,w5,w51,w208],[w220,w316,w0,w2,w4,w5,w51],[w220,w12,w0,w2,w4,w5,w51,w270],[w40,w0,w10,w5,w51,w208],[w0,w10,w5,w51,w232,w208],[w30,w12,w10,w5,w51,w208],[w12,w0,w272,w10,w5,w51,w208],[w12,w0,w10,w5,w206,w51,w208],[w210,w12,w0,w10,w5,w51,w208],[w273,w12,w0,w10,w5,w51,w208],[w12,w0,w10,w5,w51,w224,w208],[w221,w12,w0,w10,w5,w51,w208]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 358) (nx := stop_x_6) (decHints stop_P 759 [531149151095944665,6213652135640811359,7114177440046063919,17694444363002851631,2676610852944497500,7562991490536092594,17344173685955818789,1365124592624929046,3398843504387887861,10510380367337987019,825444538063564983,11224183152658268427,13891642156567628717,13887991894059835576,13238543025602346440,6120920418324951472,13333759861225206447,13884826009220464304,13740694431566639280,12735070386971721968,2502491487145537726,2806803279473486694,5420964214265494347,13742378831598836956,5598281594136849196,5600029453222745307,15326052026828043227,5619167497724585204,950641344499954143,1202656625402016977,13910224468979806541,8714949066273909790,17928590861578477048,11309162054586748746,1432295178951984097,9869550042437615616,7418024600350011176,279561694044195151,7846780525910256,2173918909570198256,2441269521964739279,7377326038032019294,10074361017130747873,5905661120987919647,611512944712163576,12889472489254422960,17442310994498420747,17909614742670569420,9851897446934837444,13122196747150998459,8037441787312937857,13452727882286344948,13526714015256980225,12874626894677469883,12370203979575637937,15532894490057370931,17117598854039984894,760842795420970877,10183200400074190973,18090912401543113597,17465486758330076628,15635529392747154940,8897961639336327378,12323654738279839259,17504663454272392731,13454424424265722872,8859401504976646586,13459764155141257359,214325244682042106,3434842373820951468,10187669783364753136,17137586716924222208,18402235731850472363,1955168197793482525,11212646935512710011,8205483460894871432,13641310619122029299,3699458554627820538,17447660680536805618,2157806925928949533,12725779256621469575,16078460564280381945,2280824659891517809,2238836273944403441,439975810311791025,16117013077740624811,17416171649404419185,6265258231759350690,14608184754246962978,16078601819935188730,180291055217]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2 : List (List Nat) := [[w12,w0,w10,w5,w51,w176,w208],[w67,w12,w0,w10,w5,w51,w208],[w220,w12,w0,w10,w5,w51],[w40,w0,w4,w5,w36,w51,w208],[w0,w4,w5,w36,w51,w232,w208],[w12,w4,w7,w5,w36,w51,w208],[w30,w12,w4,w5,w36,w51,w208],[w12,w0,w4,w5,w36,w32,w51,w208],[w25,w12,w0,w4,w5,w36,w51,w208],[w12,w0,w4,w5,w36,w206,w51,w208],[w12,w0,w4,w5,w206,w51,w208],[w253,w12,w0,w4,w5,w36,w51,w208],[w253,w12,w0,w4,w5,w51,w208],[w12,w0,w4,w5,w36,w51,w55,w208],[w12,w0,w4,w5,w36,w51,w176,w208],[w12,w0,w4,w36,w51,w176,w208],[w67,w12,w0,w4,w5,w36,w51,w208],[w67,w12,w0,w4,w36,w51,w208],[w220,w12,w0,w4,w5,w36,w51],[w12,w0,w4,w5,w36,w51,w287,w208]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 358) (nx := stop_x_6) (decHints stop_P 703 [16326945506299400786,2157367016928192081,372760096745327384,5815588750980613381,16653733384344986079,11466789302650572715,12943105093809152547,13151037625690950432,447811854843099056,12799080736165514187,2429612497816908330,13484521619932697291,18433158213979037938,3594210199712454429,13237059192423177009,1016477745313165537,2248440910605005537,4849126873876247619,2161644081965555507,18101517073131937719,16081218141805742080,9430603526368049537,7406202565295178208,2161359566633611647,16161714683411292392,2172531149397291025,17920406284982620779,1780813806080571677,17169978250007007,1084947356026158064,17569021351205732361,14110256820919429405,16117324977427838650,10446730089398073489,18055458229830289679,17523490720713744272,13334933082027833629,10128874364919148977,4407667254285581595,333126197049064509,6624799268510482619,6481259840517602411,13526500441284714975,10511148771298950078,11664071508882872277,11664071364550179026,9596980567661902611,5758726737608614367,15553135760148930046,15112069027532193027,17210469518995496440,17099032684860925168,15053242649840315789,10206241061500080819,15465274210147843453,11664193421278099672,2159123677946181849,11664176916269468618,9358228499534952381,5709836398550274812,11218732472841762039,7633788550047411995,18420249739475164141,1088599503613397789,2160744716255163355,17569627430736039705,4407368124232187218,2159281592952009183,1004618943818960699,13006640962686336840,12817074218043383281,827523033032146773,13125331124860989919,2460416415192969400,13452779175628644735,5787789580452355872,17915846330495917824,13153830466252577565,8931441932668286568,7737724148630204939,8609748665219377954,8931236222972652445,3364794418128953618,18212194864869315039,7131653087569091101,1463139629533213151,12890552454851269422,2157705488488416325,8871511907880606634,6895505668206100407,802714243388781023,1423664197898345970,123]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_3 : List (List Nat) := [[w12,w0,w4,w5,w51,w287,w208],[w286,w12,w0,w4,w5,w36,w51,w208],[w286,w12,w0,w4,w5,w51,w208],[w255,w12,w0,w4,w5,w36,w51],[w255,w12,w0,w4,w5,w51],[w40,w12,w0,w4,w257,w5,w51,w208],[w12,w0,w4,w257,w5,w51,w208],[w273,w12,w0,w4,w5,w51,w208],[w40,w12,w0,w4,w5,w51,w207,w208],[w40,w12,w0,w4,w5,w207,w208],[w12,w0,w4,w5,w51,w207,w208],[w12,w0,w4,w5,w207,w208],[w227,w12,w0,w4,w5,w51,w208],[w40,w12,w223,w0,w4,w5,w208],[w40,w0,w4,w10,w5,w51,w208],[w40,w12,w4,w7,w5,w51,w208],[w40,w12,w0,w4,w5,w32,w51,w208],[w40,w12,w0,w4,w5,w51,w55,w208],[w40,w12,w0,w4,w5,w51,w176,w208],[w40,w12,w0,w4,w51,w176,w208]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_3 : LevelN true stop_T 7 stop_d_7_3 := levelStep_fast (nl := 358) (nx := stop_x_6) (decHints stop_P 744 [6598300447087452754,18026680832480139765,17417318732941384733,16078063833421343773,8943569081008698049,2159676298704419595,14636118942059055929,13969993361388336687,11249413185310433896,2159676582098153951,16342192745788584492,17339386106743430641,2158964923200162658,4691429326480453916,16074633360900535009,18356306926988316049,2207291067439636359,2161657116846923249,5599133358320901948,1958522340371025332,4953418707620297723,11664300075314963596,9796650665000011763,13249518333509762043,13970073813735881145,991319057876393467,2012525862462389659,13745513397140397037,13248072368053356985,13319037142445840825,16139808118633339753,2157707696075747537,12751579186939944733,13751375026985284280,15122873272636062394,13238245036609943220,13294883089627721969,3705157501767302075,6399486593835160255,2158749293034035632,2158848661228181656,5899918586001779628,2788384899752648533,2158778210831900149,2356239172761881485,2503757872363593509,2789235401664374318,13455944221400040021,2157701808135205456,13125377372417104892,801836906958261096,16092809890934491931,9358289077106573009,16092859357000258857,1017236158018379729,6637775842205567829,4476003822038113387,16192444018403384843,16275757452692760242,13236559957620537012,2553362996462821815,13526716197908719282,15568483788301710139,17779017118939207349,2157889571606438485,2158880546156564350,13527553059241942414,9259405365938700787,1953325892245592859,7862711423912754767,17717688618555396575,3316531255860887069,11393535749312995483,12817571897103296667,14852304093676561658,1946609552566641119,11212815310757151199,12441909486305155867,18073472508080893696,3426709312664239389,1986361278948969971,269945154191423920,12424176596127178526,3526846265725533112,1989322138541162271,16098132200563649387,12717582735227812321,14780244108143957433,5192077248879881099,13072631538317451743,7753798558309314344,2159112226848053003,2934291251309174557,7053363780257785122,2157229741180853750,17370579524879977247,77597]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_4 : List (List Nat) := [[w67,w40,w12,w0,w4,w51,w208],[w0,w4,w10,w5,w51,w232,w208],[w12,w4,w7,w5,w51,w232,w208],[w30,w12,w4,w5,w51,w232,w208],[w12,w0,w4,w5,w32,w51,w232,w208],[w25,w12,w0,w4,w5,w51,w232,w208],[w12,w0,w4,w5,w51,w224,w208],[w220,w12,w0,w4,w5,w51,w232],[w12,w43,w5,w51,w208],[w12,w27,w4,w5,w51,w176,w208],[w220,w12,w27,w4,w5,w51],[w12,w295,w4,w5,w51,w208],[w30,w12,w4,w5,w51,w176,w208],[w220,w30,w12,w4,w5,w51],[w12,w0,w4,w5,w51,w176,w287,w208],[w239,w12,w0,w4,w5,w51,w176,w208],[w239,w12,w0,w4,w5,w51,w208],[w12,w298,w4,w5,w51,w176,w208],[w180,w12,w4,w5,w51,w176,w208],[w67,w12,w0,w4,w5,w176,w208]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_4 : LevelN true stop_T 7 stop_d_7_4 := levelStep_fast (nl := 358) (nx := stop_x_6) (decHints stop_P 765 [7710270775516096139,13164815418749530386,18294148544422684344,845476823220298404,2268490216997104,2159492952103979023,2427970503562497855,2158560257291002290,12806180947392770655,7417955346332723377,9290926688262095126,229405606921798111,1981849608879283696,11595300159769932591,10511176100595432108,17428808457094307323,9291410982749450249,11677694127210725616,17874514000592480271,1081443482123305114,9628557530829485506,13526562232929337871,9159748023217151883,12766563510602858736,17428693127950966263,2460389422779016893,1103651355642593503,2172158965162156728,17374868799390924651,12762939598908358429,18102134116523382705,2157532563371848001,5328286103817543977,16076500693924388340,18100180066992504817,7884411657027313681,8893321805430784735,13174913485327002491,12971175598221176310,5787229247713556150,7734178107368680949,13115290628535604616,9800641670821051078,7735795432899445007,13527608794451346143,5226352320453943174,8901286107347269704,9530891937838905272,6576525273851004132,9549237065087189727,13284354349499898756,34971095704576005,12682183871314577840,16699927548883706098,13243682288108375538,2376129056861697225,1111142328289688731,7723247575833372610,1085632383871791817,6248110257050400433,14317731577579544325,16289381380352492229,8973065722511340976,15819135072255863739,14475123749349260168,13847989298665326535,13277893866725684664,14668043101035791797,16103895650841387511,16282123300811295473,13284358577475805688,18254709829560033061,860238040705736178,17765390680870359775,2648643636494796829,2157807920636571125,12254626613541163596,1963901434527161131,12805460327506950326,2158652346003992752,1359856351922037272,17344781990195230038,9308365406767247661,3311812241431817045,12443777800556699537,15072968574890676959,3314107125062816015,17370256206850935793,8927557226556490285,11093788614687007455,13740576277095197740,2160516018330934782,1237915248585168159,1152125854069566508,18435327715883232754,11304872685724443181,2513845104651984860,11500341231496366933,5921660354110303731,2512957112469299935,10055248731176680370,15428403]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_5 : List (List Nat) := [[w220,w12,w0,w4,w5,w51,w176],[w231,w12,w0,w4,w5,w51,w176],[w231,w12,w0,w4,w5,w51],[w67,w12,w300,w0,w4,w5,w51,w208],[w12,w300,w0,w4,w5,w51,w208],[w317,w220,w12,w4,w5,w51],[w302,w220,w12,w4,w5,w51],[w220,w12,w0,w4,w5,w51,w270],[w67,w33,w0,w4,w5,w176,w208],[w220,w33,w0,w4,w5,w51,w176],[w231,w33,w0,w4,w5,w51,w176],[w231,w33,w0,w4,w5,w51],[w220,w33,w0,w4,w5,w51,w270],[w67,w8,w0,w2,w4,w5,w176,w208],[w231,w8,w0,w2,w4,w5,w51,w176],[w0,w2,w43,w5,w51,w293,w208],[w263,w0,w2,w43,w5,w51,w208],[w0,w2,w43,w5,w51,w176,w208],[w220,w0,w2,w43,w5,w51],[w220,w0,w2,w4,w5,w51,w191]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_5 : LevelN true stop_T 7 stop_d_7_5 := levelStep_fast (nl := 358) (nx := stop_x_6) (decHints stop_P 772 [16721292790097206107,2512824002861236447,13969902920305155576,13094535734727204624,8589548599765135813,17418554325419565791,16947906294993633837,1948664371656465643,12817194159370788761,13763808662607830526,17450883556856376816,14389320625834224619,3665802768850731213,17497103436403125744,16937752239549395757,8924740330020604907,18121107412102208379,8866474391374600971,827390245799136123,935354520466819963,8897719213285477499,3313255673498401548,12885308426834686687,2789534872009559999,12837143650373120651,17668429595917560622,7072493537368695597,13598393533688675099,13320481697838315196,17707517911550889405,3412562489453871917,13670918404905163655,6619039923332438925,15820509665317064120,9635484781193312286,13670777667235723355,13320481674796718989,15818831881651916221,10605411666331733432,13670621408622656952,10211856869312224141,6620843124133338971,15815475839838684600,827434374402334587,801213087993541387,13094136440275054859,16076574360931616695,2025269370815626034,14658492576570800923,17985560075045696181,8302792634438348209,8739597442383154681,15217093167713305415,17431519971442413811,907788211567771531,18004279549588443337,18010789884700123949,906227237732284880,8866597534798978683,8866495280299095086,899326273220447355,899326273220447355,899326273220447355,1007979148671565691,10439235152523673401,13236152830898458867,8921903253197140855,14714443119328736286,10606861327320302303,13946288410654396657,14164066068845415361,1080914441116122560,17316605115912704245,8210980073083707216,2123744065374612238,16963709793349984029,3423562591315717099,13383026196832788232,13744624001541746166,18068726337174895302,17807008823670413069,6150610261091999601,5788621201627808479,17600875974214451024,7812430535043743648,3312053868247326571,13172675652164700004,3330054440267724486,8319124009209508916,4847056562401702980,16443841936693084899,3590971809293097777,16461860840354051895,5412565070809150513,3572130591517]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_6 : List (List Nat) := [[w0,w318,w4,w5,w51,w176,w208],[w67,w0,w318,w4,w5,w51,w208],[w220,w0,w318,w4,w5,w51],[w319,w0,w2,w4,w5,w176,w208],[w320,w0,w2,w4,w5,w51,w176],[w220,w319,w0,w2,w4,w5,w51],[w0,w2,w4,w5,w193,w176,w208],[w0,w2,w4,w5,w51,w176,w306],[w321,w0,w2,w4,w5,w51,w306],[w231,w29,w0,w2,w4,w5,w51],[w322,w0,w4,w5,w51,w176,w208],[w220,w322,w0,w4,w5,w51],[w0,w2,w4,w5,w196,w176,w208],[w220,w0,w2,w4,w5,w51,w196],[w220,w0,w2,w4,w5,w196],[w220,w0,w323,w4,w5,w51],[w0,w2,w4,w5,w51,w324],[w220,w0,w2,w4,w5,w325,w51],[w308,w0,w2,w4,w5,w325,w51],[w308,w0,w2,w4,w5,w51]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_6 : LevelN true stop_T 7 stop_d_7_6 := levelStep_fast (nl := 358) (nx := stop_x_6) (decHints stop_P 760 [12222945655524119947,10791408822818579723,12866979996293540956,1783628909620437174,6659482841478728352,10140050123167787810,2480118573296237496,6571280986426684211,1232613778606069171,4847477606686405652,6614938160800701971,10642608124352238587,16999728753699142460,4509826353275246892,16112125284327353099,11071154293616856704,16946021296176206996,3980828824064092988,14755113550199603943,6454563658872927420,12953403425790382110,12947896461147331987,5788585879280393918,3978722323930577232,16102935175336007129,11024868002024210048,4148884315122302144,8596658619787201843,2035001653207462733,12736394754748255244,901896337429151936,935354799662828589,3181272097704635182,14034837955639117093,7721152327456006853,1783630857925341707,3976979029385470766,5130899684504744443,18101574058565185076,5964278505871727564,14033749850833894203,1080113299632342466,15896699106428147063,8319119893426134204,951442833045986931,5461841381361291550,4590174569293958092,8320177881036044110,4379595998250628979,8312462715318122286,14725422461128412471,8295087232255249499,1232613777148547443,16227652730372961300,2035541002566203193,16389570443523882931,11041080935132132210,10633904277851968451,12939848277420854329,16111512713044472628,10715211486385293968,18118886835865444171,10993532561262202260,14829988299999030777,5424812013497214104,16468780434936556356,13334582140916904143,2792341644218591]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_7 : List (List Nat) := [[w60,w180,w2,w4,w5,w176,w208],[w220,w60,w0,w2,w4,w5,w176],[w231,w60,w0,w2,w4,w5,w176],[w220,w310,w0,w2,w4,w5,w51],[w220,w60,w0,w2,w4,w5,w270],[w220,w0,w2,w4,w5,w51,w114],[w0,w2,w4,w5,w160,w176,w208],[w231,w50,w0,w2,w4,w5,w51],[w220,w127,w0,w2,w4,w5,w176],[w231,w127,w0,w2,w4,w5,w176],[w220,w127,w0,w2,w4,w5,w270],[w0,w2,w4,w267,w5,w51,w176,w208],[w298,w2,w4,w7,w5,w51,w176,w208],[w298,w2,w4,w5,w51,w174,w208],[w298,w0,w2,w4,w32,w51,w176,w208],[w25,w298,w0,w2,w4,w51,w176,w208],[w298,w0,w2,w4,w5,w51,w261,w208],[w266,w298,w0,w2,w4,w5,w51,w208],[w67,w298,w0,w2,w4,w5,w176,w208],[w298,w0,w2,w4,w265,w5,w51,w176]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_7 : LevelN true stop_T 7 stop_d_7_7 := levelStep_fast (nl := 358) (nx := stop_x_6) (decHints stop_P 401 [5963545652215304901,4308193870586495685,2025741314195656563,16659720851955059467,16101280785219784179,8140233288739224386,1012196158326217884,13550219177440972011,8350830515883613708,5569567634706691287,8301458220333679327,16102466347827676411,16360182295307976258,16137573905727190897,3688748887607291986,16253934446636563257,2284331287475623092,4304483991691797793,13126650861245834162,716271149302620339,797677041684843484,12777520344211393292,863296926430311120,13345023297437174540,10439074839250727136,795785881686421693,11033268853320761033,877652081530108685,846950568670473739,18139541753463617804,15047180422917174267,18089564479618412720,807042293856930811,12740877756732983051,17690471387492307424,14682778577694115117,7290763269963559634,16112922601523639717,11024900918414497874,5971660529324350764,16109707878266696404,3312031118234351442,17996554616331615393,3310194429483062573,16070316111981129045,8140748027455405330,669864924943]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_8 : List (List Nat) := [[w220,w298,w0,w2,w4,w5,w51,w176],[w298,w0,w2,w4,w5,w176,w208,w326],[w298,w0,w2,w4,w5,w51,w299,w176],[w231,w298,w0,w2,w4,w5,w51,w176],[w231,w298,w0,w2,w4,w5,w51],[w0,w327,w4,w5,w51,w176,w208],[w328,w0,w2,w4,w5,w51,w176],[w0,w2,w4,w5,w51,w176,w329],[w231,w330,w0,w2,w4,w5,w51],[w314,w0,w4,w5,w51,w176,w208],[w67,w180,w0,w2,w4,w5,w176,w208],[w231,w180,w0,w2,w4,w5,w51,w176],[w25,w0,w331,w2,w4,w51,w176,w208],[w266,w0,w331,w2,w4,w5,w51,w208],[w231,w0,w331,w2,w4,w5,w51],[w231,w332,w0,w2,w4,w5,w51],[w67,w333,w0,w4,w5,w51,w208],[w67,w0,w2,w4,w334,w5,w51,w208],[w67,w0,w2,w4,w335,w5,w51,w208],[w220,w0,w2,w301,w5,w51]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_8 : LevelN true stop_T 7 stop_d_7_8 := levelStep_fast (nl := 358) (nx := stop_x_6) (decHints stop_P 436 [16136729462380273887,11280379418825235856,11077900680508113119,13916931934716206092,14182043872058412176,12736391611584810816,14487003632604410048,12736408104443366848,13891648291741941959,12222945655522898123,3196594499357124130,801844319603534114,13740685979071089425,14173032264993906126,14487530936021683346,4389651037963864464,5773155945582557675,11032688554228602192,13333915884947565500,15897078561768533692,13891088385089063196,15045330913992949936,2705269247852712130,14558454402641176094,3310746908842377922,839127424870523557,10091358598970020018,2512908733976499121,17348089838760335810,15424432873196499501,13675474033914983090,795743005025831824,833362540591188748,833370418952473579,12759719049098497019,15040827451804528832,7072353510427955378,7719834326910372512,13295238221720771602,13849451122700569531,14284500602883130315,3331179189020308427,8319124009209508916,5598893769914047300,3765886987651965763,15398323567265001956,472881]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_9 : List (List Nat) := [[w220,w0,w2,w4,w5,w51,w336],[w0,w312,w2,w4,w5,w51,w270],[w220,w337,w0,w4,w5,w51],[w220,w338,w0,w2,w4,w5,w51],[w220,w0,w2,w4,w5,w51,w339],[w220,w0,w2,w4,w5,w339],[w302,w0,w2,w4,w5,w51,w270],[w340,w0,w2,w4,w303,w5,w51],[w220,w340,w0,w2,w4,w5,w51,w55],[w220,w205,w340,w0,w2,w4,w5,w51],[w0,w341,w2,w4,w303,w5,w51],[w220,w0,w341,w2,w4,w5,w51,w55],[w0,w2,w4,w303,w5,w51,w270],[w342,w0,w2,w4,w5,w51,w270],[w220,w13,w0,w2,w4,w5,w51,w270],[w220,w311,w0,w2,w4,w5,w51,w270],[w220,w3,w0,w2,w4,w5,w51,w270],[w220,w0,w343,w2,w4,w5,w51,w270],[w220,w0,w2,w4,w5,w51,w304],[w220,w305,w0,w2,w4,w5,w51,w270]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_9 : LevelN true stop_T 7 stop_d_7_9 := levelStep_fast (nl := 358) (nx := stop_x_6) (decHints stop_P 476 [5742964956126977348,5422687187520054388,8304553682693606173,13238125307513780151,18122404685408165751,5971708432270770628,15795209325397292098,18102134113232452403,4842553352876265905,12924023831399871283,4846993838691433679,14755113550199603687,8302306418367935676,8897981679951639326,1288261779275873479,13602204332027394329,8422851951271034052,8590395782823523187,16414625814386799483,8589979451955311474,13602475454495842515,16102464143322725573,5971616767867336352,15554161610116151229,16392113139220749937,13020808916174747059,3709694290623247156,4846792266458280795,1006397118259713075,15624312799424995285,15047059312584471736,17929059801629251000,3310375580168845172,18325955155549413283,17667046120198497325,2110814354735846111,13814158219103653195,13021513732586779076,18099172082053395892,15125193644074465275,3797862108842225872,5531578629914670259,5580460556527041484,5554187741693686556,13344375432231390705,3665733409410191568,2130643752121019899,16120453840091302733,30725300]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_10 : List (List Nat) := [[w220,w305,w0,w2,w4,w5,w51]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_10 : LevelN true stop_T 7 stop_d_7_10 := levelStep_fast (nl := 358) (nx := stop_x_6) (decHints stop_P 32 [3255290120265997387,13351797737248604980,16123781619922547903,8169568724963906]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7 : List (List Nat) := (((stop_d_7_0 ++ stop_d_7_1) ++ (stop_d_7_2 ++ (stop_d_7_3 ++ stop_d_7_4))) ++ ((stop_d_7_5 ++ (stop_d_7_6 ++ stop_d_7_7)) ++ (stop_d_7_8 ++ (stop_d_7_9 ++ stop_d_7_10))))
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append (LevelN_append (LevelN_append stop_l_7_0 stop_l_7_1) (LevelN_append stop_l_7_2 (LevelN_append stop_l_7_3 stop_l_7_4))) (LevelN_append (LevelN_append stop_l_7_5 (LevelN_append stop_l_7_6 stop_l_7_7)) (LevelN_append stop_l_7_8 (LevelN_append stop_l_7_9 stop_l_7_10))))
def stop_x_7 := toC16 stop_d_7
set_option maxHeartbeats 0 in
theorem stop_n_7 : 201 = stop_d_7.length := by decide +kernel
def stop_d_8_0 : List (List Nat) := [[w0,w2,w10,w5,w51,w208],[w0,w2,w4,w5,w36,w51,w208],[w40,w0,w2,w4,w5,w51,w208],[w0,w2,w4,w5,w51,w232,w208],[w30,w12,w2,w4,w5,w51,w208],[w12,w0,w2,w4,w5,w51,w176,w208],[w67,w12,w0,w2,w4,w5,w51,w208],[w220,w12,w0,w2,w4,w5,w51],[w12,w0,w10,w5,w51,w208],[w12,w0,w4,w5,w36,w51,w208],[w40,w12,w0,w4,w5,w51,w208],[w12,w0,w4,w5,w51,w232,w208],[w12,w27,w4,w5,w51,w208],[w30,w12,w4,w5,w51,w208],[w12,w0,w4,w5,w51,w176,w208],[w67,w12,w0,w4,w5,w51,w208],[w220,w12,w0,w4,w5,w51],[w33,w0,w4,w5,w51,w176,w208],[w67,w33,w0,w4,w5,w51,w208],[w220,w33,w0,w4,w5,w51]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 201) (nx := stop_x_7) (decHints stop_P 1735 [121841132813868509,1945572747678129966,11592034963003150045,7017090246744340075,3256036543502217654,4549111788193708575,12806090067344003828,12391901078141120785,12389405529836552880,3344098157167383520,7538857043910092331,16865404293935948078,16090022169177312061,4461393717823930016,4556681820315721234,4581201033727041829,1492012074726323150,16234104057585680145,12708989247556692737,1006207868596530018,4262206572268907291,14009690304294120556,2190071999505871798,6874443572257423456,11199497477887573600,13987637950042468971,4474113003665209334,13033464660471710182,12698896593442243048,7111429441301231794,12891144358349299502,16105138239956543074,2443399270582252208,2166834718363742795,1307947026073394827,5409360497543511838,194422372110217953,11529402670819312314,657327899970010206,698058271848316734,427842424161722112,13240583437046239232,2376129056861697225,7770945830380076187,2675955943952859663,2598345135208271646,4290725340447858578,17953079000892083003,2355951047243343587,9175311227405280523,839709814644824253,10073757222709759781,13606137700902547998,801836634867458658,4679719464789406735,17505686265042799499,12804209522875912075,4352203139614213104,765724253309631474,3110697800778708578,13308618551023744610,12834006096507770104,1125093496501247532,4281915140904043046,12883563982907739019,13167606900648316716,12826518495513488574,1108160192616458422,17370796678962280630,1246850917678019047,3599254728317017793,1446213480389221915,1262682585306962705,1231240890726789403,1243305831949078807,1964750261936319508,3598687380531368676,17010411082119584529,12907064864427393297,18428643583102497265,17502692511056902130,7356097168041534984,13110787871798648091,5699571066670789088,12838342308657083123,1275316882259423505,459843326522396433,4248693453212547558,17933586535251579622,17294579033824211189,15046311950298254069,4412668706245385459,1314214304005000987,17766521264738297374,8037554335380279830,1779622208195224818,3593616930899079601,3098586698299284251,1989230982476070955,7041862143612483791,12654256712597418598,12793472526643033782,17910646807291702801,10011511756703458824,8042021564935747808,2441278336537115061,8350000880084646223,7665015473872200673,16612484399524720446,2200983641308983297,10028118584635996336,1133490999545364619,3084721318672446712,5702157361504920091,7356752166253784870,12682614705543571638,13617212941718958082,11596769186304533472,13442982078911839086,8033149746071671030,12259352029018661369,6818450568748117199,14533316060333647663,1139541480685133572,14535009033514369148,7745236854030457268,7740406793235774063,14796522419271486543,2598345136471601869,16769803663607395727,14943617545173896017,1099147737220434685,3193837802677866324,986012939350227567,17493580396963584556,4680382598880490800,1958254996415057709,4680382522142553103,13506047390044204299,12735175953038226152,16767762929649383608,17848626357294133424,7069257049405574960,13124737723660394975,17418182606926298380,13506047390319976032,13391372917169830360,15417527004714564785,7719573732823464402,18210818475577358735,7767475022212763488,16990707603336842173,6986789041545661419,2205952976457437085,7744450732235886219,4718500351449880427,17416766625213080031,14392817743094840113,12770224058347088961,13945098765258011121,4734162006443159985,1953514731448072559,17416298385634341663,6394219889282718769,15406090130822448589,6690426399216065750,5964222058875702733,12179260980967320665,11498466950738750469,15188424298902167449,17987266520851002054,9364911905793059993,16112804616419680109,9365790647096678576,10019937559840878607,17405020551386767213,17852180459689589139,13596895105772099851,12821972078093470898,4585784958906941339,18221158930642819514,12823924207854416305,18208070660343790769,7911418255691991808,1138004361898323403,13676233376200851696,13676145413928500683,18095197925253561803,18032251837995773347,17879129363354165169,12823914137706786280,2264609084875438879,8897781271282613064,10662215474614237108,4868636920168036671,14189803133622751212,5136152271629118542,16126401579994543943,17868303904358058928,14605]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1 : List (List Nat) := [[w8,w0,w2,w4,w5,w51,w176,w208],[w67,w8,w0,w2,w4,w5,w51,w208],[w220,w8,w0,w2,w4,w5,w51],[w0,w2,w43,w5,w51,w208],[w0,w2,w4,w5,w51,w191,w208],[w27,w2,w4,w5,w28,w51,w208],[w27,w0,w2,w4,w5,w51,w176,w208],[w220,w27,w0,w2,w4,w5,w51],[w0,w318,w4,w5,w51,w208],[w0,w2,w4,w5,w28,w51,w176,w208],[w67,w0,w2,w4,w5,w28,w51,w208],[w220,w0,w2,w4,w5,w28,w51],[w319,w0,w2,w4,w5,w51,w208],[w320,w0,w2,w4,w5,w51],[w0,w2,w4,w5,w51,w193,w208],[w0,w2,w4,w5,w51,w306],[w29,w0,w2,w4,w5,w51,w176,w208],[w67,w29,w0,w2,w4,w5,w51,w208],[w220,w29,w0,w2,w4,w5,w51],[w322,w0,w4,w5,w51,w208]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 201) (nx := stop_x_7) (decHints stop_P 1409 [2964162591866794578,7184281686180510572,3392039973832069730,14218640631553723176,2669406192782345506,14034837955516181346,17469658817543414469,15428752541721168870,7747020650256108555,3110686250997285618,16641405125279741382,2934291742748105746,2466683022248585887,13534103179728171579,12248277832475335868,1256910089699387122,1672860630063988147,18378927575724684049,1230803288175456752,2022424298095317271,3689630363807728353,14770460372604502855,850898922031545292,2255354516514542590,7814307624297831927,17780336533269425581,1870901290546982001,1005956849162087532,2296900681207767052,17492508903072772192,17495289449434319885,12880507001448901648,11253559973584436164,7786995110881181967,17997423216615996362,703249696233888781,11289698510502432512,5448384326229838748,631595402000378336,7753875413629796862,13381542171139949290,7752587677777967550,13742373530420819639,16080090728514279102,4274695879070666865,1581149757312973883,6172453016301080053,385631721356612223,17992583766809769221,1107059735121586983,7767474015649635441,12835014806173903851,3797452724025342686,12917242112196692791,3978703905100094261,15295547134066299716,3982109282165529073,17601224322900418372,8373111394068087702,4847053955155641155,2115316727560909598,12024719540558918515,11190490553504539616,8205314297043403340,1545261467413454323,10400380307967126574,16110107713100947616,873422749078557553,10791401895154719775,16816996896711453788,4280422903735104433,4268181340167582640,13218592244987130041,14540374397625015248,18167240152140536989,15052091837081043137,13663038209613445115,16999697074577198013,17491214721881369660,15841929300481654016,3691994280933173753,13695338427925183803,3707367639880743902,15129688429039137849,4842552911289676659,10706239614109561911,4522554237021074579,8329751972815563921,3765905169077990219,14089262907877259577,3115484561290181537,12818586741318036412,12952575745346225337,5448263237124270755,14752029539143020522,4380802644156742835,5520089999506902219,5520089998161562779,2734744655825419324,9736211510673334172,11259538501496773788,14175301605381485708,16905541705238551625,17618913639937978383,11190490160859116674,8205467590626941772,265817796796873431,3100168350288853760,4362877479628292576,13898034006407822524,16121914757631753160,16085798541288261824,13635558507804871025,4357726181215417290,14682790317405094111,14466627205548198851,14748178234591806651,14609923261342809287,17845264998059603836,10439190792554125581,17664615641528530809,16085824024484363277,11113541392552778097,2158584676891624714,385390177386452391,5787219344104229381,13550761429404749305,14703683002632344521,11321940151272852377,2737260352744847561,7799279133706422944,11280545769796156571,13898050368093473739,13597426911591128253,17057274997798288563,14525171767455954610,17009520143416912947,8319119669411132227,1388308339459831607,3767053603597399220,3761689052271359047,4836377006079951683,18162450789274084404,7362093710470864844,5520232310632243894,16078379713931922587,16278012302855687537,2]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_2 : List (List Nat) := [[w0,w2,w4,w5,w51,w196,w208],[w0,w2,w4,w5,w196,w208],[w30,w0,w2,w4,w5,w51,w176,w208],[w220,w30,w0,w2,w4,w5,w51],[w0,w323,w4,w5,w51,w208],[w0,w2,w4,w344,w5,w51,w208],[w177,w0,w2,w4,w5,w51,w208],[w220,w0,w2,w4,w5,w51,w58],[w0,w2,w4,w5,w325,w51,w208],[w0,w2,w4,w345,w5,w51,w208],[w60,w0,w2,w4,w5,w176,w208],[w220,w60,w0,w2,w4,w5,w51],[w0,w2,w4,w5,w51,w114,w208],[w0,w47,w2,w4,w5,w51,w176,w208],[w220,w0,w47,w2,w4,w5,w51],[w0,w2,w4,w5,w51,w160,w208],[w50,w0,w2,w4,w5,w51,w176,w208],[w67,w50,w0,w2,w4,w5,w51,w208],[w220,w50,w0,w2,w4,w5,w51],[w127,w0,w2,w4,w5,w176,w208]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_2 : LevelN true stop_T 8 stop_d_8_2 := levelStep_fast (nl := 201) (nx := stop_x_7) (decHints stop_P 1545 [11797929347428698090,6252675192407246142,14294266876156902341,11265971260484899515,5497940336420015259,5497852375496235931,5520089998156385179,18435146161451724029,14105221615998495765,13871614122015919609,10159430869974887081,16882759283145117340,17795300291020498119,14234857454158436037,14534463675746798009,17665922338395572660,2159696751787744277,14022411042263178264,14041504416386370962,3025225720525935298,5184908898959305772,12032913606546594827,3431919205498560044,14035291248987035329,15474322907978712514,14541769938784710895,8321681090911433463,8319053630128010419,3976523385524302659,14117918928071505719,14725446138188470094,16102370003479386995,18166526333115297921,5130852818547051892,14137982803969848268,12902039787643558732,8319217631326057909,10037971616227812022,5520090000607272990,16077307410873654923,766957644908532353,14180071516449842106,13165829494422288820,17617818919111149234,13382093069096128327,14534460376943477956,11173705230379825588,7798845848509193195,14318269998203602608,9181732383525226168,8554226212710827700,13405644961558368107,15184215543462378403,12271072164132395877,13347327916308708250,11280553352666839236,6722850636970636471,6743535013026422171,5520089998161581529,17959313643935583387,10920269895211891767,8305608459710925980,8319119501706097523,16414573031449654387,4738282808873698370,4739190073788777676,9135292274324922225,13194646185307501548,8294565347890771764,16868725721625459,12709205453242762160,4399443026533899778,5431890704015341087,2735408170761703647,7058214698859349535,2734743114500538445,14499889689433863385,17641648278466589619,2158588480480562445,6867228116605963352,2163364853795050434,3100169783009607739,7754638564932987756,14318270076046765131,6851663705768642230,7710169978371489745,13172987591037578299,13166492007527659187,18261088331159226036,16963770579036892012,6149329824402598891,17934931674385065306,16534998992906872267,14696033658195853359,14696032571565984959,16704096879263849516,18142699282709097456,13782221889476721933,8991310272194824003,2053166424362384911,16088181762103043324,4916229042409326800,12558517218700641396,2052736329602163740,2049911869931310332,14800527112515217148,7112984999005836006,16079173255173880862,7790701656224246224,2167271744047557410,16234155139896476127,2667544011334821042,2460007401012406562,2957493532412683189,12352409189079966354,12835939684635769529,13333769861251642000,2216135028329618128,1563693761939902795,4473222393664598801,12817583413191259156,1233635642560290068,16279405565281337823,2160379500768927426,16167956127363103579,2189512918795444335,5417315577871744188,2458422395417726450,12842896911268454783,1491502256444218898,14775732181696400174,4260994526194770642,13125226073098008123,2512179494574535602,2460378291083874059,3139772187681300009,16117145827224293899,833887975775546576,2198283333898670258,7359105864064510991,13169592619118586667,14637089073422045738,17482180803153767602,2453875904240302848,16943222542644153757,17369565116921988034,2121736513361607949,1233906093597462999,1229712818829529364,2022416197800956235,13915779670458057185,15051276225841926430,13065599132387753905,7806186576742260963,13052202283241223506,14795132170142897440,2500995693852042578,16203841255336891061,11077762228666032017,11465613857081134012,48518848692]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_3 : List (List Nat) := [[w220,w127,w0,w2,w4,w5,w51],[w298,w0,w2,w4,w5,w51,w176,w208],[w0,w2,w4,w5,w51,w176,w174,w208],[w330,w0,w2,w4,w5,w51,w176,w208],[w180,w0,w2,w4,w5,w51,w176,w208],[w0,w331,w2,w4,w5,w51,w176,w208],[w332,w0,w2,w4,w5,w51,w176,w208],[w67,w0,w2,w4,w5,w176,w208],[w220,w0,w2,w4,w5,w51,w176],[w231,w0,w2,w4,w5,w51,w176],[w231,w0,w2,w4,w5,w51],[w67,w0,w175,w2,w4,w5,w51,w208],[w67,w346,w0,w2,w4,w5,w51,w208],[w67,w0,w347,w2,w4,w5,w51,w208],[w220,w67,w0,w2,w4,w5,w51],[w317,w220,w0,w2,w4,w5,w51],[w220,w0,w312,w2,w4,w5,w51],[w302,w220,w0,w2,w4,w5,w51],[w220,w340,w0,w2,w4,w5,w51],[w220,w0,w341,w2,w4,w5,w51]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_3 : LevelN true stop_T 8 stop_d_8_3 := levelStep_fast (nl := 201) (nx := stop_x_7) (decHints stop_P 1695 [13912151487498219793,1004534580160303390,18165583556513960238,12817597556835089659,13902912538776702740,11403468170062819601,944751100238621713,18229178408165892319,14969899877826034684,3265833068142077279,6177877914823144373,17676828293576020917,6612789843327931866,5788621201808947486,16081343946828144464,1221741625813944209,2157522588878344671,16111942113210523561,11239240371479772305,3214543163227896255,3218285142187005273,2957209061299934553,3255078428969913753,11067067877316281049,7430368998939267967,15896752928434288543,11284104151817571785,13570002245976695263,10889127502122930901,816605215587654293,10439226633442185999,13589942539032790367,15337513866491433929,2158589379296074900,17450495112716589370,4263832614955993629,13054855581121361211,3173679411124065203,5964341636403754815,1006935610633609148,3182939880438453753,7638053699739987036,11491487090151460605,10150104337230129607,2472564509922120348,4268050406235624082,801836633878647330,10548112957142608169,2927867160895660511,1203036774582067858,5931831842222870705,17450339776651313698,3301383765773488663,2472564509922881714,12365402202310845990,2357961007699665596,12802077810487922955,14319571826603932758,3115993122870160211,17388234799703681899,16203877684601657782,16099129980964703731,7776568028157286801,10860877698734881212,1006954102957763358,13167339606439803198,7740410886673055422,8555395352835307191,3528321207844575534,17153960807339508495,8203298997233775345,18430977199266298783,8595534729290128427,18203481261743929629,10947284905395590303,2088821527502363551,11509499401248262941,2025654226882687435,15680079088982873975,17987323881132972996,17422967836602732336,12653405179032047152,13597487951131319807,9358215026674866605,2159912070552482249,11186831286039863098,16111992703872146478,1124389038750407073,13964325084458884044,17992998748959133647,16123396572208675847,14618631346554739866,17926262617538622184,14971294198199519501,5700586242778542321,9190734116776891634,8205431723110168768,1083100110134560972,9358410734365553660,4588355468247482622,2025772092152940539,12280028429887012092,14252967872789745355,14828597381804967619,15471760122752448973,15841058934463837131,15753518504110653691,12955681521980396473,16413021163791235539,7767302857106903857,7799227456659942603,14644699095073365564,13592391214102786763,12953394576434117084,13230798040907690940,14108861450324193516,67778067202958278,14605190250438730418,17739420700561290947,17447731256695136610,12948412925438253597,2480122005662446115,8320156478334026475,3978699599683269811,3971109940494709595,9134404440188991284,14072442010621135665,3869567585092071873,12813257381552860727,6571261822526256949,14059213276168018717,1388295346516510577,2157739088014492484,1006347032404968426,3586065944817189758,3590973379370500935,4932412606534071735,8308493993086410715,2180660600750945092,15398751998147048515,4860306725337683377,8590395511842026563,8883195745766858611,5130505093816482627,9134174284656886595,14733302666883820667,2050460832638907571,14180781633180661619,14084780046938228540,8158115986826277356,18018323168661262023,8589690187905610931,2158264219774760319,8319067686771848011,3401822297848509492,13003921487129965303,8308494229568028087,14137982541976779972,12902039787643558732,8319217631326057909,8305556110898902131,4915458229598107583,3767037561340707604,8305846300414620491,3693870079587500868,3765886987652248372,14734403577321042404,2216120967233057247,971002766504881214,4688805149277229341,1491221021452394817,1233635876159951117,14330766348891787595,18118493497523618078,18118227315327152607]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_4 : List (List Nat) := [[w220,w0,w2,w4,w5,w51,w270],[w348,w220,w0,w2,w4,w5,w51]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_4 : LevelN true stop_T 8 stop_d_8_4 := levelStep_fast (nl := 201) (nx := stop_x_7) (decHints stop_P 206 [15525510863656181623,2159400283633290608,2049633775443713483,17354578280957484151,2030698684902135766,5670558721030211580,18094883661898075511,16073061319213897501,16051058921920643473,18166520142990413076,15114607347497770236,8197608911006463153,5440295318679484412,8305513045316541468,12905043011625501555,1114417387864708532,3978705366752937854,8582795958456360283,3869572240763897628,12813257381552860727,6571261822526256949,14084781085020238683,113]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8 : List (List Nat) := ((stop_d_8_0 ++ stop_d_8_1) ++ (stop_d_8_2 ++ (stop_d_8_3 ++ stop_d_8_4)))
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append (LevelN_append stop_l_8_0 stop_l_8_1) (LevelN_append stop_l_8_2 (LevelN_append stop_l_8_3 stop_l_8_4)))
def stop_x_8 := toC16 stop_d_8
set_option maxHeartbeats 0 in
theorem stop_n_8 : 82 = stop_d_8.length := by decide +kernel
def stop_d_9 : List (List Nat) := [[w12,w0,w2,w4,w5,w51,w208],[w12,w0,w4,w5,w51,w208],[w33,w0,w4,w5,w51,w208],[w8,w0,w2,w4,w5,w51,w208],[w27,w0,w2,w4,w5,w51,w208],[w0,w2,w4,w5,w28,w51,w208],[w29,w0,w2,w4,w5,w51,w208],[w30,w0,w2,w4,w5,w51,w208],[w0,w2,w4,w5,w51,w58,w208],[w60,w0,w2,w4,w5,w51,w208],[w0,w47,w2,w4,w5,w51,w208],[w50,w0,w2,w4,w5,w51,w208],[w127,w0,w2,w4,w5,w51,w208],[w0,w2,w4,w5,w51,w176,w208],[w67,w0,w2,w4,w5,w51,w208],[w220,w0,w2,w4,w5,w51]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := levelStep_fast (nl := 82) (nx := stop_x_8) (decHints stop_P 1302 [15955642914516114987,7256633608131959071,17742894107793178470,8002725777247725251,2223963915400032694,1984680661326422043,15051788285669142287,6981342544351257277,6981337745653632555,15932571218496662315,15274555768546516251,1953229565477198731,18289594049419067151,10805971651240123794,12805687511451325430,4584847210204753361,1954264209301743806,15932571218496707867,1984948317994032667,13767252388856524559,4471429562282424,14558459783662930442,5538289331297115124,9366853136829173183,9159921386011488687,10662306838183121916,7261574384240172587,17755069955946466150,7379958189455224333,13126668441994180155,46127424246645474,5486732024360067760,16226117441663406747,12694246700640961777,16173547484579825154,94298174331860145,5404325595942238976,17501194812372807680,11600075963176575218,1133774676698992492,14429370624303388666,17460190051225782262,11538773647585058593,11533488850460477952,12592309794865455150,6956355574688318656,196517525754412026,14535860979987581087,5522744283639368116,5520089998161562779,14006186038572478464,12231934421760740857,13022901294539123259,14175842882864225956,12694246700756814025,12682345517750617602,4251399761991606276,5412767443505382576,16199997480912150603,16203754363463974943,17637080533295822027,14266048162142571729,3373746216533881727,11541497358586350250,340771967977794294,2210527621717146112,12297044558704425787,723391669351718987,774338391086252202,6848198549025982986,10088167620508409600,5520089998161572592,10334719474797333659,10123544367673505475,17926797323354255244,741979721088147570,11574301873311824394,1004367647960925376,196534380772866875,14535860979888696230,13450646395777501620,2178419074652654756,16203842564458735098,12698809115719813324,13460711706507059683,433102213011792820,1319417678786635,12698747640813191631,17717243397697232644,1025414318149131789,16203753676066765280,16090268811165299917,12956639781331455456,5255963414737514723,13141609705512353295,13126694106549857122,1020992643865304932,7257053160518149046,7125457801145181793,14938437825082654251,17446402849954127654,7362846145226370054,17747387291128980998,4278668911784103693,17394673502399126774,3126259779520306957,13145492066051940382,5696787443843031778,3408959995512819199,5701014068132782561,4263508507500097045,5433138787148674603,3390637013216392806,3119699735371714091,12817277779825517238,12948608374171984354,16137791580650403554,8015064962171122672,2178359373826417586,15560411485995268639,17888087645532451855,12956607892676095975,17327874980825996787,1086477188833391389,15019294682910638323,17560220072714004732,17491090670188549772,4557920852521241904,16406682728722793456,12974593381866619121,4679379929723241460,1093877201677562639,4268058903625733107,1084869517121927247,3958911734421066739,12611984079837786431,12686471651336547494,17633298329010634994,13021612097036050229,17781546201397916131,5467642561540423437,18122204456621964607,7809509344113201131,16001041241647480703,17536736530832358106,16406630033701956704,17730391335213457649,16407562786528517941,1025660687586517233,14407261365165340751,10012033852065248966,17075976301558822255,16479901690518720492,12629219021776551873,5040847739638697664,3406111715789943903,18358008832003473348,18225035245274483525,6866658974331457516,6557175496038544564,1034383]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_x_9 := toC16 stop_d_9
theorem stop_n_9 : 16 = stop_d_9.length := rfl
def stop_d_10 : List (List Nat) := [[w0,w2,w4,w5,w51,w208]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 16) (nx := stop_x_9) (decHints stop_P 61 [14122214393980909855,11672537811772022603,4289108201393356095,11469343665181007691,12948611161562411708,12879625517643031538,5461165114127010292,13438710448897965215,17632928718615344307,4930521]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 1971390073245176
def wit : Circuit := ⟨[⟨.and, [0, 1]⟩, ⟨.not, [6]⟩, ⟨.or, [0, 5]⟩, ⟨.and, [3, 8]⟩, ⟨.or, [2, 9]⟩, ⟨.or, [7, 5]⟩, ⟨.and, [11, 3]⟩, ⟨.or, [6, 10]⟩, ⟨.or, [12, 4]⟩, ⟨.and, [13, 14]⟩, ⟨.not, [15]⟩, ⟨.or, [13, 14]⟩, ⟨.and, [16, 17]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 8) (p1 := 9) (p2 := 11) (p3 := 63) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_127108__k13

theorem PEqualNP.Outside.V_meta_127108__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1971390073245176 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1971390073245176 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127108__k13.upper, PEqualNP.Outside.V_meta_127108__k13.lower⟩
