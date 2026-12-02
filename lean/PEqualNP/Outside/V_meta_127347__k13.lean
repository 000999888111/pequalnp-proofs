import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127347__k13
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
def w0 : Nat := 0xff0000
def w1 : Nat := 0xaaaaaaaa
def w2 : Nat := 0xaaff0000
def w3 : Nat := 0xf0f0f0f0
def w4 : Nat := 0xff00ff00
def w5 : Nat := 0xffff0000
def w6 : Nat := 0xaaaaaaaaaaaa
def w7 : Nat := 0x55000000550000
def w8 : Nat := 0x55000000ff0000
def w9 : Nat := 0x55005500000000
def w10 : Nat := 0xaa000000aa0000
def w11 : Nat := 0xaa000000fa0000
def w12 : Nat := 0xaa000000ff0000
def w13 : Nat := 0xaa00aa00000000
def w14 : Nat := 0xaa00aa00aa00aa
def w15 : Nat := 0xaa00aaaaaaaaaa
def w16 : Nat := 0xaaaaaa00aaaaaa
def w17 : Nat := 0xf000f000f000f0
def w18 : Nat := 0xfa000000fa0000
def w19 : Nat := 0xfa00fa00fa00fa
def w20 : Nat := 0xff000000000000
def w21 : Nat := 0xff000000550000
def w22 : Nat := 0xff000000ff0000
def w23 : Nat := 0xff0000aaffaaaa
def w24 : Nat := 0xff0000ffff0000
def w25 : Nat := 0xff00ff00000000
def w26 : Nat := 0xff00ff00550000
def w27 : Nat := 0xff00ff00aa00aa
def w28 : Nat := 0xffffff00000000
def w29 : Nat := 0x404040404040404
def w30 : Nat := 0xc0c0c0c0c0c0c0c
def w31 : Nat := 0xcff0cff0c0c0c0c
def w32 : Nat := 0xe0e0e0e0e0e0e0e
def w33 : Nat := 0x3030303030303030
def w34 : Nat := 0x4444444444444444
def w35 : Nat := 0x44444444cccccccc
def w36 : Nat := 0x4444cccc4444cccc
def w37 : Nat := 0x44cc444444cc4444
def w38 : Nat := 0x44ee44ee44ee44ee
def w39 : Nat := 0x44ff44ff44444444
def w40 : Nat := 0x4c4c4c4c4c4c4c4c
def w41 : Nat := 0x5050505050505050
def w42 : Nat := 0x50505050f0f0f0f0
def w43 : Nat := 0x5050f0f05050f0f0
def w44 : Nat := 0x50f0505050f05050
def w45 : Nat := 0x50f050f050f050f0
def w46 : Nat := 0x50fa50fa50fa50fa
def w47 : Nat := 0x50fafafa50fafafa
def w48 : Nat := 0x50ff50ff50505050
def w49 : Nat := 0x5400fe00fefefefe
def w50 : Nat := 0x5454545454545454
def w51 : Nat := 0x54545454fcfcfcfc
def w52 : Nat := 0x5454fcfc5454fcfc
def w53 : Nat := 0x5454fefe5454fefe
def w54 : Nat := 0x54fefefe54fefefe
def w55 : Nat := 0x54ff54ff54545454
def w56 : Nat := 0x5500550055005500
def w57 : Nat := 0x55005500ff00ff00
def w58 : Nat := 0x5500ff000000ff00
def w59 : Nat := 0x5500ff000500ff00
def w60 : Nat := 0x5500ff005500ff00
def w61 : Nat := 0x5500ffff00000000
def w62 : Nat := 0x5555000055550000
def w63 : Nat := 0x55550000ffff0000
def w64 : Nat := 0x5555555500000000
def w65 : Nat := 0x5555555500550000
def w66 : Nat := 0x5555555555005500
def w67 : Nat := 0x55555555aaaaaaaa
def w68 : Nat := 0x5555ffff00000000
def w69 : Nat := 0x5555ffff00550000
def w70 : Nat := 0x55aa55aa55aa55aa
def w71 : Nat := 0x55aaff0055aaff00
def w72 : Nat := 0x55ff000000000000
def w73 : Nat := 0x55ff000055550000
def w74 : Nat := 0x55ff000055ff0000
def w75 : Nat := 0x55ff555500000000
def w76 : Nat := 0x55ff555500ff0000
def w77 : Nat := 0x55ff55ff00000000
def w78 : Nat := 0x8888888888888888
def w79 : Nat := 0x8c8c8c8c8c8c8c8c
def w80 : Nat := 0xa0a0a0a0a0a0a0a0
def w81 : Nat := 0xaa000000aa000000
def w82 : Nat := 0xaa000000aaaa0000
def w83 : Nat := 0xaa000000aaaaaaaa
def w84 : Nat := 0xaa000000ff000000
def w85 : Nat := 0xaa000000ffff0000
def w86 : Nat := 0xaa00aa0000000000
def w87 : Nat := 0xaa00aa00aa00aa00
def w88 : Nat := 0xaa00aa00aaaaaaaa
def w89 : Nat := 0xaa00aa00ff00ff00
def w90 : Nat := 0xaa00aaaa00000000
def w91 : Nat := 0xaa00aaaa0000aaaa
def w92 : Nat := 0xaa00aaaaaa00aaaa
def w93 : Nat := 0xaa00aaaaaaaaaaaa
def w94 : Nat := 0xaa00ff00aa00ff00
def w95 : Nat := 0xaa00ffff00000000
def w96 : Nat := 0xaa55aaaaaa55aaaa
def w97 : Nat := 0xaaaa000000000000
def w98 : Nat := 0xaaaa000000aa0000
def w99 : Nat := 0xaaaa0000aaaa0000
def w100 : Nat := 0xaaaa0000aaff0000
def w101 : Nat := 0xaaaa0000fafa0000
def w102 : Nat := 0xaaaa0000ffaa0000
def w103 : Nat := 0xaaaa0000ffaaff00
def w104 : Nat := 0xaaaa0000ffff0000
def w105 : Nat := 0xaaaaaaaa00000000
def w106 : Nat := 0xaaaaaaaa00aa0000
def w107 : Nat := 0xaaaaaaaa00aa00aa
def w108 : Nat := 0xaaaaaaaaaa00aa00
def w109 : Nat := 0xaaaaaaaaaaaaaaaa
def w110 : Nat := 0xaaaaaaaaaaffaaaa
def w111 : Nat := 0xaaaaaaaafafafafa
def w112 : Nat := 0xaaaaaaaaffaaffaa
def w113 : Nat := 0xaaaaffff00000000
def w114 : Nat := 0xaafa0000aafa0000
def w115 : Nat := 0xaafaaafaaafaaafa
def w116 : Nat := 0xaaff000000000000
def w117 : Nat := 0xaaff000000550000
def w118 : Nat := 0xaaff000000ff0000
def w119 : Nat := 0xaaff0000aaff0000
def w120 : Nat := 0xaaff00ff00000000
def w121 : Nat := 0xaaff00ffaaaa0000
def w122 : Nat := 0xaaffaaaa00000000
def w123 : Nat := 0xaaffaaaa00ff0000
def w124 : Nat := 0xaaffaaaaaaffaaaa
def w125 : Nat := 0xaaffaaff00000000
def w126 : Nat := 0xaaffaaffaaaaaaaa
def w127 : Nat := 0xae00ae00aeaeaeae
def w128 : Nat := 0xaeae0404aeae0404
def w129 : Nat := 0xaeae0c0caeae0c0c
def w130 : Nat := 0xaeaeaeaeaeaeaeae
def w131 : Nat := 0xaf00af00af00af00
def w132 : Nat := 0xcc00cc00cccccccc
def w133 : Nat := 0xcc44cc44cc44cc44
def w134 : Nat := 0xcccccccccccccccc
def w135 : Nat := 0xcceecceecceeccee
def w136 : Nat := 0xccffccffcccccccc
def w137 : Nat := 0xcf00cf00cf00cf00
def w138 : Nat := 0xdcdcdcdcdcdcdcdc
def w139 : Nat := 0xecececececececec
def w140 : Nat := 0xee00ee00eeeeeeee
def w141 : Nat := 0xee00eeeeeeeeeeee
def w142 : Nat := 0xee44ee44ee44ee44
def w143 : Nat := 0xee44eeeeee44eeee
def w144 : Nat := 0xeecceeeeeecceeee
def w145 : Nat := 0xeeeecccceeeecccc
def w146 : Nat := 0xeeeeeeee44444444
def w147 : Nat := 0xeeeeeeeecccccccc
def w148 : Nat := 0xeeeeeeeeeeeeeeee
def w149 : Nat := 0xf000f000f0f0f0f0
def w150 : Nat := 0xf050f050f050f050
def w151 : Nat := 0xf050f0f0f050f0f0
def w152 : Nat := 0xf0f00000f0f00000
def w153 : Nat := 0xf0f0f0f000000000
def w154 : Nat := 0xf0f0f0f050505050
def w155 : Nat := 0xf0f0f0f0f0f0f0f0
def w156 : Nat := 0xf0faf0faf0faf0fa
def w157 : Nat := 0xf0fff0fff0f0f0f0
def w158 : Nat := 0xfa000000fafa0000
def w159 : Nat := 0xfa00fa00fafafafa
def w160 : Nat := 0xfa00fafafa00fafa
def w161 : Nat := 0xfa00fafafafafafa
def w162 : Nat := 0xfa50fa50fa50fa50
def w163 : Nat := 0xfa50fafafa50fafa
def w164 : Nat := 0xfaaafaaafafafafa
def w165 : Nat := 0xfaf0fafafaf0fafa
def w166 : Nat := 0xfafa0000fafa0000
def w167 : Nat := 0xfafaaaaafafaaaaa
def w168 : Nat := 0xfafaf0f0fafaf0f0
def w169 : Nat := 0xfafafafa50505050
def w170 : Nat := 0xfafafafaf0f0f0f0
def w171 : Nat := 0xfafafafafafafafa
def w172 : Nat := 0xfc00fc00fcfcfcfc
def w173 : Nat := 0xfcfcfcfcfcfcfcfc
def w174 : Nat := 0xfe04fefefe04fefe
def w175 : Nat := 0xfefefefefefefefe
def w176 : Nat := 0xff000000ff000000
def w177 : Nat := 0xff000000ffff0000
def w178 : Nat := 0xff00ff0000000000
def w179 : Nat := 0xff00ff0055005500
def w180 : Nat := 0xff00ff005500ff00
def w181 : Nat := 0xff00ff00ff00ff00
def w182 : Nat := 0xff00ff00ffaaff00
def w183 : Nat := 0xff00ff00ffaaffaa
def w184 : Nat := 0xff00ff00fff0fff0
def w185 : Nat := 0xff00ff00ffffff00
def w186 : Nat := 0xff00ffff00000000
def w187 : Nat := 0xff00ffff00ff0000
def w188 : Nat := 0xff50ff50ff50ff50
def w189 : Nat := 0xff55000000000000
def w190 : Nat := 0xff55000055550000
def w191 : Nat := 0xff550000ff550000
def w192 : Nat := 0xff55555500000000
def w193 : Nat := 0xff55ff00ff55ff00
def w194 : Nat := 0xff55ff5500000000
def w195 : Nat := 0xff55ff55ff00ff00
def w196 : Nat := 0xff55ffff00000000
def w197 : Nat := 0xffaa0000ffaa0000
def w198 : Nat := 0xffaa0000ffff0000
def w199 : Nat := 0xffaaff00ffaaff00
def w200 : Nat := 0xffaaff00ffffff00
def w201 : Nat := 0xffaaffaa00000000
def w202 : Nat := 0xffaaffaaff00ff00
def w203 : Nat := 0xffaaffaaffaaffaa
def w204 : Nat := 0xfff0ff00fff0ff00
def w205 : Nat := 0xffff000000000000
def w206 : Nat := 0xffff000000550000
def w207 : Nat := 0xffff000000ff0000
def w208 : Nat := 0xffff000055550000
def w209 : Nat := 0xffff0000aaaa0000
def w210 : Nat := 0xffff0000ff000000
def w211 : Nat := 0xffff0000ffff0000
def w212 : Nat := 0xffff5555ffff0000
def w213 : Nat := 0xffffff00ff00ff00
def w214 : Nat := 0xffffff00ffffff00
def w215 : Nat := 0xffffffff00000000
def w216 : Nat := 0xffffffff00aa0000
def w217 : Nat := 0xffffffff00ff0000
def w218 : Nat := 0xffffffff55005500
def w219 : Nat := 0xffffffff5500ff00
def w220 : Nat := 0xffffffffaaaa0000
def w221 : Nat := 0xffffffffaaaaaaaa
def w222 : Nat := 0xffffffffaaff0000
def w223 : Nat := 0xffffffffff00ff00

def s0_T : Nat := 3327647950551526958
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[]],[1,2,3,5],[0,4,6,7])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide +kernel)) (by decide +kernel)
def s0_PM : List Nat := s0_t.mts.map (Nat.pow 2)
def s0_QM : List Nat := s0_t.xts.map (Nat.pow 2)
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 (Nat.pow 2 4 - 1) 4 4 (Nat.pow 2 4) (mkRep 4 4) (Nat.pow 2 16 - 1) s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := []
def s0_d_2 : List (List Nat) := [[w109,w134,w155]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 1) rfl rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
theorem s0_n_2 : 1 = s0_d_2.length := rfl
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 3 := lowSearch s0_B s0_l_2 (by decide +kernel)

def s1_T : Nat := 16348879061405328098
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceD := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[]],[1,5,6,7],[0,2,3,4])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := s1_t.mts.map (Nat.pow 2)
def s1_QM : List Nat := s1_t.xts.map (Nat.pow 2)
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 (Nat.pow 2 4 - 1) 4 4 (Nat.pow 2 4) (mkRep 4 4) (Nat.pow 2 16 - 1) s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := []
def s1_d_2 : List (List Nat) := [[w109,w134,w155]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 1) rfl rfl (by decide +kernel)
def s1_x_2 := toC16 s1_d_2
theorem s1_n_2 : 1 = s1_d_2.length := rfl
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 3 := lowSearch s1_B s1_l_2 (by decide +kernel)

def s2_T : Nat := 7378697629483820646
def s2_R : List Nat := [0,1]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceD := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[1,2],[0,3])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := s2_t.mts.map (Nat.pow 2)
def s2_QM : List Nat := s2_t.xts.map (Nat.pow 2)
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 (Nat.pow 2 2 - 1) 2 2 (Nat.pow 2 2) (mkRep 2 2) (Nat.pow 2 4 - 1) s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := []
def s2_d_2 : List (List Nat) := [[w109,w134]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 1) rfl rfl (by decide +kernel)
def s2_x_2 := toC16 s2_d_2
theorem s2_n_2 : 1 = s2_d_2.length := rfl
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 3 := lowSearch s2_B s2_l_2 (by decide +kernel)

def s3_T : Nat := 10416984888683040912
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s3_s_0 : SliceProp true s3_R s3_T (17361641481138401520,3,[0,1],true) := mkSlice (w := 4) s3_B s2_B s2_L (by decide +kernel)
def s3_Z : List SliceD := [(17361641481138401520,3,[0,1],true)]
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := by
  intro s hs
  simp only [s3_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s3_s_0
def s3_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[4,7],[0,1,2,3,5,6])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := s3_t.mts.map (Nat.pow 2)
def s3_QM : List Nat := s3_t.xts.map (Nat.pow 2)
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 1 1 (Nat.pow 2 6 - 1) 2 6 (Nat.pow 2 6) (mkRep 6 2) (Nat.pow 2 12 - 1) s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := [[0]]
def s3_d_3 : List (List Nat) := [[w109,w134,w155]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 2 [0x1e0]) s3_cfg (LevelN_nil true s3_T 2) rfl rfl (by decide +kernel)
def s3_x_3 := toC16 s3_d_3
theorem s3_n_3 : 1 = s3_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 4 := lowSearch s3_B s3_l_3 (by decide +kernel)

def s4_T : Nat := 2893606913523066920
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s4_s_0 : SliceProp true s4_R s4_T (12297829382473034410,3,[1,2],false) := mkSlice (w := 1) s4_B s2_B s2_L (by decide +kernel)
def s4_Z : List SliceD := [(12297829382473034410,3,[1,2],false)]
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := by
  intro s hs
  simp only [s4_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s4_s_0
def s4_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[3,5],[0,1,2,4,6,7])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := s4_t.mts.map (Nat.pow 2)
def s4_QM : List Nat := s4_t.xts.map (Nat.pow 2)
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 1 1 (Nat.pow 2 6 - 1) 2 6 (Nat.pow 2 6) (mkRep 6 2) (Nat.pow 2 12 - 1) s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[0]]
def s4_d_3 : List (List Nat) := [[w109,w134,w155]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 2 [0x1e0]) s4_cfg (LevelN_nil true s4_T 2) rfl rfl (by decide +kernel)
def s4_x_3 := toC16 s4_d_3
theorem s4_n_3 : 1 = s4_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 4 := lowSearch s4_B s4_l_3 (by decide +kernel)

def s5_T : Nat := 8391460049216894068
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
def s5_Z : List SliceD := []
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := fun _ h => by cases h
def s5_C : List (Nat × List (Nat × Nat × Nat)) := []
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[2,4,5,6],[0,1,3,7])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := s5_t.mts.map (Nat.pow 2)
def s5_QM : List Nat := s5_t.xts.map (Nat.pow 2)
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 0 0 (Nat.pow 2 4 - 1) 4 4 (Nat.pow 2 4) (mkRep 4 4) (Nat.pow 2 16 - 1) s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := []
def s5_d_2 : List (List Nat) := [[w109,w134,w155]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_2 : LevelN true s5_T 2 s5_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelN_nil true s5_T 1) rfl rfl (by decide +kernel)
def s5_x_2 := toC16 s5_d_2
theorem s5_n_2 : 1 = s5_d_2.length := rfl
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 3 := lowSearch s5_B s5_l_2 (by decide +kernel)

def s6_T : Nat := 7957419012188434030
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s6_s_0 : SliceProp true s6_R s6_T (17361641481138401520,3,[0,1],false) := mkSlice (w := 4) s6_B s2_B s2_L (by decide +kernel)
def s6_Z : List SliceD := [(17361641481138401520,3,[0,1],false)]
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := by
  intro s hs
  simp only [s6_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s6_s_0
def s6_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[1,2,3,5,6],[0,4,7])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := s6_t.mts.map (Nat.pow 2)
def s6_QM : List Nat := s6_t.xts.map (Nat.pow 2)
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 1 1 (Nat.pow 2 3 - 1) 5 3 (Nat.pow 2 3) (mkRep 3 5) (Nat.pow 2 15 - 1) s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[0]]
def s6_d_3 : List (List Nat) := [[w109,w134,w155]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 2 [0x1e0]) s6_cfg (LevelN_nil true s6_T 2) rfl rfl (by decide +kernel)
def s6_x_3 := toC16 s6_d_3
theorem s6_n_3 : 1 = s6_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 4 := lowSearch s6_B s6_l_3 (by decide +kernel)

def s7_T : Nat := 7812738666512280684
def s7_R : List Nat := [0,1,2]
def s7_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_s_0 : SliceProp true s7_R s7_T (12297829382473034410,3,[1,2],false) := mkSlice (w := 1) s7_B s2_B s2_L (by decide +kernel)
def s7_Z : List SliceD := [(12297829382473034410,3,[1,2],false)]
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := by
  intro s hs
  simp only [s7_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s7_s_0
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[2,3,5,6],[0,1,4,7])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := s7_t.mts.map (Nat.pow 2)
def s7_QM : List Nat := s7_t.xts.map (Nat.pow 2)
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 1 1 (Nat.pow 2 4 - 1) 4 4 (Nat.pow 2 4) (mkRep 4 4) (Nat.pow 2 16 - 1) s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[0]]
def s7_d_3 : List (List Nat) := [[w109,w134,w155]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 2 [0x2e0]) s7_cfg (LevelN_nil true s7_T 2) rfl rfl (by decide +kernel)
def s7_x_3 := toC16 s7_d_3
theorem s7_n_3 : 1 = s7_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 4 := lowSearch s7_B s7_l_3 (by decide +kernel)

def s8_T : Nat := 10597131622598873872
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SliceProp true s8_R s8_T (3689348814741910323,3,[0,2,3],false) := mkSlice (w := 0) s8_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_1 : SliceProp true s8_R s8_T (12249977906276641280,3,[1,2],true) := mkSlice (w := 9) s8_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_2 : SliceProp true s8_R s8_T (17294086455919964160,3,[0,1],true) := mkSlice (w := 12) s8_B s2_B s2_L (by decide +kernel)
def s8_Z : List SliceD := [(3689348814741910323,3,[0,2,3],false),(12249977906276641280,3,[1,2],true),(17294086455919964160,3,[0,1],true)]
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := by
  intro s hs
  simp only [s8_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact s8_s_0
  · exact s8_s_1
  · exact s8_s_2
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(1,[]),(0,[])]
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[4,8,9,12,15],[0,1,2,3,5,6,7,10,11,13,14])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := s8_t.mts.map (Nat.pow 2)
def s8_QM : List Nat := s8_t.xts.map (Nat.pow 2)
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 3 3 (Nat.pow 2 11 - 1) 5 11 (Nat.pow 2 11) (mkRep 11 5) (Nat.pow 2 55 - 1) s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0,1,2,3,4,11,5,6,7,8,13,10,9,12,17,14],[16,18,15]]
def s8_d_2 : List (List Nat) := [[w33,w80,0xb300b300b300b300]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_2 : LevelN true s8_T 2 s8_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 0 []) s8_cfg (LevelN_nil true s8_T 1) rfl rfl (by decide +kernel)
def s8_x_2 := toC16 s8_d_2
theorem s8_n_2 : 1 = s8_d_2.length := rfl
def s8_d_3 : List (List Nat) := [[w33,w40,w80,w181],[w33,w80,w134,w137],[w33,w80,w139,w181],[0x7070707070707070,w80,w134,w181],[0x8080808080808080,w139,w155,w181],[w78,w139,w155,w181],[0x8f008f008f008f00,w109,w134,w155],[w80,0xb300b300b300b300,w134,w155],[w80,w134,0xd0d0d0d0d0d0d0d0,w181],[w80,w134,0xdf00df00df00df00,w155],[w109,w134,0xdf00df00df00df00,w155]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 1) (nx := s8_x_2) (decHints s8_P 4 [0x3003]) s8_cfg (s8_l_2) s8_n_2 rfl (by decide +kernel)
def s8_x_3 := toC16 s8_d_3
theorem s8_n_3 : 11 = s8_d_3.length := rfl
def s8_d_4 : List (List Nat) := [[0x2020202020202020,w80,w134,w155,w181],[0x2020202020202020,w109,w134,w155,w181],[0x2222222222222222,w80,w134,w155,w181],[0x2a2a2a2a2a2a2a2a,w109,w134,w155,w181],[w33,w80,w109,w134,w181],[w33,w80,w134,w181],[w33,w109,w134,w137,w155],[w40,w80,w134,w155,w181],[0x7070707070707070,w109,w134,w155,w181],[0x8080808080808080,w80,w134,w155,w181],[w78,w80,w134,w155,w181],[0x8a8a8a8a8a8a8a8a,w109,w134,w155,w181],[w80,w134,w139,w155,w181],[w109,w134,w137,w155],[w109,w134,0xd0d0d0d0d0d0d0d0,w155,w181],[w109,w134,w139,w155,w181]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_4 : LevelN true s8_T 4 s8_d_4 := levelStep_fast (nl := 11) (nx := s8_x_3) (decHints s8_P 44 [0xe01120e150a02b05,0x30b11040e03643,0xe0106897008771b,0x95]) s8_cfg (s8_l_3) s8_n_3 rfl (by decide +kernel)
def s8_x_4 := toC16 s8_d_4
theorem s8_n_4 : 16 = s8_d_4.length := rfl
def s8_d_5 : List (List Nat) := [[0x2222222222222222,w109,w134,w155,w181],[w33,w109,w134,w155,w181],[0x3300330033003300,w109,w134,w155,w181],[w41,w134,w155,w181],[w78,w109,w134,w155,w181],[w80,w109,w134,w155,w181],[w80,w134,w155,w181],[w109,0xc0c0c0c0c0c0c0c0,w134,w155,w181],[w109,0xcc00cc00cc00cc00,w134,w155,w181]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_5 : LevelN true s8_T 5 s8_d_5 := levelStep_fast (nl := 16) (nx := s8_x_4) (decHints s8_P 127 [0xe121e13b0041122,0x2e022004b1140e16,0xe14e02009085b01b,0x200110011221e03,0xe12be013e03e12e,0x6b2001a223e15002,0x4e100e161a3e124,0x6e00e10b37b2b008,0x25e021e017127e09,0x23e025e03e102]) s8_cfg (s8_l_4) s8_n_4 rfl (by decide +kernel)
def s8_x_5 := toC16 s8_d_5
theorem s8_n_5 : 9 = s8_d_5.length := rfl
def s8_d_6 : List (List Nat) := [[w109,w134,w155,w181]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_6 : LevelN true s8_T 6 s8_d_6 := levelStep_fast (nl := 9) (nx := s8_x_5) (decHints s8_P 22 [0xb1e171011b91318,0x1e06005400]) s8_cfg (s8_l_5) s8_n_5 rfl (by decide +kernel)
def s8_x_6 := toC16 s8_d_6
theorem s8_n_6 : 1 = s8_d_6.length := rfl
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 7 := lowSearch s8_B s8_l_6 (by decide +kernel)

def s9_T : Nat := 5642533481369980494
def s9_R : List Nat := [0,1,2]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
def s9_Z : List SliceD := []
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := fun _ h => by cases h
def s9_C : List (Nat × List (Nat × Nat × Nat)) := []
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[1,2,3,6],[0,4,5,7])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := s9_t.mts.map (Nat.pow 2)
def s9_QM : List Nat := s9_t.xts.map (Nat.pow 2)
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 0 0 (Nat.pow 2 4 - 1) 4 4 (Nat.pow 2 4) (mkRep 4 4) (Nat.pow 2 16 - 1) s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := []
def s9_d_2 : List (List Nat) := [[w109,w134,w155]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_2 : LevelN true s9_T 2 s9_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 0 []) s9_cfg (LevelN_nil true s9_T 1) rfl rfl (by decide +kernel)
def s9_x_2 := toC16 s9_d_2
theorem s9_n_2 : 1 = s9_d_2.length := rfl
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 3 := lowSearch s9_B s9_l_2 (by decide +kernel)

def s10_T : Nat := 5353172790017673802
def s10_R : List Nat := [0,1,2]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (14757395258967641292,3,[0,2],false) := mkSlice (w := 2) s10_B s2_B s2_L (by decide +kernel)
def s10_Z : List SliceD := [(14757395258967641292,3,[0,2],false)]
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := by
  intro s hs
  simp only [s10_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s10_s_0
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[1,3,6],[0,2,4,5,7])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := s10_t.mts.map (Nat.pow 2)
def s10_QM : List Nat := s10_t.xts.map (Nat.pow 2)
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 1 1 (Nat.pow 2 5 - 1) 3 5 (Nat.pow 2 5) (mkRep 5 3) (Nat.pow 2 15 - 1) s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0]]
def s10_d_3 : List (List Nat) := [[w109,w134,w155]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_3 : LevelN true s10_T 3 s10_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 2 [0x1e0]) s10_cfg (LevelN_nil true s10_T 2) rfl rfl (by decide +kernel)
def s10_x_3 := toC16 s10_d_3
theorem s10_n_3 : 1 = s10_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 4 := lowSearch s10_B s10_l_3 (by decide +kernel)

def s11_T : Nat := 5395394680779197152
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s11_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_1 : SliceProp true s11_R s11_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s11_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_2 : SliceProp true s11_R s11_T (2459565876494606882,3,[2,3],false) := mkSlice (w := 1) s11_B s2_B s2_L (by decide +kernel)
def s11_Z : List SliceD := [(14757395258967641292,4,[0,2,3],false),(18374966859414961920,4,[0,1,2],false),(2459565876494606882,3,[2,3],false)]
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := by
  intro s hs
  simp only [s11_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact s11_s_0
  · exact s11_s_1
  · exact s11_s_2
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(0,[]),(1,[])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[5,6,7,9,11,14],[0,1,2,3,4,8,10,12,13,15])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := s11_t.mts.map (Nat.pow 2)
def s11_QM : List Nat := s11_t.xts.map (Nat.pow 2)
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 3 3 (Nat.pow 2 10 - 1) 6 10 (Nat.pow 2 10) (mkRep 10 6) (Nat.pow 2 60 - 1) s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0,1,2]]
def s11_d_5 : List (List Nat) := [[w109,w134,w155,w181]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_5 : LevelN true s11_T 5 s11_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 6 [0x1e22e103fe0]) s11_cfg (LevelN_nil true s11_T 4) rfl rfl (by decide +kernel)
def s11_x_5 := toC16 s11_d_5
theorem s11_n_5 : 1 = s11_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 6 := lowSearch s11_B s11_l_5 (by decide +kernel)

def s12_T : Nat := 5395570662769224430
def s12_R : List Nat := [0,1,2,3,4]
def s12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,10,14),(3,2,10),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (14757395258967641292,7,[0,2,3,4],true) := mkSlice (w := 2) s12_B s8_B s8_L (by decide +kernel)
def s12_Z : List SliceD := [(14757395258967641292,7,[0,2,3,4],true)]
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := by
  intro s hs
  simp only [s12_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s12_s_0
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[1,2,3,5,6,7,9,11,13,14,15,21,22,23,25,27,30],[0,4,8,10,12,16,17,18,19,20,24,26,28,29,31])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := s12_t.mts.map (Nat.pow 2)
def s12_QM : List Nat := s12_t.xts.map (Nat.pow 2)
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 1 1 (Nat.pow 2 15 - 1) 17 15 (Nat.pow 2 15) (mkRep 15 17) (Nat.pow 2 255 - 1) s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0]]
def s12_d_7 : List (List Nat) := [[w109,w134,w155,w181,w211]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_7 : LevelN true s12_T 7 s12_d_7 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 2 [0x18fe0]) s12_cfg (LevelN_nil true s12_T 6) rfl rfl (by decide +kernel)
def s12_x_7 := toC16 s12_d_7
theorem s12_n_7 : 1 = s12_d_7.length := rfl
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 8 := lowSearch s12_B s12_l_7 (by decide +kernel)

def s13_T : Nat := 6863590562193235776
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
def s13_Z : List SliceD := []
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := fun _ h => by cases h
def s13_C : List (Nat × List (Nat × Nat × Nat)) := []
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[6,8,9,10,11,12,14],[0,1,2,3,4,5,7,13,15])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := s13_t.mts.map (Nat.pow 2)
def s13_QM : List Nat := s13_t.xts.map (Nat.pow 2)
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 0 0 (Nat.pow 2 9 - 1) 7 9 (Nat.pow 2 9) (mkRep 9 7) (Nat.pow 2 63 - 1) s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := []
def s13_d_3 : List (List Nat) := [[w109,w134,w155,w181]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_3 : LevelN true s13_T 3 s13_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 0 []) s13_cfg (LevelN_nil true s13_T 2) rfl rfl (by decide +kernel)
def s13_x_3 := toC16 s13_d_3
theorem s13_n_3 : 1 = s13_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 4 := lowSearch s13_B s13_l_3 (by decide +kernel)

def s14_T : Nat := 11890810355531949316
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (14757395258967641292,4,[0,2,3],true) := mkSlice (w := 2) s14_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_1 : SliceProp true s14_R s14_T (3674993371882992384,3,[0,2],true) := mkSlice (w := 8) s14_B s2_B s2_L (by decide +kernel)
def s14_Z : List SliceD := [(14757395258967641292,4,[0,2,3],true),(3674993371882992384,3,[0,2],true)]
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := by
  intro s hs
  simp only [s14_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact s14_s_0
  · exact s14_s_1
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[2,8,10,13,15],[0,1,3,4,5,6,7,9,11,12,14])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := s14_t.mts.map (Nat.pow 2)
def s14_QM : List Nat := s14_t.xts.map (Nat.pow 2)
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 2 2 (Nat.pow 2 11 - 1) 5 11 (Nat.pow 2 11) (mkRep 11 5) (Nat.pow 2 55 - 1) s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[0,1,2,4,3,5]]
def s14_d_3 : List (List Nat) := [[w80,w134,w171,w181],[w109,w131,w134,w155],[w109,w134,w155,0xf500f500f500f500]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_3 : LevelN true s14_T 3 s14_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 0 []) s14_cfg (LevelN_nil true s14_T 2) rfl rfl (by decide +kernel)
def s14_x_3 := toC16 s14_d_3
theorem s14_n_3 : 3 = s14_d_3.length := rfl
def s14_d_4 : List (List Nat) := [[0xa0a0a0a0a0a0a0a,w109,w134,w155,w181],[w41,w109,w134,w155,w181],[w80,w109,w134,w155,w181],[w109,w134,w155,w171,w181]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_4 : LevelN true s14_T 4 s14_d_4 := levelStep_fast (nl := 3) (nx := s14_x_3) (decHints s14_P 14 [0x1220140013001]) s14_cfg (s14_l_3) s14_n_3 rfl (by decide +kernel)
def s14_x_4 := toC16 s14_d_4
theorem s14_n_4 : 4 = s14_d_4.length := rfl
def s14_d_5 : List (List Nat) := [[w109,w134,w155,w181]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_5 : LevelN true s14_T 5 s14_d_5 := levelStep_fast (nl := 4) (nx := s14_x_4) (decHints s14_P 13 [0x9e0113e0425302e1]) s14_cfg (s14_l_4) s14_n_4 rfl (by decide +kernel)
def s14_x_5 := toC16 s14_d_5
theorem s14_n_5 : 1 = s14_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 6 := lowSearch s14_B s14_l_5 (by decide +kernel)

def s15_T : Nat := 11893729541724505088
def s15_R : List Nat := [0,1,2,3,4]
def s15_E : List (Nat × Nat × Nat) := [(0,10,11),(1,8,10),(2,10,14),(3,2,10),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (14757395258967641292,7,[0,2,3,4],false) := mkSlice (w := 2) s15_B s8_B s8_L (by decide +kernel)
def s15_Z : List SliceD := [(14757395258967641292,7,[0,2,3,4],false)]
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := by
  intro s hs
  simp only [s15_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s15_s_0
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[10,16,17,18,19,24,26,29,31],[0,1,2,3,4,5,6,7,8,9,11,12,13,14,15,20,21,22,23,25,27,28,30])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := s15_t.mts.map (Nat.pow 2)
def s15_QM : List Nat := s15_t.xts.map (Nat.pow 2)
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 1 1 (Nat.pow 2 23 - 1) 9 23 (Nat.pow 2 23) (mkRep 23 9) (Nat.pow 2 207 - 1) s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[0]]
def s15_d_7 : List (List Nat) := [[w109,w134,w155,w181,w211]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_7 : LevelN true s15_T 7 s15_d_7 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 2 [0x20fe0]) s15_cfg (LevelN_nil true s15_T 6) rfl rfl (by decide +kernel)
def s15_x_7 := toC16 s15_d_7
theorem s15_n_7 : 1 = s15_d_7.length := rfl
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 8 := lowSearch s15_B s15_l_7 (by decide +kernel)

def s16_T : Nat := 11596383037288259822
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,9,13),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
def s16_Z : List SliceD := []
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := fun _ h => by cases h
def s16_C : List (Nat × List (Nat × Nat × Nat)) := []
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[1,2,3,5,6,7,13,15],[0,4,8,9,10,11,12,14])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := s16_t.mts.map (Nat.pow 2)
def s16_QM : List Nat := s16_t.xts.map (Nat.pow 2)
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 0 0 (Nat.pow 2 8 - 1) 8 8 (Nat.pow 2 8) (mkRep 8 8) (Nat.pow 2 64 - 1) s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := []
def s16_d_3 : List (List Nat) := [[w109,w134,w155,w181]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_3 : LevelN true s16_T 3 s16_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 0 []) s16_cfg (LevelN_nil true s16_T 2) rfl rfl (by decide +kernel)
def s16_x_3 := toC16 s16_d_3
theorem s16_n_3 : 1 = s16_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 4 := lowSearch s16_B s16_l_3 (by decide +kernel)

def s17_T : Nat := 5399335390583605998
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,9,13),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (14757395258967641292,4,[0,2,3],true) := mkSlice (w := 2) s17_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_1 : SliceProp true s17_R s17_T (17361641481138401520,3,[0,1,3],false) := mkSlice (w := 4) s17_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_2 : SliceProp true s17_R s17_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s17_B s10_B s10_L (by decide +kernel)
def s17_Z : List SliceD := [(14757395258967641292,4,[0,2,3],true),(17361641481138401520,3,[0,1,3],false),(18374966859414961920,4,[0,1,2],false)]
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := by
  intro s hs
  simp only [s17_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact s17_s_0
  · exact s17_s_1
  · exact s17_s_2
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(2,[]),(1,[]),(2,[(2,1,0)])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[1,2,3,5,6,7,9,11,14],[0,4,8,10,12,13,15])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := s17_t.mts.map (Nat.pow 2)
def s17_QM : List Nat := s17_t.xts.map (Nat.pow 2)
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 4 4 (Nat.pow 2 7 - 1) 9 7 (Nat.pow 2 7) (mkRep 7 9) (Nat.pow 2 63 - 1) s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[0,1,5,4,3,6,2]]
def s17_d_3 : List (List Nat) := [[w40,w109,w155,w181],[w109,w131,w134,w155]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_3 : LevelN true s17_T 3 s17_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 0 []) s17_cfg (LevelN_nil true s17_T 2) rfl rfl (by decide +kernel)
def s17_x_3 := toC16 s17_d_3
theorem s17_n_3 : 2 = s17_d_3.length := rfl
def s17_d_4 : List (List Nat) := [[w34,w109,w155,w181],[w41,w109,w134,w155,w181],[w80,w109,w134,w155,w181]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_4 : LevelN true s17_T 4 s17_d_4 := levelStep_fast (nl := 2) (nx := s17_x_3) (decHints s17_P 8 [0x30214400]) s17_cfg (s17_l_3) s17_n_3 rfl (by decide +kernel)
def s17_x_4 := toC16 s17_d_4
theorem s17_n_4 : 3 = s17_d_4.length := rfl
def s17_d_5 : List (List Nat) := [[w109,w134,w155,w181]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_5 : LevelN true s17_T 5 s17_d_5 := levelStep_fast (nl := 3) (nx := s17_x_4) (decHints s17_P 13 [0xe15e01e1266532e0,0x3]) s17_cfg (s17_l_4) s17_n_4 rfl (by decide +kernel)
def s17_x_5 := toC16 s17_d_5
theorem s17_n_5 : 1 = s17_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 6 := lowSearch s17_B s17_l_5 (by decide +kernel)

def s18_T : Nat := 12249983395244846846
def s18_R : List Nat := [0,1,2,3,4]
def s18_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,4,12),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_s_0 : SliceProp true s18_R s18_T (14757395258967641292,4,[0,2,3,4],true) := mkSlice (w := 2) s18_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_1 : SliceProp true s18_R s18_T (1085102592571150095,4,[0,1,3,4],false) := mkSlice (w := 0) s18_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_2 : SliceProp true s18_R s18_T (93823560602965,3,[1,2,3],false) := mkSlice (w := 0) s18_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_3 : SliceProp true s18_R s18_T (3472328296227680304,3,[0,3,4],true) := mkSlice (w := 4) s18_B s5_B s5_L (by decide +kernel)
def s18_Z : List SliceD := [(14757395258967641292,4,[0,2,3,4],true),(1085102592571150095,4,[0,1,3,4],false),(93823560602965,3,[1,2,3],false),(3472328296227680304,3,[0,3,4],true)]
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := by
  intro s hs
  simp only [s18_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl
  · exact s18_s_0
  · exact s18_s_1
  · exact s18_s_2
  · exact s18_s_3
def s18_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(3,[]),(1,[]),(0,[])]
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[1,2,3,4,5,6,7,9,10,11,13,15,25,27,29,31],[0,8,12,14,16,17,18,19,20,21,22,23,24,26,28,30])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := s18_t.mts.map (Nat.pow 2)
def s18_QM : List Nat := s18_t.xts.map (Nat.pow 2)
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 4 4 (Nat.pow 2 16 - 1) 16 16 (Nat.pow 2 16) (mkRep 16 16) (Nat.pow 2 256 - 1) s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := [[1,0,2,3,4,8,7,10,9,11,6,5,15,13,16,17],[14,12]]
def s18_d_4 : List (List Nat) := [[0xcccc0000cccc,w109,w155,w181,w214],[0xfcfc0000fcfc,w109,w155,w181,w211],[w50,w109,w155,w181,w211],[w56,w134,w171,w181,w211],[w56,w148,w155,w181,w211],[w109,w130,w155,w181,w211],[w109,w134,w181,0xfffff0f0fffff0f0,w214],[w109,w155,w181,w211,0xffff0c0cffff0c0c]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_4 : LevelN true s18_T 4 s18_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 2 [0x1e0]) s18_cfg (LevelN_nil true s18_T 3) rfl rfl (by decide +kernel)
def s18_x_4 := toC16 s18_d_4
theorem s18_n_4 : 8 = s18_d_4.length := rfl
def s18_d_5 : List (List Nat) := [[0xcccc0000cccc,w109,w155,w181,w211],[0xf0f00000f0f0,w109,w134,w181,w211],[0xff000000ff00,w109,w134,w155,w181,w211],[w30,w109,w155,w181,w211],[w34,w109,w155,w181,w211],[w41,w109,w134,w181,w211],[w56,w109,w134,w155,w181,w211],[w109,w134,w155,w181,w203,w211],[w109,w134,w155,w181,w211,w214],[w109,w134,w171,w181,w211],[w109,w134,w181,w211,0xfffff0f0fffff0f0],[w109,w148,w155,w181,w211],[w109,w155,w173,w181,w211],[w109,w155,w181,w211,0xffffccccffffcccc]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_5 : LevelN true s18_T 5 s18_d_5 := levelStep_fast (nl := 8) (nx := s18_x_4) (decHints s18_P 86 [0x10e20e142e10e011,0x33202020090e082e,0x74653e122003e100,0x4e10e011006100e1,0x50e10022001700,0xb0200200a0201e1,0x1e03e1]) s18_cfg (s18_l_4) s18_n_4 rfl (by decide +kernel)
def s18_x_5 := toC16 s18_d_5
theorem s18_n_5 : 14 = s18_d_5.length := rfl
def s18_d_6 : List (List Nat) := [[w109,w134,w155,w181,w211]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_6 : LevelN true s18_T 6 s18_d_6 := levelStep_fast (nl := 14) (nx := s18_x_5) (decHints s18_P 48 [0x918202b015031b31,0x30300603b001e171,0x25b0102021404b31,0x1a6b110b]) s18_cfg (s18_l_5) s18_n_5 rfl (by decide +kernel)
def s18_x_6 := toC16 s18_d_6
theorem s18_n_6 : 1 = s18_d_6.length := rfl
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 7 := lowSearch s18_B s18_l_6 (by decide +kernel)

def s19_T : Nat := 6100781735768380586
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,8,12),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_s_0 : SliceProp true s19_R s19_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s19_B s10_B s10_L (by decide +kernel)
def s19_Z : List SliceD := [(3689348814741910323,4,[0,2,3],false)]
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := by
  intro s hs
  simp only [s19_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s19_s_0
def s19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[1,3,5,7,10,12,14],[0,2,4,6,8,9,11,13,15])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := s19_t.mts.map (Nat.pow 2)
def s19_QM : List Nat := s19_t.xts.map (Nat.pow 2)
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 1 1 (Nat.pow 2 9 - 1) 7 9 (Nat.pow 2 9) (mkRep 9 7) (Nat.pow 2 63 - 1) s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := [[0]]
def s19_d_4 : List (List Nat) := [[w109,w134,w155,w181]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_4 : LevelN true s19_T 4 s19_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 2 [0xae0]) s19_cfg (LevelN_nil true s19_T 3) rfl rfl (by decide +kernel)
def s19_x_4 := toC16 s19_d_4
theorem s19_n_4 : 1 = s19_d_4.length := rfl
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 5 := lowSearch s19_B s19_l_4 (by decide +kernel)

def s20_T : Nat := 6100968669925015214
def s20_R : List Nat := [0,1,2,3,4]
def s20_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,4,12),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s20_s_0 : SliceProp true s20_R s20_T (14757395258967641292,6,[0,2,3,4],true) := mkSlice (w := 2) s20_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_1 : SliceProp true s20_R s20_T (1085102592571150095,6,[0,1,3,4],false) := mkSlice (w := 0) s20_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_2 : SliceProp true s20_R s20_T (18446462603027742720,5,[0,1,2,3],false) := mkSlice (w := 16) s20_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_3 : SliceProp true s20_R s20_T (93823560602965,3,[1,2,3],false) := mkSlice (w := 0) s20_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_4 : SliceProp true s20_R s20_T (3472328296227680304,4,[0,3,4],false) := mkSlice (w := 4) s20_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_5 : SliceProp true s20_R s20_T (3674993371882992384,3,[0,2,4],false) := mkSlice (w := 8) s20_B s9_B s9_L (by decide +kernel)
def s20_Z : List SliceD := [(14757395258967641292,6,[0,2,3,4],true),(1085102592571150095,6,[0,1,3,4],false),(18446462603027742720,5,[0,1,2,3],false),(93823560602965,3,[1,2,3],false),(3472328296227680304,4,[0,3,4],false),(3674993371882992384,3,[0,2,4],false)]
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := by
  intro s hs
  simp only [s20_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
  · exact s20_s_0
  · exact s20_s_1
  · exact s20_s_2
  · exact s20_s_3
  · exact s20_s_4
  · exact s20_s_5
def s20_C : List (Nat × List (Nat × Nat × Nat)) := [(3,[]),(4,[]),(5,[]),(0,[]),(1,[]),(2,[]),(1,[(0,2,3)]),(1,[(2,3,2)]),(1,[(0,0,3)]),(1,[(2,2,0)]),(1,[(1,0,2)]),(0,[(0,2,3)]),(1,[(2,3,0)]),(0,[(2,2,0)]),(1,[(2,1,0)]),(1,[(0,0,2)]),(0,[(1,0,1)]),(0,[(2,3,0)]),(2,[(1,0,2)]),(2,[(2,1,0)]),(0,[(0,0,3)]),(1,[(2,2,0),(2,3,4)]),(0,[(2,0,2)]),(0,[(1,0,2)]),(0,[(2,0,2),(2,3,4)])]
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[]],[1,2,3,5,7,9,10,11,12,13,14,15,17,19,21,23,26,28,30],[0,4,6,8,16,18,20,22,24,25,27,29,31])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := s20_t.mts.map (Nat.pow 2)
def s20_QM : List Nat := s20_t.xts.map (Nat.pow 2)
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 25 25 (Nat.pow 2 13 - 1) 19 13 (Nat.pow 2 13) (mkRep 13 19) (Nat.pow 2 247 - 1) s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := [[0,2,1,5,3,13,4,14,25,9,28,8,33,10,19,18],[32,7,27,26,31,12,30,15,29,6,21,24,22,17,20,11],[23,16,34]]
def s20_d_5 : List (List Nat) := [[w34,w56,w109,w155,w181,w211],[w56,w109,w119,w134,w155,w181],[w56,w109,w134,w155,w181,0xffff5500ffff5500],[w56,w109,w134,w171,w181,w211],[w60,w109,w134,w155,w181,w211],[w94,w109,w134,w155,w181,w211],[w109,w119,w134,w155,w181],[w109,w134,w155,w181,w191],[w109,w134,w171,w181,w203,w211]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_5 : LevelN true s20_T 5 s20_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s20_P 14 [0xe0fbfb7e04b0303b,0x10c3]) s20_cfg (LevelN_nil true s20_T 4) rfl rfl (by decide +kernel)
def s20_x_5 := toC16 s20_d_5
theorem s20_n_5 : 9 = s20_d_5.length := rfl
def s20_d_6 : List (List Nat) := [[w14,w109,w134,w155,w181,w211],[w22,w109,w134,w155,w181,w211],[w34,w109,w155,w181,w211],[w56,w109,w134,w155,w181,w211],[w62,w109,w134,w155,w181,w211],[w87,w109,w134,w155,w181,w211],[w99,w109,w134,w155,w181,w211],[w109,w134,w155,w176,w181,w211],[w109,w134,w155,w181,w203,w211],[w109,w134,w171,w181,w211]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_6 : LevelN true s20_T 6 s20_d_6 := levelStep_fast (nl := 9) (nx := s20_x_5) (decHints s20_P 205 [0x700e2002110e41e0,0xc14e05b000e31e17,0xe2002110e43e011,0xe11e6b6e00e10e6b,0x8110701fe20e400,0xe50e103b3b05e21e,0xb08b0e37b0e01e90,0x2c2e09910109a859,0xab7e0bb1101eab0e,0x2002200e41e030ab,0xcb0116e0500ecb0e,0xe2002200e41e0cb,0xb0b7e0db1100e0b,0xebebae030b0b3c3c,0xe00e1335eeb3e4c,0xb2b150e102b1b15c,0x6c0332e01e2b1e12,0xe21e0a01b077222e,0x4b4b004f]) s20_cfg (s20_l_5) s20_n_5 rfl (by decide +kernel)
def s20_x_6 := toC16 s20_d_6
theorem s20_n_6 : 10 = s20_d_6.length := rfl
def s20_d_7 : List (List Nat) := [[w109,w134,w155,w181,w211]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_7 : LevelN true s20_T 7 s20_d_7 := levelStep_fast (nl := 10) (nx := s20_x_6) (decHints s20_P 26 [0x1bbb0e67c667b2e4,0xe65e43e6db339ba8,0x8b335b5]) s20_cfg (s20_l_6) s20_n_6 rfl (by decide +kernel)
def s20_x_7 := toC16 s20_d_7
theorem s20_n_7 : 1 = s20_d_7.length := rfl
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 8 := lowSearch s20_B s20_l_7 (by decide +kernel)

def stop_T : Nat := 6100967925453094654
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,20,28),(4,4,20),(5,1,33)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (3689348814741910323,8,[0,2,3,4,5],false) := mkSlice (w := 0) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (14757395258967641292,8,[0,2,3,4,5],true) := mkSlice (w := 2) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (17361641481138401520,7,[0,3,4,5],true) := mkSlice (w := 4) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (71777214294589695,7,[0,1,2,4,5],false) := mkSlice (w := 0) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (18446462603027742720,8,[0,1,2,3,5],false) := mkSlice (w := 16) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (3472328296227680304,7,[0,3,4,5],true) := mkSlice (w := 4) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (13889313184910721216,7,[0,3,4,5],true) := mkSlice (w := 6) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (57421771435671756,4,[0,2,4,5],true) := mkSlice (w := 2) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (14757170082422194176,6,[0,2,3,5],true) := mkSlice (w := 18) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (3689348813882916864,6,[0,2,3,4],false) := mkSlice (w := 32) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (4222189076152335,4,[0,1,4,5],false) := mkSlice (w := 0) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (1085086035472220160,6,[0,1,3,5],false) := mkSlice (w := 16) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (1085102592318504960,6,[0,1,3,4],false) := mkSlice (w := 32) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (144680345676153346,4,[3,4,5],true) := mkSlice (w := 1) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (2314885530818453536,4,[3,4,5],true) := mkSlice (w := 5) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (578721382704613384,4,[3,4,5],true) := mkSlice (w := 3) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (2459565875921944576,3,[3,4],false) := mkSlice (w := 33) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (723401728212336640,3,[3,4],false) := mkSlice (w := 33) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (11574427651397386240,3,[3,4],false) := mkSlice (w := 37) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (5570645,3,[1,2,4],false) := mkSlice (w := 0) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (1431633920,3,[1,2,3],false) := mkSlice (w := 16) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (13511005043687472,3,[0,4,5],true) := mkSlice (w := 4) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (3472275313511104512,4,[0,3,5],false) := mkSlice (w := 20) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23 : SliceProp true stop_R stop_T (868068828377776128,4,[0,3,5],true) := mkSlice (w := 18) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24 : SliceProp true stop_R stop_T (13889101254044418048,4,[0,3,5],false) := mkSlice (w := 22) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25 : SliceProp true stop_R stop_T (217020518463700992,4,[0,3,4],false) := mkSlice (w := 32) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26 : SliceProp true stop_R stop_T (3472328295419215872,4,[0,3,4],false) := mkSlice (w := 36) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27 : SliceProp true stop_R stop_T (868082073854803968,4,[0,3,4],false) := mkSlice (w := 34) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_28 : SliceProp true stop_R stop_T (3674937296789962752,3,[0,2,5],false) := mkSlice (w := 24) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_29 : SliceProp true stop_R stop_T (3674993371027341312,3,[0,2,4],false) := mkSlice (w := 40) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_30 : SliceProp true stop_R stop_T (3689292519746568192,4,[0,2,3],false) := mkSlice (w := 48) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_31 : SliceProp true stop_R stop_T (1080863910820577280,3,[0,1,5],false) := mkSlice (w := 24) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_32 : SliceProp true stop_R stop_T (1080880403243335680,3,[0,1,4],false) := mkSlice (w := 40) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_33 : SliceProp true stop_R stop_T (1085086035219578880,4,[0,1,3],false) := mkSlice (w := 48) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_34 : SliceProp true stop_R stop_T (17361376563513262080,3,[0,3],false) := mkSlice (w := 52) stop_B s2_B s2_L (by decide +kernel)
def stop_Z : List SliceD := [(3689348814741910323,8,[0,2,3,4,5],false),(14757395258967641292,8,[0,2,3,4,5],true),(17361641481138401520,7,[0,3,4,5],true),(71777214294589695,7,[0,1,2,4,5],false),(18446462603027742720,8,[0,1,2,3,5],false),(3472328296227680304,7,[0,3,4,5],true),(13889313184910721216,7,[0,3,4,5],true),(57421771435671756,4,[0,2,4,5],true),(14757170082422194176,6,[0,2,3,5],true),(3689348813882916864,6,[0,2,3,4],false),(4222189076152335,4,[0,1,4,5],false),(1085086035472220160,6,[0,1,3,5],false),(1085102592318504960,6,[0,1,3,4],false),(144680345676153346,4,[3,4,5],true),(2314885530818453536,4,[3,4,5],true),(578721382704613384,4,[3,4,5],true),(2459565875921944576,3,[3,4],false),(723401728212336640,3,[3,4],false),(11574427651397386240,3,[3,4],false),(5570645,3,[1,2,4],false),(1431633920,3,[1,2,3],false),(13511005043687472,3,[0,4,5],true),(3472275313511104512,4,[0,3,5],false),(868068828377776128,4,[0,3,5],true),(13889101254044418048,4,[0,3,5],false),(217020518463700992,4,[0,3,4],false),(3472328295419215872,4,[0,3,4],false),(868082073854803968,4,[0,3,4],false),(3674937296789962752,3,[0,2,5],false),(3674993371027341312,3,[0,2,4],false),(3689292519746568192,4,[0,2,3],false),(1080863910820577280,3,[0,1,5],false),(1080880403243335680,3,[0,1,4],false),(1085086035219578880,4,[0,1,3],false),(17361376563513262080,3,[0,3],false)]
theorem stop_Z_ok : ∀ s ∈ stop_Z, SliceProp true stop_R stop_T s := by
  intro s hs
  simp only [stop_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact stop_s_0
  · exact stop_s_1
  · exact stop_s_2
  · exact stop_s_3
  · exact stop_s_4
  · exact stop_s_5
  · exact stop_s_6
  · exact stop_s_7
  · exact stop_s_8
  · exact stop_s_9
  · exact stop_s_10
  · exact stop_s_11
  · exact stop_s_12
  · exact stop_s_13
  · exact stop_s_14
  · exact stop_s_15
  · exact stop_s_16
  · exact stop_s_17
  · exact stop_s_18
  · exact stop_s_19
  · exact stop_s_20
  · exact stop_s_21
  · exact stop_s_22
  · exact stop_s_23
  · exact stop_s_24
  · exact stop_s_25
  · exact stop_s_26
  · exact stop_s_27
  · exact stop_s_28
  · exact stop_s_29
  · exact stop_s_30
  · exact stop_s_31
  · exact stop_s_32
  · exact stop_s_33
  · exact stop_s_34
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(19,[]),(20,[]),(14,[]),(17,[]),(31,[]),(16,[]),(12,[]),(30,[]),(18,[]),(33,[]),(13,[]),(11,[]),(3,[]),(6,[]),(15,[]),(29,[]),(32,[]),(9,[]),(34,[]),(6,[(2,0,1)]),(6,[(2,3,1)]),(5,[(0,0,2)]),(6,[(0,0,2)]),(6,[(0,0,1)]),(5,[(2,2,1)]),(11,[(1,0,1)]),(12,[(0,0,3)]),(5,[(2,0,1)]),(6,[(0,0,2),(2,2,1)]),(10,[]),(28,[]),(6,[(0,1,2)]),(26,[]),(6,[(0,1,3)]),(5,[]),(3,[(1,0,1)]),(3,[(1,0,2)]),(5,[(2,3,1)]),(4,[(2,4,3)]),(27,[]),(11,[(0,0,2)]),(21,[]),(3,[(1,1,2)]),(6,[(0,2,3)]),(11,[(2,1,0)]),(4,[(1,0,1)]),(3,[(2,1,2)]),(3,[(2,2,0)]),(13,[(2,2,0)]),(12,[(0,0,2)]),(4,[(0,0,4)]),(23,[]),(6,[(2,2,0)]),(4,[(2,3,0)]),(3,[(2,1,0)]),(6,[(0,0,2),(1,1,4)]),(4,[(2,0,3)]),(4,[(1,0,2)]),(4,[]),(4,[(2,4,0)]),(5,[(0,0,1)]),(4,[(1,0,3)]),(22,[]),(6,[(0,0,2),(2,4,1)]),(5,[(2,2,1),(2,0,4)]),(5,[(0,1,2)]),(8,[(0,0,2)]),(12,[(2,2,0),(2,3,4)]),(6,[(2,2,1)]),(5,[(0,0,3)]),(3,[(2,3,4)]),(5,[(2,0,1),(2,2,4)]),(5,[(2,2,1),(2,3,4)]),(4,[(0,0,3)]),(13,[(0,1,2)]),(25,[]),(6,[(2,3,1),(2,2,4)]),(1,[(0,0,4)]),(5,[(0,0,1),(2,2,4)]),(12,[(2,2,0)]),(3,[(1,1,2),(2,5,0)]),(8,[(2,2,0)]),(4,[(2,1,0)]),(3,[(2,3,0)]),(9,[(0,0,3)]),(3,[(2,1,2),(1,0,5)]),(8,[(0,0,3)]),(5,[(2,3,1),(2,0,4)]),(4,[(0,3,4)]),(6,[(0,0,2),(0,3,4)]),(5,[(0,2,3)]),(5,[(0,1,3)]),(8,[(2,2,0),(2,3,4)]),(6,[(0,0,2),(2,3,4)]),(5,[(0,0,1),(2,3,4)]),(5,[(0,1,2),(2,0,4)]),(8,[(2,0,2),(2,3,4)]),(8,[(2,3,0)]),(4,[(2,4,0),(2,3,5)]),(1,[(2,0,2),(2,3,5)]),(5,[(0,0,2),(2,2,1)]),(1,[(2,1,0),(2,3,2)]),(4,[(2,0,3),(2,4,5)]),(6,[(2,2,3),(0,0,2)]),(5,[(0,0,2),(2,1,4)]),(5,[(2,0,1),(2,3,4)]),(2,[(0,0,2),(0,0,1),(2,2,5)]),(5,[(2,3,1),(2,2,1)]),(5,[(0,1,3),(2,2,4)]),(4,[(1,0,3),(1,0,1)]),(5,[(0,2,3),(2,4,1)]),(5,[(0,0,3),(2,3,1)]),(5,[(0,1,2),(2,3,4)]),(13,[(0,1,2),(2,2,0)]),(5,[(0,2,3),(2,2,1)]),(5,[(0,0,2),(2,3,1)]),(6,[(2,3,1),(2,0,4)]),(6,[(0,0,3),(2,4,1)]),(5,[(0,1,3),(2,2,1)]),(3,[(1,0,3)]),(5,[(2,3,1),(0,2,3),(2,2,1)]),(5,[(0,0,2),(2,1,4),(2,2,1)]),(8,[(1,0,2),(0,0,2)]),(5,[(2,3,1),(0,1,2)]),(1,[(0,2,4),(2,3,5)]),(4,[(0,0,4),(2,3,5)]),(4,[(1,0,3),(1,0,2)]),(12,[(2,0,2)]),(4,[(1,0,2),(2,3,0)]),(1,[(0,0,3),(1,2,5)]),(2,[(2,2,1),(0,0,2),(1,1,5)]),(1,[(0,2,3),(2,0,5)]),(7,[]),(5,[(0,0,2),(2,0,1)]),(5,[(0,0,2),(0,0,1)]),(4,[(2,3,0),(2,4,5)]),(4,[(1,0,1),(2,3,0)]),(6,[(2,3,1),(2,2,4),(0,0,2)]),(5,[(2,0,1),(2,2,4),(0,0,2)]),(1,[(0,0,4),(2,4,2)]),(5,[(0,0,2),(0,1,3)]),(1,[(2,3,2)]),(1,[(0,2,3),(2,4,5)]),(24,[]),(5,[(2,2,0)]),(5,[(0,0,2),(2,3,1),(2,2,1)]),(5,[(0,0,2),(0,0,1),(2,2,5)]),(1,[(0,0,2),(2,3,5)]),(5,[(2,3,1),(0,2,3)]),(5,[(0,1,3),(2,0,4)]),(5,[(0,0,3),(2,2,4)]),(1,[(0,0,2),(2,4,5)]),(9,[(2,2,0),(2,3,4)]),(3,[(1,0,2),(2,3,0)]),(5,[(0,0,2),(2,4,1)]),(1,[(2,4,2),(2,3,2)]),(3,[(1,2,4)]),(3,[(1,1,4)]),(1,[(2,3,2),(2,4,5)]),(0,[(0,0,2)]),(5,[(0,2,3),(1,1,4)]),(1,[(2,4,2),(2,3,5)]),(3,[(1,0,1),(2,3,0)]),(2,[(0,0,1),(0,0,2),(1,1,5)]),(6,[(2,2,0),(2,3,1)]),(3,[(2,2,4)]),(5,[(0,1,3),(1,0,1)]),(1,[(2,2,0),(2,3,5),(2,4,2)]),(5,[(2,1,0),(2,2,4),(2,3,1)]),(1,[(2,4,2),(0,3,4)]),(1,[(2,3,0),(0,3,4)]),(5,[(2,2,0),(0,2,3)]),(1,[(0,0,3),(2,4,2)]),(3,[(2,1,4)]),(1,[(0,2,4),(2,3,2)]),(1,[(0,0,3),(0,2,4)]),(1,[(0,0,3),(2,0,2)]),(5,[(0,0,2),(0,1,3),(2,2,1)]),(5,[(0,0,2),(0,1,3),(2,2,5)]),(5,[(0,0,2),(1,1,4),(0,0,1)]),(1,[(2,3,2),(0,3,4)]),(1,[(0,3,4),(2,5,2)]),(1,[(0,2,3),(2,4,2)]),(1,[(2,2,0),(2,4,2)]),(5,[(2,1,0),(2,3,1)]),(1,[(0,2,4),(2,0,5)]),(0,[(0,2,3)]),(1,[(0,0,4),(1,2,5)]),(1,[(2,0,2),(2,4,5)]),(1,[(2,4,2),(2,3,2),(0,3,4)]),(1,[(0,0,3),(2,4,2),(2,3,2)]),(12,[(0,0,3),(0,0,2)]),(3,[(1,3,4)]),(1,[(2,3,2),(0,0,3),(1,2,6)]),(2,[(2,2,1),(2,0,4)]),(1,[(0,0,3),(2,5,2)]),(2,[(0,1,2),(2,0,4)]),(1,[(2,0,2),(2,3,5),(0,0,3)]),(1,[(0,0,3),(0,0,2)]),(4,[(1,0,1),(1,0,2)]),(2,[(0,0,2),(1,1,4)]),(2,[(2,0,1),(2,2,4)]),(0,[(0,0,2),(2,3,5)]),(2,[(0,0,1),(2,2,4)]),(13,[(2,2,1)]),(11,[(2,2,0),(2,3,4)]),(1,[(2,3,0),(0,2,4)]),(5,[(2,2,0),(0,1,3)]),(1,[(0,2,4),(1,0,2)]),(5,[(0,0,3),(0,0,2)]),(1,[(0,0,4),(2,0,2)]),(5,[(0,0,3),(2,0,1)]),(5,[(0,0,3),(1,1,4)]),(1,[(2,3,0),(2,4,2),(0,3,4)]),(5,[(2,2,0),(2,3,1),(0,2,3)]),(1,[(0,0,3),(2,3,2),(0,2,4)]),(1,[(0,0,3),(0,2,4),(2,3,6)]),(4,[(2,1,0),(1,0,2)]),(5,[(0,0,2),(2,3,4)]),(6,[(0,2,3),(2,4,1)]),(1,[(0,0,2),(2,3,5),(0,0,3)]),(0,[(2,3,2),(2,0,5)]),(2,[(0,0,2),(2,4,1)]),(5,[(0,0,2),(0,0,3),(2,2,5)]),(5,[(0,0,2),(2,3,4),(2,2,0)]),(2,[(0,0,2),(2,0,1)]),(2,[(0,0,2),(0,0,1)]),(4,[(2,3,0),(2,2,0)]),(4,[(2,3,0),(2,1,0)]),(6,[(0,0,2),(2,3,1)]),(5,[(0,0,2),(1,1,2)]),(2,[(0,0,2),(2,0,1),(2,2,5)]),(1,[(0,0,2),(0,0,3),(1,2,6)]),(3,[(1,2,4),(1,3,4)]),(6,[(2,0,1),(2,2,4),(0,0,2)])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[1,2,3,4,5,6,7,9,10,11,12,13,14,15,17,18,19,21,23,25,26,27,28,29,30,31,41,42,43,44,45,46,47,49,51,53,55,58,60,62],[0,8,16,20,22,24,32,33,34,35,36,37,38,39,40,48,50,52,54,56,57,59,61,63])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := stop_t.mts.map (Nat.pow 2)
def stop_QM : List Nat := stop_t.xts.map (Nat.pow 2)
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 235 235 (Nat.pow 2 24 - 1) 40 24 (Nat.pow 2 24) (mkRep 24 40) (Nat.pow 2 960 - 1) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[0,1,2,4,3,7,6,5,9,8,10,12,11,15,13,14],[18,17,16,29,19,25,21,20,28,24,41,40,26,35,36,23],[39,22,27,48,30,47,44,38,32,53,42,50,46,34,63,54],[66,45,49,64,57,59,56,55,31,58,70,61,67,80,33,60],[368,43,81,85,51,37,92,72,86,73,78,62,87,96,82,89],[235,245,284,83,74,249,77,236,250,237,240,255,401,68,69,88],[248,270,268,260,79,97,52,238,244,242,239,247,258,257,95,311],[71,93,251,275,262,256,102,98,243,246,269,279,253,292,290,106],[259,261,263,273,283,382,318,75,84,65,241,281,254,289,287,278],[272,265,411,338,343,344,353,372,76,117,306,430,111,271,252,286],[291,122,276,297,346,371,387,293,300,302,334,345,361,321,322,342],[350,356,357,358,391,100,571,94,282,274,288,280,266,264,285,296],[341,367,308,327,337,383,405,381,348,360,314,396,375,354,349,331],[359,406,390,377,386,305,316,515,277,413,340,119,369,347,326,336],[362,309,399,315,317,324,323,104,364,376,384,416,319,299,418,110],[410,320,450,493,495,509,725,109,441,101,459,99,116,121,339,307],[404,403,412,295,378,294,301,402,398,329,328]]
def stop_d_2 : List (List Nat) := [[w18,w49,w99],[w99,w120,w174]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_2 : LevelN true stop_T 2 stop_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 0 []) stop_cfg (LevelN_nil true stop_T 1) rfl rfl (by decide +kernel)
def stop_x_2 := toC16 stop_d_2
theorem stop_n_2 : 2 = stop_d_2.length := rfl
def stop_d_3 : List (List Nat) := [[w11,w109,w120,w173],[w12,w120,w130,w155],[w18,w99,w120,w175],[w19,w49,w99,w211],[w22,w49,w99,w171],[w22,w52,w120,w171],[w22,w53,w120,w171],[w22,w120,w128,w171],[w22,w120,w129,w171],[w29,w99,w120,w160],[w30,w99,w120,w160],[w49,w99,w166,w181],[w53,w120,w166,w181],[w53,w166,w181,w196],[w54,w166,w199,w215],[w60,w99,w174,w215],[w99,w174,w199,w215]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_3 : LevelN true stop_T 3 stop_d_3 := levelStep_fast (nl := 2) (nx := stop_x_2) (decHints stop_P 6 [0x1f51fc1f0e51fc1f,0xc]) stop_cfg (stop_l_2) stop_n_2 rfl (by decide +kernel)
def stop_x_3 := toC16 stop_d_3
theorem stop_n_3 : 17 = stop_d_3.length := rfl
def stop_d_4 : List (List Nat) := [[w11,w59,w109,w173,w215],[w11,w109,w120,w134,w155],[w12,w30,w109,w120,w155],[w12,w58,w130,w155,w215],[w12,w109,w120,w155,w173],[w12,w109,0xaaff00ff00ff0000,w134,w155],[w18,w60,w99,w175,w215],[w18,w99,w120,w134,w171],[w18,w99,w175,w199,w215],[w19,w99,w120,w175,w211],[w22,w25,w97,w130,w155],[w22,w29,w99,w120,w171],[w22,w30,w99,w120,w171],[w22,w32,w99,w120,w155],[w22,w52,w109,w120,w155],[w22,w68,w130,w155,w178],[w22,w99,w120,w130,w155],[w22,w99,w120,w171,w173],[w22,w99,w120,w171,w175],[w22,w109,w120,w129,w155],[0xff00ff00f000f0,w95,w109,w173,w211],[w29,w60,w99,w160,w215],[w29,w99,w160,w199,w215],[w49,w99,w171,w181,w211],[w50,w171,w181,0xff54ffff00000000,w211],[w50,w171,w181,w196,w211],[w52,w120,w171,w181,w211],[w52,w171,w181,w196,w211],[w53,w81,w166,w181,w215],[w53,w120,w171,w181,w211],[w53,w171,w181,w196,w211],[w54,w99,w166,w181,w215],[w54,w171,w199,w211,w215],[w60,w109,w152,w173,w196],[w60,w130,w155,w196,w211],[w71,w109,w152,w173,w215],[w71,w130,w155,w211,w215],[w81,w166,w175,w199,w215],[w95,w109,w173,w181,0xffff0000f0f00000],[w99,w120,w134,w155,w160],[w99,w120,w134,w160,w171],[w99,w120,w166,w175,w181],[w99,w166,w175,w181,w196],[w101,w109,w120,w173,w181],[w101,w109,w173,w181,w196],[w104,w120,w130,w155,w181],[w104,w130,w155,w181,w196],[w109,w114,w173,w181,0xff05ffff00000000],[w109,w166,w173,w181,w196],[w109,w166,0xfefefcfcfefefcfc,w181,w196],[w109,w166,w175,w181,w196],[w120,w128,w171,w181,w211],[w120,w129,w171,w181,w211],[0xae040404ae040404,w171,w199,w211,w215],[w128,w171,w181,w196,w211],[w129,w171,w181,w196,w211],[w130,w168,w181,w196,w211],[w130,w171,w181,w196,w211]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := levelStep_fast (nl := 17) (nx := stop_x_3) (decHints stop_P 47 [0xfd1fc1fc1f51f51f,0xf4c2fe1f73fe1fe1,0xb4f1fd3f61fe2fd2,0xd3ff2ff4fe1ff1ff,0x280df280dfd2fd1f,0xf03ff1ff2fe3fc2f,0x2f61f0ea1f452ff4,0x51f52fe1fe3f03fd,0xd3fe2fc1f]) stop_cfg (stop_l_3) stop_n_3 rfl (by decide +kernel)
def stop_x_4 := toC16 stop_d_4
set_option maxHeartbeats 0 in
theorem stop_n_4 : 58 = stop_d_4.length := by decide +kernel
def stop_d_5_0 : List (List Nat) := [[w2,w25,w109,w119,w134,w157],[w2,w25,w109,w119,w136,w155],[0xffffaaff0000,w109,w119,w134,w155,w181],[w8,w25,w109,w118,w134,w155],[0x550000aaff0000,w25,w109,w119,w134,w155],[w10,w60,w109,w152,w173,w215],[w10,w60,w130,w155,w211,w215],[w11,w59,w109,w134,w155,w215],[w11,w101,w109,w173,w181,w215],[w12,w30,w58,w109,w155,w215],[w12,w41,w104,w148,w181,w215],[w12,w58,w109,w134,w155,w217],[w12,w58,w109,w155,w173,w215],[w12,0x55aaff0000ffff00,w109,w134,w155,w215],[w12,w104,w130,w155,w181,w215],[w12,w109,w120,w134,w155],[w18,w60,w99,w134,w171,w215],[w18,w99,w134,w171,w199,w215],[w18,w109,w114,w173,w181,w215],[w19,w99,w120,w134,w171,w211],[w22,w25,w30,w97,w109,w155],[w22,w25,w50,w109,w155,w205],[w22,w25,w97,w109,w155,w173],[w22,w25,w99,w130,w155,w215],[w22,w25,w99,w134,w171,w217],[w22,w25,w99,w148,w155,w217],[w22,w25,w105,w130,w155,w211],[w22,w25,w109,w130,w155,w205],[w22,w30,w68,w109,w155,w178],[w22,w30,w99,w109,w120,w155],[w22,w30,w109,w121,w155,w215],[w22,w32,w60,w99,w155,w215],[w22,w32,w99,w155,w199,w215],[w22,w36,w109,w120,w155],[w22,w41,w104,w148,w181,w215],[w22,w43,w109,w120,w134],[w22,w52,w60,w109,w155,w215],[w22,w60,w99,w130,w155,w215],[w22,w60,w109,w129,w155,w215],[w22,w68,w109,w155,w173,w178],[w22,w68,w130,w155,w181,w215],[w22,w69,w134,w171,w181,w215],[w22,w69,w148,w155,w181,w215],[w22,w97,w130,w155,w181,w215],[w22,w99,w109,w120,w155,w173],[w22,w99,w120,w134,w155,w171],[w22,w99,w120,w134,w171],[w22,w99,w120,w148,w155],[w22,w99,w130,w155,w178,w215],[w22,w99,w130,w155,w199,w215],[w22,w104,w130,w155,w181,w215],[w22,w109,w120,w134,w168],[w22,w109,w120,w145,w155],[w22,w109,w121,w134,w155,w217],[w22,w109,w121,w155,w173,w215],[w22,w119,w134,w171,w199,w215],[w22,w119,w148,w155,w199,w215],[w24,w99,w130,w155,w181,w215],[w25,w97,w130,w155,w181,w211],[w25,w105,w127,w155,w181,w211],[w25,w105,w130,w155,w176,w211],[w25,w109,w117,w119,w134,w155],[w25,w109,w117,w134,w155],[0xff00ff00f000f0,w95,w109,w134,w155,w211],[0xff00ff00ff0000,w109,w116,w119,w134,w155],[w28,w105,w130,w155,w181,w211],[w29,w47,w99,w181,w211,w215],[w29,w81,w171,w199,w211,w215],[w29,w99,w120,w171,w181,w211],[w29,w99,w171,w181,w196,w211],[w29,w109,w171,w181,w196,w211],[0x4040c0c04040c0c,w109,w168,w181,w196,w211],[w30,w60,w109,w155,w196,w211],[w30,w71,w109,w155,w211,w215],[w30,w81,w171,w199,w211,w215],[w30,w99,w120,w171,w181,w211],[w30,w99,w171,w181,w196,w211],[w30,w104,w109,w120,w155,w181],[w30,w104,w109,w155,w181,w196],[w30,w109,w168,w181,w196,w211],[w30,w109,w171,w181,w196,w211],[0xe0e0c0c0e0e0c0c,w109,w155,w181,w196,w211],[w32,w81,w155,w199,w211,w215],[w32,w99,w120,w155,w181,w211],[w32,w99,w155,w181,w196,w211],[w32,w109,w155,w181,w196,w211],[0x44eeeeee44eeeeee,w99,w152,w155,w181,w215],[w47,w99,w134,w166,w181,w215],[w47,w99,w175,w181,w211,w215],[w48,w55,w109,w181,w211,w215],[w48,w109,w127,w181,w211,w215],[w50,w109,w155,w181,0xff54ffff00000000,w211],[w50,w109,w155,w181,w196,w211],[w52,w81,w171,w181,w211,w215],[w52,w109,w120,w155,w181,w211],[w52,w109,w155,w181,w196,w211],[w53,w81,w171,w181,w211,w215],[w54,w99,w171,w181,w211,w215],[0x54ff545454545454,w109,w155,w181,w211,w215],[w58,w104,w130,w155,w181,w215],[w59,w101,w109,w173,w181,w215],[w60,w99,w134,w160,w171,w215],[w60,w109,w134,w152,w155,w196],[w60,w109,w155,w173,w196,w211],[0x5500ffffaaff0000,w109,w119,w134,w155,w181],[0x5500ffffaaff0000,w109,w134,w155,w181,w211],[0x5500ffffffff0000,w109,w119,w134,w155,w181],[0x5550ff005550ff00,w99,w109,w173,w181,w215],[w64,w130,w155,w181,w186,w211],[w68,w97,w130,w155,w181,w211],[w68,w130,w155,w178,w181,w211],[w71,w109,w134,w152,w155,w215],[w71,w109,w155,w173,w211,w215],[w74,w99,w130,w155,w181,w215],[w81,w99,w166,w175,w181,w215],[w81,w109,w152,w173,w199,w215],[w81,w128,w171,w181,w211,w215],[w81,w129,w171,w181,w211,w215],[w81,w130,w155,w199,w211,w215],[w81,w134,w152,w171,w199,w215],[w81,w134,w166,w171,w199,w215],[w81,w148,w152,w155,w199,w215],[w81,w171,w173,w199,w211,w215],[w81,w171,w175,w199,w211,w215],[0xaa000000fa000000,w101,w109,w173,w181,w215],[w84,w104,w130,w155,w181,w215],[w87,w130,w155,w199,w211,w215],[w88,w105,w155,w172,w181,w211],[w95,w109,w134,w155,w181,0xffff0000f0f00000],[w95,w109,w173,w181,w211,0xfffffffff0f0f0f0],[w96,w119,w134,w155,w181,w215],[w96,w134,w165,w181,w211,w215],[w96,w134,w171,w181,w211,w215],[w96,w144,w155,w181,w211,w215],[w96,w148,w155,w181,w211,w215],[w99,w109,w120,w152,w173,w181],[w99,w109,w152,w173,w181,w196],[w99,w120,w130,w155,w181,w211],[w99,w120,w134,w152,w171,w181],[w99,w120,w134,w166,w171,w181],[w99,w120,w148,w152,w155,w181],[w99,w120,w171,w173,w181,w211],[w99,w120,w171,w175,w181,w211],[w99,w127,w155,w181,w211,w215],[w99,0xae040404ae040404,w171,w181,w211,w215],[w99,0xae04aeaeae04aeae,w155,w181,w211,w215],[w99,w130,w155,w177,w181,w215],[w99,w130,w155,w181,w191,w215],[w99,w130,w155,w181,w196,w211],[w99,w134,w152,w171,w181,w196]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_0 : LevelN true stop_T 5 stop_d_5_0 := levelStep_fast (nl := 58) (nx := stop_x_4) (decHints stop_P 243 [0x3f26f72f62f9e0df,0x51f04f5a251fc1ff,0xf2ff1f004e1fc2f,0xf8e0f1fc2f05f442,0xa2d3ff4fe2fe1ff2,0xf8b8d2fe2ffbd7f8,0x40061f448b85b461,0x15fd1f861f5b461f,0x2f8b03f8bfb73ffb,0xe00efb1e0b0fb0f5,0x1f1e08b8b2e08b40,0x82cf15ffb73f2cfa,0xffb8bfb61f4d1f44,0x36f8be7fb0f36fa1,0xfe2f990df0b0f03f,0x14f1e0dc0df0e083,0x3e0b0f02a0df0e3f,0xbfb442d1f452fb0f,0xfbfb5e0fbfb5e0f,0x7f02f995e0461f8b,0x56f24f25fe3f46ff,0xf34f03f35f26ff3f,0x2f24f56f05fe1f08,0x82f54f444f34b225,0x474f44f93fa1f64f,0x5c2f08f418fb01df,0xf72fa3f83f51f45f,0x4f62f62fd1f5b572,0x66f62f55f74f18f4,0x66f55f366f26f44f,0x4f8ca23255fb01df,0xf94fb0ffb84f02f8,0xdfb0f73ffb21f72,0x6f64fb0fe2f76fdc,0x14f76fd2f13f28f3,0x21ff3f56ff7f4]) stop_cfg (stop_l_4) stop_n_4 rfl (by decide +kernel)
def stop_d_5_1 : List (List Nat) := [[w99,w134,w155,w160,w199,w215],[w99,w134,w158,w159,w181,w215],[w99,w134,w160,w171,w199,w215],[w99,w134,0xfa500000fa500000,w163,w181,w215],[w99,w134,w166,w171,w181,w196],[w99,w148,w152,w155,w181,w196],[w99,w171,w173,w181,w196,w211],[w99,w171,w175,w181,w196,w211],[w101,w109,w120,w134,w155,w181],[w101,w109,w134,w155,w181,w196],[w101,w109,w173,w181,0xffaaff00fffaff00,w215],[w104,w109,w120,w155,w173,w181],[w104,w109,w155,w173,w181,w196],[w104,w130,w155,w176,w181,w215],[w104,w130,w155,w181,w200,w215],[w109,w114,w134,w155,w181,0xff05ffff00000000],[w109,w114,w173,w181,0xfffaff00fffaff00,w215],[w109,w120,w129,w155,w181,w211],[w109,0xae00aeaeaeaeaeae,w155,w181,w211,w215],[w109,w129,w155,w181,w196,w211],[w109,w130,w155,w181,w196,w211],[w109,w134,w155,w166,w181,w196],[w109,w134,w158,w161,w181,w215],[w109,w134,0xfa500000fa500000,w163,w181,w215],[w109,w134,w166,w168,w181,w196],[w109,w134,w166,w171,w181,w196],[w109,w134,w171,w181,w187,w211],[w109,w141,w155,w181,w211,w217],[w109,w148,w155,w181,w187,w211],[w109,w155,0xf4f4f4f4f4f4f4f4,w181,w196,w211],[w109,w155,0xf4f4fcfcf4f4fcfc,w181,w196,w211],[w109,w168,w173,w181,w196,w211],[w109,w168,0xfefefcfcfefefcfc,w181,w196,w211],[w109,w171,w173,w181,w196,w211],[w109,w171,w175,w181,w196,w211]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_1 : LevelN true stop_T 5 stop_d_5_1 := levelStep_fast (nl := 58) (nx := stop_x_4) (decHints stop_P 28 [0xdf23f980df280df,0xf65f93f21fd9f3ae,0x7ff2f04f45fc1fd9,0x94f24f34f15f35fd,0xf82f71f94f38f71f,0x38f82f94]) stop_cfg (stop_l_4) stop_n_4 rfl (by decide +kernel)
def stop_d_5 : List (List Nat) := (stop_d_5_0 ++ stop_d_5_1)
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := (LevelN_append stop_l_5_0 stop_l_5_1)
def stop_x_5 := toC16 stop_d_5
set_option maxHeartbeats 0 in
theorem stop_n_5 : 185 = stop_d_5.length := by decide +kernel
def stop_d_6_0 : List (List Nat) := [[w0,w22,w99,w134,w171,w181,w215],[w0,w22,w99,w148,w155,w181,w215],[w0,w99,w124,w134,w155,w181,w215],[w0,w109,w134,w171,w181,w186,w211],[w0,w109,w148,w155,w181,w186,w211],[w1,w25,w109,w119,w134,w155],[w2,0xffff00000000,w109,w119,w134,w155,w181],[w2,w25,w109,w119,w134,w155],[w2,w25,w109,w119,w134,w155,w211],[w2,w61,w109,w119,w134,w155,w181],[w2,w61,w109,w134,w155,w181,w211],[0xcccccccc,w95,w109,w134,w155,w181,w211],[0xfafafafa,w68,w99,w134,w171,w181,w211],[w5,w25,w99,w134,w171,w181],[w5,w25,w99,w148,w155,w181],[w5,w25,w109,w119,w134,w155],[w5,w25,w109,w134,w155,w197],[w5,w61,w109,w119,w134,w155,w181],[w5,w68,w99,w134,w171,w181],[w5,w68,w99,w148,w155,w181],[w6,w22,w25,w109,w134,w155],[w7,w22,w99,w134,w171,w181,w215],[w7,w22,w99,w148,w155,w181,w215],[w7,w25,w109,w134,w155,w205],[w7,w92,w134,w165,w181,w211,w215],[w7,w92,w134,w171,w181,w211,w215],[w7,w92,w144,w155,w181,w211,w215],[w7,w92,w148,w155,w181,w211,w215],[w8,w109,w118,w134,w155,w181,w215],[0x550000aaff0000,w109,w119,w134,w155,w181,w215],[w10,w30,w60,w109,w155,w211,w215],[w10,w50,w109,w155,w181,w211,w215],[w10,w52,w109,w155,w181,w211,w215],[w10,w60,w109,w134,w152,w155,w215],[w10,w60,w109,w155,w173,w211,w215],[w10,w99,w109,w152,w173,w181,w215],[w10,w99,w130,w155,w181,w211,w215],[w10,w109,w129,w155,w181,w211,w215],[w10,w109,w130,w155,w181,w211,w215],[w10,w119,w124,w134,w155,w181,w215],[w10,w124,w134,w171,w181,w211,w215],[w10,w124,w148,w155,w181,w211,w215],[w11,w101,w109,w134,w155,w181,w215],[w12,w30,w104,w109,w155,w181,w215],[w12,w34,w104,w109,w155,w181,w215],[w12,w41,w104,w109,w134,w181,w215],[w12,w58,w109,w134,w155,w215],[w12,w100,w109,w134,w155,w181,w215],[w12,w104,w109,w134,w155,w181,w196],[w12,w104,w109,w134,w155,w181,w215],[w12,w104,w109,w134,w155,w181,w217],[w12,w104,w109,w134,w171,w181,w215],[w12,w104,w109,w148,w155,w181,w215],[w12,w104,w109,w155,w173,w181,w215],[w12,w109,w134,w171,w181,w211,w215],[w12,w109,w148,w155,w181,w211,w215],[w14,0x54fe54fe54fe54fe,w109,w155,w181,w211,w215],[w14,w99,w130,w155,w181,w211,w215],[w14,w104,w134,w171,w181,w215],[w14,w104,w148,w155,w181,w215],[w14,w109,0xae04ae04ae04ae04,w155,w181,w211,w215],[w14,w111,w173,w181,w211,w215],[w14,w115,w173,w181,w211,w215],[0xaa00aa00fa00fa,w109,w173,w181,w211,w215],[0xaa00aaf0faf0fa,w109,w173,w181,w211,w215],[w16,w50,w109,w155,w181,w211,w215],[w16,w109,w130,w155,w181,w211,w215],[0xab000000ab0000,w50,w109,w155,w181,w211,w215],[w18,w109,w114,w134,w155,w181,w215],[0xfa00aa00fa00aa,w109,w173,w181,w211,w215],[w20,w50,w109,w155,w181,w211,w215],[w20,w109,w130,w155,w181,w211,w215],[w20,w109,w134,w171,w181,w211,w217],[w20,w109,w148,w155,w181,w211,w217],[w21,w25,w109,w134,w155,w208],[w21,w109,w134,w171,w181,w208,w215],[w21,w109,w134,w171,w181,w211,w215],[w21,w109,w134,w171,w183,w211,w215],[w21,w109,w148,w155,w181,w208,w215],[w21,w109,w148,w155,w181,w211,w215],[w21,w109,w148,w155,w183,w211,w215],[w22,w25,w30,w99,w109,w155,w215],[w22,w25,w30,w105,w109,w155,w211],[w22,w25,w30,w109,w155,w205],[w22,w25,w34,w109,w155,w205],[w22,w25,w41,w109,w134,w205],[w22,w25,w50,w109,w155,w211,w215],[w22,w25,w97,w109,w134,w155],[w22,w25,w99,w109,w134,w155,w217],[w22,w25,w99,w109,w155,w173,w215],[w22,w25,w99,w124,w134,w155,w215],[w22,w25,w99,w134,w171,w215],[w22,w25,w99,w148,w155,w215],[w22,w25,w105,w109,w155,w173,w211],[w22,w25,w109,w123,w134,w155,w211],[w22,w25,w109,w124,w134,w155,w205],[w22,w25,w109,w130,w155,w211,w215],[w22,w25,w109,w132,w155,w205],[w22,w25,w109,w134,w149,w205],[w22,w25,w109,w134,w155,w208],[w22,w25,w109,w134,w157,w205],[w22,w25,w109,w134,w171,w205],[w22,w25,w109,w134,w171,w211,w217],[w22,w25,w109,w136,w155,w205],[w22,w25,w109,w148,w155,w205],[w22,w25,w109,w148,w155,w211,w217],[w22,w25,w109,w155,w173,w205],[w22,w30,w60,w99,w109,w155,w215],[w22,w30,w68,w109,w155,w181,w215],[w22,w30,w92,w99,w155,w181,w215],[w22,w30,w97,w109,w155,w181,w215],[w22,w30,w99,w109,w155,w178,w215],[w22,w30,w99,w109,w155,w199,w215],[w22,w30,w99,w124,w155,w181,w215],[w22,w30,w104,w109,w155,w181,w215],[w22,w34,w99,w124,w155,w181,w215],[w22,w34,w104,w109,w155,w181,w215],[w22,w35,w42,w109,w181,w211,w215],[w22,w36,w60,w109,w155,w215],[w22,w36,w99,w124,w155,w181,w215],[w22,w36,w109,w119,w155,w181,w215],[w22,w37,w44,w109,w181,w211,w215],[w22,w41,w64,w148,w181,w211,w215],[w22,w41,w99,w124,w134,w181,w215],[w22,w41,w99,w148,w181,w215],[w22,w41,w104,w109,w134,w181,w215],[w22,w41,w105,w148,w181,w211,w215],[w22,w43,w60,w109,w134,w215],[w22,w43,w99,w124,w134,w181,w215],[w22,w43,w99,w148,w181,w215],[w22,w43,w109,w119,w134,w181,w215],[w22,w50,w99,w109,w155,w181,w215],[w22,w50,w109,0xabab0000abab0000,w155,w181,w215],[w22,w50,w109,w155,w178,w211,w215],[w22,w50,w109,w155,w181,w205,w215],[w22,w51,w109,w155,w181,w211,w215],[w22,w52,w99,w109,w155,w181,w215],[w22,0x54fc545454fc5454,w109,w155,w181,w211,w215],[w22,w60,w99,w109,w155,w173,w215],[w22,w60,w99,w134,w171,w215],[w22,w60,w99,w148,w155,w215],[w22,w60,w109,w134,w168,w215],[w22,w60,w109,w145,w155,w215],[w22,w64,w130,w155,w181,w211,w215],[w22,w65,w134,w171,w181,w211,w215],[w22,w65,w148,w155,w181,w211,w215],[w22,w67,w109,w134,w155,w181,w211],[w22,w68,w109,w134,w155,w178],[w22,w68,w109,w134,w155,w181,w217],[w22,w68,w109,w155,w173,w181,w215]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_0 : LevelN true stop_T 6 stop_d_6_0 := levelStep_fast (nl := 185) (nx := stop_x_5) (decHints stop_P 811 [0x48f4e0e9f75f4171,0xdf10fe1f999e086f,0x1f890dfc1f1e00c0,0x3cf09977440010f5,0x78e01e7115b77f9f,0xe41e04008e11e700,0x339e1996e1fd1e11,0xe10e72e01e71158f,0xbe00af0440040e01,0x41990df21885e088,0x3ce00e302e32a0df,0x11af50f68fe61df3,0x4f4cf78ff2f01c2f,0xa2fb3d88f448d8df,0x1f98f96f3da41df9,0xa2820cf1f85f2aff,0xc71df3df1f3da6f8,0xfbf4f3da8f4a4f42,0x8f448d8d3d5cf5a2,0x1af068fd61df3db,0x3fe2fa81df88224b,0x4d2fa1f931df882d,0xe3f052f61f00700,0x5d2f03f1e0d1f2e,0x1e0720e3f0e05050,0xd81df82861f0e044,0x5425fb44221e003f,0x106e71e1080f2a4f,0x23fb44225e400e21,0xea0e235e9332ea0e,0x227e9331ea7e2332,0xf42fb5e9330e90e3,0xd3af44233f42fb33,0x4ffb091df88224b3,0x41dfbe9332ea1e21,0x775b426cf45b422d,0x661e1e9f97cf75f,0x990010e010889e10,0x64f65b02f13f65f8,0xe31e81e3993e502f,0x2f35b35593f3553,0xb056e00e544002e5,0xe03003e31e0555b5,0xa3f5b441e01e3038,0xfe00b00882e00b00,0xf82f0f7f02f23f00,0xc5b5b23f25f89954,0xdf190df0e07701be,0x90df003be054f190,0x82f440e0440ab1e1,0xdf05b5b1e057e044,0x5b445030b23f6eb0,0xe3001e393f64f13f,0x3e36e01e2b1e00,0x1e1336e0333e00e3,0x3001e3889e1001e8,0xe01b336e0333e00e,0xbe03c870df870df2,0x3c154f1e870df003,0x1e2b1e00e3001e3,0x9e02c442e0ab336e,0x2fdb0df05b5b1e05,0x4e5b633991e32c18,0x3fa3f5b35b3553e3,0x28f55ffb84f2e5b2,0x4f8b83f882cf8bfb,0xf8b45f895b90f0c7,0x1f5b74f8b94f8902,0x8f88225b280df8b7,0x70f70f110408b3,0xf3f040e072f02efb,0xb0abab0ab00111e4,0x2cf0e10f3f074e0d,0x40062f02e8b002cf,0xdb0ab0edb00111e,0xb44db20fabab444e,0xa3f5b445b420fdbd,0x8dadb26fdbdba224,0xf2cf26ffb8bfb04f,0x4af73f990df0112c,0x110e2cf0e005f3e0,0x70f0d7f3e02a0df0,0xf02efb1118f70f00,0xf0e00e1fbfb1e046,0xf95f442fbfb1e035,0x4fe7f1e01e83e038,0xe7f8b8807]) stop_cfg (stop_l_5) stop_n_5 rfl (by decide +kernel)
def stop_d_6_1 : List (List Nat) := [[w22,w69,w109,w134,w155,w181,w215],[w22,w92,w99,w155,w173,w181,w215],[w22,w97,w109,w155,w173,w181,w215],[w22,w99,w109,w120,w134,w155],[w22,w99,w109,w129,w155,w181,w215],[w22,w99,w109,w130,w155,w181,w215],[w22,w99,w109,w155,w173,w178,w215],[w22,w99,w109,w155,w173,w199,w215],[w22,w99,w110,w134,w155,w181,w215],[w22,w99,w119,w134,w171,w181,w215],[w22,w99,w119,w148,w155,w181,w215],[w22,w99,w124,w134,w155,w178,w215],[w22,w99,w124,w134,w155,w199,w215],[w22,w99,w124,w134,w168,w181,w215],[w22,w99,w124,w134,w171,w181,w215],[w22,w99,w124,w145,w155,w181,w215],[w22,w99,w124,w148,w155,w181,w215],[w22,w99,w124,w155,w173,w181,w215],[w22,w99,w130,w155,w181,w215],[w22,w99,w134,w155,w171,w199,w215],[w22,w99,w134,w171,w178,w215],[w22,w99,w134,w171,w181,w215,w217],[w22,w99,w134,w171,w199,w215],[w22,w99,w148,w155,w178,w215],[w22,w99,w148,w155,w181,w215,w217],[w22,w99,w148,w155,w199,w215],[w22,w100,w109,w134,w155,w181,w215],[w22,w104,w109,w134,w155,w181,w186],[w22,w104,w109,w134,w155,w181,w217],[w22,w104,w109,w134,w171,w181,w215],[w22,w104,w109,w148,w155,w181,w215],[w22,w104,w109,w155,w173,w181,w215],[w22,w105,w130,w155,w181,w211,w215],[w22,w106,w134,w171,w181,w211,w215],[w22,w106,w148,w155,w181,w211,w215],[w22,w109,w119,w134,w155,w199,w215],[w22,w109,w119,w134,w168,w181,w215],[w22,w109,w119,w145,w155,w181,w215],[w22,w109,w121,w134,w155,w215],[w22,w109,w130,w155,w178,w211,w215],[w22,w109,w130,w155,w181,w205,w215],[w22,w109,w134,w159,w181,w211,w215],[w22,w109,w134,w161,w181,w211,w215],[w22,w109,w134,w163,w181,w211,w215],[w22,w109,w134,w169,w181,w211,w215],[w22,w109,w134,w171,w177,w181,w215],[w22,w109,w134,w171,w181,w191,w215],[w22,w109,w134,w171,w181,w196,w211],[w22,w109,w134,w171,w181,w205,w217],[w22,w109,w134,w171,w181,w208,w215],[w22,w109,w134,w171,w181,w211,w216],[w22,w109,w134,w171,w183,w211,w215],[w22,w109,w140,w155,w181,w211,w215],[w22,w109,w141,w155,w181,w211,w215],[w22,w109,w143,w155,w181,w211,w215],[w22,w109,w146,w155,w181,w211,w215],[w22,w109,w148,w155,w177,w181,w215],[w22,w109,w148,w155,w181,w191,w215],[w22,w109,w148,w155,w181,w196,w211],[w22,w109,w148,w155,w181,w205,w217],[w22,w109,w148,w155,w181,w208,w215],[w22,w109,w148,w155,w181,w211,w216],[w22,w109,w148,w155,w183,w211,w215],[w23,w25,w109,w134,w155,w211],[w23,w64,w109,w134,w155,w181,w211],[w23,w109,w134,w171,w181,w211,w215],[w23,w109,w148,w155,w181,w211,w215],[w24,w30,w99,w109,w155,w181,w215],[w24,w50,w109,w155,w181,w211,w215],[w24,w99,w109,w155,w173,w181,w215],[w24,w99,w134,w171,w181,w215],[w24,w99,w148,w155,w181,w215],[w24,w109,w130,w155,w181,w211,w215],[w25,w30,w88,w105,w155,w181,w211],[w25,w30,w97,w109,w155,w181,w211],[w25,w30,w105,w109,w155,w176,w211],[w25,w31,w105,w109,w155,w181,w211],[w25,w41,w105,w148,w181,w211],[w25,w50,w109,w155,w176,w211,w215],[w25,w50,w109,w155,w181,w205,w211],[w25,w55,w109,w155,w181,w211,w215],[w25,w56,w109,w134,w155,w208],[w25,0x55005500ffaaffaa,w109,w134,w155,w211],[w25,w62,w134,w171,w181,w205],[w25,w62,w148,w155,w181,w205],[w25,0xaa000000aaff0000,w109,w119,w134,w155,w215],[w25,w88,w105,w155,w173,w181,w211],[w25,w97,w109,w155,w173,w181,w211],[w25,w99,w130,w155,w181,w211,w215],[w25,w105,w109,w118,w134,w155],[w25,w105,w109,w119,w134,w155],[w25,w105,w109,w155,w172,w181,w211],[w25,w105,w109,w155,w173,w176,w211],[w25,w105,w130,w155,w181,w211],[w25,w109,w116,w119,w134,w155],[w25,w109,w119,0xaaff00ffaaff0000,w134,w155,w215],[w25,w109,w119,w132,w155,w215],[w25,w109,w119,w134,w149,w215],[w25,w109,w119,w134,w155,w205],[w25,w109,w119,w134,w157,w215],[w25,w109,w119,w136,w155,w215],[w25,w109,w123,w134,w155,w181,w211],[w25,w109,w124,w134,w155,w205],[w25,w109,w127,w155,w181,w211,w215],[w25,w109,w130,w155,w176,w211,w215],[w25,w109,w130,w155,w181,w205,w211],[w25,w109,w134,w155,0xff00000055000000,w208],[w25,w109,w134,w155,w176,w208],[w25,w109,w134,w155,0xffaaffaa55005500,w211],[w25,w109,w134,w155,w203,w206],[w25,w109,w134,w155,w203,w208],[w25,w109,w134,w157,w181,w208],[w25,w109,w134,w169,w181,w211],[w25,w109,w134,w171,w181,w208],[w25,w109,w136,w155,w181,w208],[w25,w109,w146,w155,w181,w211],[w25,w109,w148,w155,w181,w208],[w26,w62,w109,w134,w155,w181,w205],[w26,w62,w109,w134,w155,w205],[0xff00ffffff0000,w109,w134,w157,w181,w211],[w28,w30,w105,w109,w155,w181,w211],[w28,w50,w109,w155,w181,w211,w215],[w28,w105,w109,w155,w173,w181,w211],[w28,w109,w130,w155,w181,w211,w215],[w28,w109,w134,w155,w181,w208],[w29,w81,w99,w171,w181,w211,w215],[0x5af000005af0000,w109,w134,w162,w181,w211,w215],[0x5ff000005050000,w109,w134,w159,w181,w211,w215],[w30,w58,w104,w109,w155,w181,w215],[w30,w64,w109,w155,w181,w186,w211],[w30,w68,w97,w109,w155,w181,w211],[w30,w68,w109,w155,w178,w181,w211],[w30,w72,w109,w155,w181,w211,w215],[w30,w73,w109,w155,w181,w211,w215],[w30,w74,w99,w109,w155,w181,w215],[w30,w74,w109,w155,w181,w205,w215],[w30,w75,w109,w155,w181,w211,w215],[w30,w76,w109,w155,w181,w211,w215],[w30,w77,w109,w155,w181,w205,w211],[w30,w81,w99,w171,w181,w211,w215],[w30,w81,w109,w155,w199,w211,w215],[w30,w82,w109,w155,w181,w211,w215],[w30,w83,w109,w155,w181,w211,w215],[w30,w84,w104,w109,w155,w181,w215],[w30,w85,w109,w155,w181,w211,w215],[w30,w87,w109,w155,w199,w211,w215],[w30,w88,w99,w155,w181,w211,w215],[w30,w90,w109,w155,w181,w211,w215],[w30,w91,w109,w155,w181,w211,w215],[w30,w93,w109,w155,w181,w211,w215]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_1 : LevelN true stop_T 6 stop_d_6_1 := levelStep_fast (nl := 185) (nx := stop_x_5) (decHints stop_P 645 [0x5b0c76fd9f0cc0df,0xf81f0b023f8b895b,0x35fb0f6e0780df81,0x46ffb0072ffb0b0f,0x7fb0f0e062f8b0fb,0xf3e005f08f00b0fd,0xdbdb84fdba228f04,0xf8b89abdb80f51e4,0xdf280df8b5b5be7,0x156f400134f2028,0xb55442eabdb2e45b,0xf83f45f55f71fabd,0xf181df13f94f1e90,0xdf1b0df000e280d,0x5b5b1e080e01e81b,0x34f1b054f76f0700,0xf1e031e01b6f36f0,0xe5441e0280df280d,0xfd9f04005b5b3e03,0xe09c001056fab082,0x50e0b01df1c0df3,0x2f3f00441e072005,0x64f45f5b428b828,0xec0e034f56f00101,0x5f25f000bae0f7f0,0x3f45f5b4494f5b46,0x40e0101b0e010e09,0x10ab0e010e07cf00,0x100889e1001e10e0,0x25b245b8b24f2100,0xdf2b0df005b5b8b8,0xe05b5b1e084e02b0,0x5b5b3e052e0441,0xf02fc6f8b5c24f5b,0xb0e107e45e00e98c,0x4494a3f445b5b45,0x991e186f10e066e,0xe04e1991e186f16e,0x6e41e04e1009e70,0xf1c88b7d5af0fd0e,0xc6f9c8f5429cf423,0x995e0c2f8e0913f,0xa95af0e95e0f2f8e,0xc6f6e49acf0e468c,0xe0fdee064f8cf4e4,0xc0fd0e09910f10f1,0x8c0e099890df8e08,0xf0033de00e10f6e0,0xf6e08c0e09910f10,0x99c1f8e08c09951,0x49499509e170df5e,0xf4c6f5b58cf5bacf,0x3e89e0101e89e093,0x301e3be010999e0,0xe02e80e0101e7bbe,0x103e79e0101e7b3,0x2e2b0104e700e76e,0x104ae0101e7b3e0,0x37431102e402e44e,0x4513edc0e1170df3,0x3e37e1881e1780e1,0xe0d6f5b25b42d6f2,0xbcff51dfb71df883,0xf6fbd0df3de6f44f,0xa5f395fd2f831df5,0x4f8b2d8f74f307f2,0x4f3061df24b32254,0x24b6af78fb5f6af4,0x17fe8f0e3224b332,0x224b290f90f3a0df,0x3224b3224b3]) stop_cfg (stop_l_5) stop_n_5 rfl (by decide +kernel)
def stop_d_6_2 : List (List Nat) := [[w30,w95,w109,w155,w181,w211,w215],[w30,w99,w109,w120,w155,w181,w211],[w30,w99,w109,w155,w177,w181,w215],[w30,w99,w109,w155,w181,w191,w215],[w30,w99,w109,w155,w181,w196,w211],[w30,w104,w109,w155,w176,w181,w215],[w30,w104,w109,w155,w181,w200,w215],[w30,w109,w121,w155,w181,w211,w215],[w30,w109,w155,w181,w189,w211,w215],[w30,w109,w155,w181,w190,w211,w215],[w30,w109,w155,w181,w191,w205,w215],[w30,w109,w155,w181,w192,w211,w215],[w30,w109,w155,w181,w196,w211],[w31,w88,w109,w155,w181,w211,w215],[w32,w60,w99,w155,w181,w211,w215],[w32,w81,w99,w155,w181,w211,w215],[0x11bb000011bb0000,w109,w142,w155,w181,w211,w215],[0x11ff000011110000,w109,w140,w155,w181,w211,w215],[w34,w48,w109,w181,w211,w215],[w34,w76,w109,w155,w181,w211,w215],[w34,w109,w155,w181,w196,w211],[w36,w109,w120,w155,w181,w211],[w36,w109,w155,w181,w196,w211],[0x4455445544444444,w88,w155,w181,w211,w215],[0x44ee444444ee4444,w109,w155,w181,w211,w215],[0x44ee44ee44444444,w109,w155,w181,w211,w215],[w38,w41,w109,w181,w211,w215],[w38,w109,w150,w181,w211,w215],[0x44ee44eecccccccc,w109,w155,w181,w211,w215],[0x44eecccc44eecccc,w109,w155,w181,w211,w215],[0x44eeeeee44eeeeee,w99,w155,w181,w211,w215],[0x44ff444444444444,w109,w155,w181,w211,w215],[w39,w41,w109,w181,w211,w215],[w39,w109,w149,w181,w211,w215],[w41,w68,w148,w181,w211,w215],[w41,w76,w109,w134,w181,w211,w215],[w41,w97,w148,w181,w211,w215],[w41,w104,w148,w181,w211,w215],[w41,w104,w148,w181,w215],[w41,w109,w134,w181,w196,w211],[w41,w109,w140,w181,w211,w215],[w41,w109,w142,w181,w211,w215],[w43,w68,w148,w181,w211,w215],[w43,w97,w148,w181,w211,w215],[w43,w109,w120,w134,w181,w211],[w43,w109,w134,w181,w196,w211],[0x5055505550505050,w88,w134,w181,w211,w215],[0x50fa505050fa5050,w109,w134,w181,w211,w215],[0x50fa50fa50505050,w109,w134,w181,w211,w215],[0x50fa50faf0f0f0f0,w109,w134,w181,w211,w215],[0x50faf0f050faf0f0,w109,w134,w181,w211,w215],[w47,w99,w134,w171,w181,w211,w215],[w47,w99,w134,w181,w211,w215],[0x50ff505050505050,w109,w134,w181,w211,w215],[w48,0x8c008c008c8c8c8c,w109,w181,w211,w215],[w48,w109,w132,w181,w211,w215],[w48,w109,w136,w181,w211,w215],[w48,w109,0xdcffdcffdcdcdcdc,w181,w211,w215],[w48,w109,w148,w181,w211,w215],[w50,0x54ff000054ff0000,w109,w155,w181,w211,w215],[w50,0x54ff545454ff5454,w109,w155,w181,w211,w215],[w50,w74,w109,w155,w181,w211,w215],[w50,w92,w109,w155,w181,w211,w215],[w50,w109,w155,w177,w181,w211,w215],[w50,w109,w155,w181,w186,w211,w215],[w50,w109,w155,w181,0xff540000ff540000,w211,w215],[w50,w109,w155,w181,0xff545454ff545454,w211,w215],[w50,w109,w155,w181,w191,w211,w215],[w50,w109,w155,w181,w199,w211,w215],[w50,w109,w155,w181,0xffabff00ffabff00,w211,w215],[w50,w109,w181,w184,w211,w215],[w50,w109,w181,w188,w211,w215],[w50,w109,w181,w204,w211,w215],[w50,w111,w181,w211,w215],[w50,w115,w181,w211,w215],[w50,w167,w181,w211,w215],[w51,w109,w155,w176,w181,w211,w215],[w52,w60,w109,w155,w181,w211,w215],[w52,w68,w109,w155,w181,w211,w215],[w52,w81,w109,w155,w181,w211,w215],[w52,w97,w109,w155,w181,w211,w215],[w52,w109,w155,w181,w199,w211,w215],[0x5454fcfcfcfcfcfc,w97,w109,w155,w181,w211,w215],[0x54fc545454fc5454,w92,w109,w155,w181,w211,w215],[0x54fc54fc54545454,w88,w109,w155,w181,w211,w215],[w55,w109,w155,w181,w211,w215],[w58,w104,w109,w155,w173,w181,w215],[w59,w101,w109,w134,w155,w181,w215],[w60,w99,w109,w152,w173,w181,w215],[w60,w99,w130,w155,w181,w211,w215],[w60,w99,w148,w152,w155,w181,w215],[w60,w109,w129,w155,w181,w211,w215],[w60,w109,w134,w155,w196,w211],[0x5550ff005550ff00,w99,w109,w134,w155,w181,w215],[w62,w134,w159,w181,w211,w215],[w62,w140,w155,w181,w211,w215],[w63,w109,w118,w134,w155,w181,w215],[w63,w109,w119,w134,w155,w181,w215],[w64,w109,w123,w134,w155,w181,w211],[w64,w109,w155,w173,w181,w186,w211],[w64,w130,w155,w176,w181,w211,w215],[w65,w92,w134,w155,w181,w211,w215],[w67,0xaaaa000055550000,w109,w134,w155,w181],[w67,w109,w134,w155,w181,0xffff5555ffffaaaa],[w68,w97,w109,w155,w173,w181,w211],[w68,w99,w130,w155,w181,w211,w215],[w68,w99,w134,w166,w171,w181,w215],[w68,w109,w129,w155,w181,w211,w215],[w68,w109,w134,w155,w179,w211],[w68,w109,w134,w155,w180,w211],[w68,w109,w134,w155,w181,w207],[w68,w109,w134,w155,w181,w208],[w68,w109,w155,w173,w178,w181,w211],[w68,w130,w155,w181,w211,w215],[0x5555ffffaaaa0000,w109,w134,w155,w181,w211],[0x5555ffffff00ff00,w109,w134,w155,w181,w211],[0x55aa55aa55005500,w109,w134,w155,w211,w215],[w70,0xaa550000aa550000,w109,w134,w155,w211,w215],[0x55aa55aaff00ff00,w109,w134,w155,w211,w215],[w71,w109,w134,w155,w211,w215],[w72,w109,w155,w173,w181,w211,w215],[0x55ff000000ff0000,w104,w109,w134,w155,w181,w215],[w73,w109,w155,w173,w181,w211,w215],[w74,w99,w109,w155,w173,w181,w215],[w74,w99,w134,w171,w181,w215],[w74,w99,w148,w155,w181,w215],[w74,w109,w130,w155,w181,w211,w215],[w74,w109,w155,w173,w181,w205,w215],[w75,w109,w134,w155,w181,w211,w217],[w75,w109,w155,w173,w181,w211,w215],[w76,w104,w109,w134,w155,w181,w215],[w76,w109,w134,w171,w181,w211,w215],[w76,w109,w148,w155,w181,w211,w215],[w76,w109,w155,w173,w181,w211,w215],[w77,w109,w134,w155,w181,w208],[w77,w109,w155,w173,w181,w205,w211],[w81,w99,w109,w152,w173,w181,w215],[w81,w99,w130,w155,w181,w211,w215],[w81,w99,w134,w152,w171,w181,w215],[w81,w99,w134,w166,w171,w181,w215],[w81,w99,w148,w152,w155,w181,w215],[w81,w99,w171,w173,w181,w211,w215],[w81,w99,w171,w175,w181,w211,w215],[w81,w109,w129,w155,w181,w211,w215],[w81,w109,w134,w152,w155,w199,w215],[w81,w109,w155,w173,w199,w211,w215],[w81,w134,w155,w171,w199,w211,w215],[w81,w134,w171,w199,w211,w215],[w81,w148,w155,w199,w211,w215],[w82,w109,w155,w173,w181,w211,w215]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_2 : LevelN true stop_T 6 stop_d_6_2 := levelStep_fast (nl := 185) (nx := stop_x_5) (decHints stop_P 694 [0x31df8bfbc5ffbccf,0x33a4f5b32c8f28f6,0xf8fa8f2b5cfa80df,0xb7af2dcf43f4cf33,0x2bb8f2365f8b3224,0x4ab3390e438af32b,0xaf44f422418fb4f4,0xf02b06e4aaf04049,0xe0b0fb0f002be91d,0xe02b72f13e00efb1,0x224e04002bf91df0,0x3e4003e400be41e0,0x27f12e0221e02200,0xe4005e400222e011,0x4040113e040e003f,0x1000fe45e00e401e,0x1f1004fe41e1f3f1,0x7e40033039e42e16,0x3e040e005fe40e10,0x8b5e00e401e40411,0x362f14e08b8b2e0,0x333e0770700330e,0x333e0333e0331e,0xf3290df290df24b2,0xe01e300337fbcfba,0x8e7300332e0112,0x33e71e01e33e01e3,0x41df40034e7335c3,0x48df0f240e103e45,0xb8d43d3df0f248d2,0x2453fc0f45b5b245,0xd4cdcd2453f2433f,0xbcbc44bcbcae4cdc,0xe45e5bbe4bcbcbe4,0x1ebc14fe41ebc0cf,0xf9aa242be5b18fe4,0xdf5baa226fcafec,0xf5ba99fcfa3d3dcc,0x8d291fa92acdcd91,0xe9446e91e49a92a,0xf981df503f09f882,0x271df825bf41dfe2,0xfbc5f44570ff1ffb,0x19f446e0df55ff4f,0xe084fcafccf5270f,0xdf50e198f4cf85f7,0xdf0047ff80dff80,0x1101105e4000e74a,0x993e01024bdcf35b,0x5f449441c2882e10,0x7e05b4275b80e74a,0x5e0885e0886e02e8,0x4a5f6e4e7f1c8388,0x81e02e507f83f56e,0x91e0994e02e85e08,0xe196f78f2af7e09,0x4f44f8b822305032,0x4e0290df290df004,0xe0440044f44f000c,0x4fcd0df1e0cd0df2,0x5033266d8ff0f44,0xd3995e0223044022,0x29c5d57ffba28237,0xf38224bb5ffbd8f4,0xc37f290df24b5d29,0x424227f39f361df0,0x7ffcf44fa235d67f,0xf49f44fc41dfbaf7,0x6f061dfa22b39f87,0x77f2af57f29f67f9,0xf66f6af77f57f66f,0xf87f0e10e030e029,0xe09c1e011361dfe6,0x66f67f9af66f0e12,0x3a2320e066f]) stop_cfg (stop_l_5) stop_n_5 rfl (by decide +kernel)
def stop_d_6_3 : List (List Nat) := [[w83,w109,w155,w173,w181,w211,w215],[0xaa000000fa000000,w101,w109,w134,w155,w181,w215],[w84,w104,w109,w155,w173,w181,w215],[w85,w109,w155,w173,w181,w211,w215],[w87,w99,w130,w155,w181,w211,w215],[w87,w109,w155,w173,w199,w211,w215],[w87,w134,w171,w199,w211,w215],[w87,w148,w155,w199,w211,w215],[w88,w99,w155,w173,w181,w211,w215],[w88,w104,w134,w155,w181,w215],[w88,w109,0xae0cae0caeaeaeae,w155,w181,w211,w215],[w88,w109,w155,w172,w181,w211,w215],[w88,w134,w155,w181,w198,w215],[w88,w134,w164,w181,w211,w215],[w88,0xeeaaeeaaeeeeeeee,w155,w181,w211,w215],[0xaa00aa00faf0faf0,w109,w173,w181,w211,w215],[w90,w109,w155,w173,w181,w211,w215],[w91,w109,w155,w173,w181,w211,w215],[w92,w96,w134,w155,w181,w211,w215],[w92,w109,0xae0caeaeae0caeae,w155,w181,w211,w215],[w92,w109,w130,w155,w181,w211,w215],[w93,w109,w155,w173,w181,w211,w215],[0xaa00aaaaaaffaaaa,w109,w134,w155,w181,w211,w215],[w95,w109,w134,w155,w181,w211,0xfffffffff0f0f0f0],[w95,w109,w155,w173,w181,w211,w215],[0xaa55aa55aaaaaaaa,w134,w155,w181,w211,w215],[w96,w109,w134,w155,w181,w211,w215],[w96,w124,w134,w155,w181,w211,w215],[w96,w134,w155,w181,w211,w215],[w97,w99,w130,w155,w181,w211,w215],[w97,w99,w134,w166,w171,w181,w215],[w97,w109,0xaeae0c0c0c0c0c0c,w155,w181,w211,w215],[w97,w109,w129,w155,w181,w211,w215],[w97,w130,w155,w181,w211,w215],[w97,w134,w171,w181,w208,w215],[w97,w148,w155,w181,w208,w215],[w98,w134,w171,w181,w207,w215],[w98,w134,w171,w181,w211,w215],[w98,w148,w155,w181,w207,w215],[w98,w148,w155,w181,w211,w215],[w99,w104,w134,w171,w181,w215],[w99,w104,w148,w155,w181,w215],[w99,w109,w120,w134,w152,w155,w181],[w99,w109,w120,w155,w173,w181,w211],[w99,w109,w134,w152,w155,w181,w196],[w99,w109,w152,w173,w181,w199,w215],[w99,w109,w155,w173,w177,w181,w215],[w99,w109,w155,w173,w181,w191,w215],[w99,w109,w155,w173,w181,w196,w211],[w99,w109,w173,w181,w204,w215],[w99,w119,w134,w171,w181,w215],[w99,w119,w148,w155,w181,w215],[w99,w120,w134,w155,w171,w181,w211],[w99,w120,w134,w171,w181,w211],[w99,w120,w148,w155,w181,w211],[w99,w124,w134,w155,w181,w215,w217],[w99,w125,w134,w171,w181,w211],[w99,w125,w148,w155,w181,w211],[w99,w130,w155,w178,w181,w211,w215],[w99,w130,w155,w181,w199,w211,w215],[w99,w134,w155,w171,w181,w196,w211],[w99,w134,w159,w181,w211,w215],[w99,w134,w163,w181,w211,w215],[w99,w134,0xfafafafa5050fafa,w181,w211,w215],[w99,w134,w171,w177,w181,w215],[w99,w134,w171,w179,w211,w215],[w99,w134,w171,w180,w211,w215],[w99,w134,w171,w181,w185,w215],[w99,w134,w171,w181,w191,w215],[w99,w134,w171,w181,w193,w215],[w99,w134,w171,w181,w196,w211],[w99,w134,w171,w181,w207,w215],[w99,w134,w171,w181,w208,w215],[w99,w134,w171,w181,w211,w216],[w99,w134,w171,w181,w211,w218],[w99,w134,w171,w181,w211,w219],[w99,w134,w171,w182,w211,w215],[w99,w134,w171,w183,w211,w215],[w99,w140,w155,w181,w211,w215],[w99,w143,w155,w181,w211,w215],[w99,0xeeeeeeee4444eeee,w155,w181,w211,w215],[w99,w148,w155,w177,w181,w215],[w99,w148,w155,w179,w211,w215],[w99,w148,w155,w180,w211,w215],[w99,w148,w155,w181,w185,w215],[w99,w148,w155,w181,w191,w215],[w99,w148,w155,w181,w193,w215],[w99,w148,w155,w181,w196,w211],[w99,w148,w155,w181,w207,w215],[w99,w148,w155,w181,w208,w215],[w99,w148,w155,w181,w211,w216],[w99,w148,w155,w181,w211,w218],[w99,w148,w155,w181,w211,w219],[w99,w148,w155,w182,w211,w215],[w99,w148,w155,w183,w211,w215],[w100,w109,w134,w155,w181,w200,w215],[w101,w109,w134,w155,w181,0xffaaff00fffaff00,w215],[w101,w109,w173,w181,w215],[w102,w134,w171,w181,w211,w215],[w102,w148,w155,w181,w211,w215],[w103,w134,w171,w181,w211,w215],[w103,w148,w155,w181,w211,w215],[w104,w109,w120,w134,w155,w181],[w104,w109,w134,w155,w181,w196],[w104,w109,w155,w173,w176,w181,w215],[w104,w109,w155,w173,w181,w200,w215],[w104,w130,w155,w181,w211,w215],[w104,w130,w155,w181,w215],[w105,w130,w155,w176,w181,w211,w215],[w106,w124,w134,w155,w181,w211,w215],[w109,w110,w134,w155,w181,w186,w211],[w109,w114,w134,w155,w181,0xfffaff00fffaff00,w215],[w109,w114,w173,w181,w215],[w109,w116,w119,w134,w155,w181,w222],[w109,w116,w119,w134,w155,w181,0xffffffffffff0000],[w109,w116,w134,w155,w181,w211,w222],[w109,w117,w119,w134,w155,w181,w215],[w109,w117,w134,w155,w181,w208,w215],[w109,w117,w134,w155,w181,w211,w215],[w109,w117,w134,w155,w181,w215],[w109,w118,w123,w134,w155,w181,w215],[w109,w119,w134,w155,w181,w205,w222],[w109,w119,w134,w155,w181,w208,w215],[w109,w119,w134,w155,w183,w211,w215],[w109,w119,w134,w155,w183,w215],[w109,w119,w134,w155,w185,w215],[w109,w120,w134,w168,w181,w211],[w109,w120,w145,w155,w181,w211],[w109,w121,w155,w173,w181,w211,w215],[w109,w122,w134,w155,w181,w211,w217],[w109,w123,w134,w155,w181,w211,w221],[w109,w123,w134,w155,w181,w211,w223],[w109,0xaaffaaaaaaaaaaaa,w134,w155,w181,w211,w217],[w109,w124,w134,w155,w181,w196,w211],[w109,w124,w134,w155,w181,w211,w216],[w109,w125,w134,w155,w181,w208],[w109,w125,w134,w155,w183,w211],[w109,w127,w155,w181,w211,w215],[w109,w129,w155,w181,w199,w211,w215],[w109,w130,w155,w177,w181,w211,w215],[w109,w130,w155,w181,w186,w211,w215],[w109,w130,w155,w181,w191,w211,w215],[w109,w130,w155,w181,w199,w211,w215],[w109,w133,w155,w181,w196,w211],[w109,0xcc44cccccc44cccc,w155,w181,w196,w211],[w109,w134,w150,w181,w196,w211],[w109,w134,w151,w181,w196,w211],[w109,w134,w155,w168,w181,w196,w211],[w109,w134,w155,w171,w181,w196,w211],[w109,w134,w155,w177,w199,w215]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_3 : LevelN true stop_T 6 stop_d_6_3 := levelStep_fast (nl := 185) (nx := stop_x_5) (decHints stop_P 838 [0xf8224b320ec4f232,0x7f2d8f5425238259,0x30e03a0df3a0df1,0xf3a0df3a0df0e10e,0x12e02b03b0df3b0d,0xf2233a0df8e0df0e,0x95c5c92993e0fb0d,0x333e08c5af993443,0x2e0401e7100e70e0,0x33e90c0c1ea99221,0x2b50fa232a2320e9,0xd422b4b8d23e61df,0x1dfa21dfdafa2328,0xb1af331e0daf32b6,0x442533d61df368f2,0x275b1e824ba5f449,0xf0e44e5b4a9944b9,0x55c6f545f54e4a5,0xe044e01e7000e70e,0xe701e76e01e40e10,0x44e01e701e78e01,0x10e046e01e40440e,0x21e021e14e01e40e,0x4400e2110441e02,0xdf19ffb441e0441e,0xcffb8bfb271df571,0xf04f271dfb0feafe,0xcda6ffaf79f98f69,0x385b5b3225bcd57f,0x30bf8a80dfa80df3,0xf97f85f3a41df21f,0xb47f5ba4b33a6f21,0x20e020556ea3e5,0xe0220401e71e022,0x1dfeaf8b1e41e044,0x8fb0f571dfb0f63,0x9f4e10e0dc0df0e0,0x1671df15f0f21df8,0xe12e0b0f005f100e,0xeb0f19fb4fb0f4,0x20e0eccc0dfd7f1,0x8e41e0220e0ae70e,0xfcd94f24f507f900,0x1f43f97f34571fb5,0x5e0df14e021ffaf2,0x3d17e01199f370df,0xa90df481dfa90df,0xf1e036e01e70e16e,0x1e701e74e01e980d,0xe076e01e701e76e0,0xa80df3e030e09e71,0x30e05e73e024e01e,0xdf031df881df10e0,0x1e703e73e011581,0x6e76e01e7004e78e,0x76e04e76e04e24e0,0x402218e06e74e06e,0x16e03d3d2218e00e,0x5b5b3e054e01e40e,0xe01e40e10e0403e4,0x44e01e40e10e044,0x5c0df5e09c09e43e,0xe44e02203e47e0df,0x9f1bf21f12e09c05,0x442e041e021f21f7,0xe42e12e046e01e40,0x222e04e40e044e01,0x2e40e044e02e400,0xe042e04e40e044e,0xfa6e2b81df1e04e4,0x9f41dfd3fb81df59,0xe04e44e04e200cfe,0xf015e07e43e06e74,0x1e0831df09f7e0d1,0x428822931dfd81df,0x41e538f55dcf00fe,0xe4f6fa1f7afe8f5e,0x12f8cfd6f5b5b0cf,0xfb14f12ffba05fe2,0xbf58f2bf3cf00fe9,0x991e01148f1f9f2,0xe0100e1f70f86f1e,0xefb7e0991e100991,0x10e0fbfb5e046f16,0x117425f8ba23235f,0x3e4995e0999e0740,0x5bcd2e40e90e49cf,0xda4f453f95f5bc8f,0x331e0331e0517fc,0xff8f0bf331e0331e,0xf8af3bf369f12b21,0x331e0169f2b21]) stop_cfg (stop_l_5) stop_n_5 rfl (by decide +kernel)
def stop_d_6_4 : List (List Nat) := [[w109,w134,w155,w181,w187,w211],[w109,w134,w155,w181,w191,w196],[w109,w134,w155,w181,0xff55ff5500aa00aa,w211],[w109,w134,w155,w183,w194,w211],[w109,w134,w155,w191,w199,w215],[w109,w134,w155,w196,w199,w211],[w109,w134,0xf0faf0f0f0faf0f0,w181,w196,w211],[w109,w134,w156,w181,w196,w211],[w109,w134,w158,w159,w181,w211,w215],[w109,w134,0xfa00fa00fa50fa50,w181,w211,w215],[w109,w134,w161,w181,w211,w215],[w109,w134,0xfa50f0f0fa50f0f0,w181,w211,w215],[w109,w134,0xfa50fa50f0f0f0f0,w181,w211,w215],[w109,w134,0xfa50fa50faf0faf0,w181,w211,w215],[w109,w134,0xfa50fa50fafafafa,w181,w211,w215],[w109,w134,0xfa50faf0fa50faf0,w181,w211,w215],[w109,w134,w163,w181,w211,w215],[w109,w134,0xfafa505050505050,w181,w211,w215],[w109,w134,w168,w181,w196,w211],[w109,w134,w171,w181,w196,w211],[w109,0xcceecccccceecccc,w155,w181,w196,w211],[w109,w135,w155,w181,w196,w211],[w109,0xee000000eeee0000,w140,w155,w181,w211,w215],[w109,w140,w149,w181,w211,w215],[w109,w141,w155,w181,w211,w215],[w109,0xee44ccccee44cccc,w155,w181,w211,w215],[w109,0xee44ee44cccccccc,w155,w181,w211,w215],[w109,w142,w150,w181,w211,w215],[w109,0xee44ee44eeeeeeee,w155,w181,w211,w215],[w109,w143,w155,w181,w211,w215],[w109,0xeeee444444444444,w155,w181,w211,w215],[w109,w145,w155,w181,w196,w211],[w109,w148,w155,w181,w196,w211],[w109,w155,w173,w181,w189,w211,w215],[w109,w155,w173,w181,w190,w211,w215],[w109,w155,w173,w181,w191,w205,w215],[w109,w155,w173,w181,w192,w211,w215],[w109,w155,w173,w181,w196,w211]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_4 : LevelN true stop_T 6 stop_d_6_4 := levelStep_fast (nl := 185) (nx := stop_x_5) (decHints stop_P 179 [0x331e00e375f5e9f,0xe0331e0331e0331e,0x99f331e0331e0331,0x2e08b8b3e0d5f7cb,0xbf791df4bfbd0df1,0x8b8b3e08b8b1e04,0xe07e5f14e08b8b3e,0xa90df3d12e08b8b1,0xb5b3e0a90df891df,0xdff5f1a1df7e0775,0xf3a1df1030e01991,0x331e0331e015bfa9,0xe100e40440e14e0,0x221e02212e010e0,0x4414e0443e0443e,0x1f7e01e43e02212e,0xbf21f10e02b0b9f2,0x1f33bf3326623326,0x333e2b88f2]) stop_cfg (stop_l_5) stop_n_5 rfl (by decide +kernel)
def stop_d_6 : List (List Nat) := (stop_d_6_0 ++ (stop_d_6_1 ++ (stop_d_6_2 ++ (stop_d_6_3 ++ stop_d_6_4))))
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := (LevelN_append stop_l_6_0 (LevelN_append stop_l_6_1 (LevelN_append stop_l_6_2 (LevelN_append stop_l_6_3 stop_l_6_4))))
def stop_x_6 := toC16 stop_d_6
set_option maxHeartbeats 0 in
theorem stop_n_6 : 638 = stop_d_6.length := by decide +kernel
def stop_d_7_0 : List (List Nat) := [[0xaa00aa,w109,w134,w155,w181,w194,w211],[w0,w22,w99,w109,w134,w155,w181,w215],[w0,w22,w109,w134,w171,w181,w211,w215],[w0,w22,w109,w148,w155,w181,w211,w215],[w0,w92,w109,w134,w155,w181,w211,w215],[w0,w109,w124,w134,w155,w181,w211,w215],[w0,w109,w134,w155,w181,w186,w211],[0xaaaa0000,w68,w109,w134,w155,w181,w211],[0xaaaa0000,w99,w134,w171,w181,w211,w215],[0xaaaa0000,w99,w148,w155,w181,w211,w215],[w1,w22,w25,w109,w134,w155,w211],[w1,w22,w64,w109,w134,w155,w181,w211],[w1,w22,w109,w134,w171,w181,w211,w215],[w1,w22,w109,w148,w155,w181,w211,w215],[w1,w25,w56,w109,w134,w155,w211],[w1,w25,w109,w134,w155,w176,w211],[w1,w25,w109,w134,w155,w203,w211],[w1,w25,w109,w134,w157,w181,w211],[w1,w25,w109,w134,w171,w181,w211],[w1,w25,w109,w136,w155,w181,w211],[w1,w25,w109,w148,w155,w181,w211],[w1,w28,w109,w134,w155,w181,w211],[w1,w68,w109,w134,w155,w181,w211],[w1,w77,w109,w134,w155,w181,w211],[w1,w99,w134,w171,w181,w211,w215],[w1,w99,w148,w155,w181,w211,w215],[w1,w109,w119,w134,w155,w181,w211,w215],[w1,w109,w119,w134,w155,w181,w215],[w1,w109,w125,w134,w155,w181,w211],[w1,w109,w134,w155,w181,w194,w211],[w1,w109,w134,w155,w181,w195,w211],[w2,w109,w119,w134,w155,w181,w211,w215],[w2,w109,w119,w134,w155,w181,w215],[w3,w14,w109,w173,w181,w211,w215],[w3,w50,w109,w181,w211,w215],[w3,w87,w109,w173,w181,w211,w215],[w4,w68,w109,w134,w155,w181,w211],[w4,w99,w134,w171,w181,w211,w215],[w4,w99,w148,w155,w181,w211,w215],[0xffaaffaa,w25,w109,w134,w155,w203,w211],[w5,w25,w56,w109,w134,w155,w211],[w5,w25,w99,w109,w134,w155,w181],[w5,w25,w109,w134,w155,w203,w211],[w5,w25,w109,w134,w157,w181,w211],[w5,w25,w109,w134,w171,w181,w211],[w5,w25,w109,w136,w155,w181,w211],[w5,w25,w109,w148,w155,w181,w211],[w5,w68,w99,w109,w134,w155,w181],[w5,w77,w109,w134,w155,w181,w211],[w5,w99,w109,w134,w168,w181,w215],[w5,w99,w109,w145,w155,w181,w215],[w5,w99,w134,w171,w181,w215],[w5,w99,w148,w155,w181,w215],[w5,w109,w119,w134,w155,w181,w215],[w5,w109,w125,w134,w155,w181,w211],[w5,w109,w134,w155,w181,w197,w215],[w6,w22,w109,w134,w155,w181,w215],[w6,w25,w109,w134,w155,w181,w211],[w6,w62,w109,w134,w155,w181,w215],[w6,w109,w134,w171,w181,w211,w215],[w6,w109,w148,w155,w181,w211,w215],[w7,w22,w99,w109,w134,w155,w181,w215],[w7,w22,w109,w134,w171,w181,w211,w215],[w7,w22,w109,w148,w155,w181,w211,w215],[w7,w25,w109,w134,w155,w211,w215],[w7,w92,w109,w134,w155,w181,w211,w215],[w7,w92,w134,w155,w181,w211,w215],[w7,w109,w134,w155,w178,w211,w215],[w7,w109,w134,w155,w181,w205,w215],[w8,w63,w109,w134,w155,w181,w211,w215],[w8,w105,w109,w134,w155,w181,w211,w215],[w8,w109,w134,w155,w181,w211,w215],[0x550000ffff0000,w109,w134,w155,w181,w211,w215],[w9,w88,w134,w155,w181,w211,w215],[0x5500ff00000000,w109,w134,w155,w181,w211,w215],[0x55ffff00000000,w109,w134,w155,w181,w211,w215],[0xaa000000000000,w109,w134,w155,w181,w211,w215],[w10,w22,w109,w134,w171,w181,w211,w215],[w10,w22,w109,w148,w155,w181,w211,w215],[w10,w30,w99,w109,w155,w181,w211,w215],[w10,w30,w109,w155,w181,w211,w215],[w10,w34,w109,w155,w181,w211,w215],[w10,w36,w109,w155,w181,w211,w215],[w10,w41,w109,w134,w181,w211,w215],[w10,w43,w109,w134,w181,w211,w215],[w10,w60,w109,w134,w155,w211,w215],[w10,w92,w134,w155,w181,w211,w215],[w10,w99,w109,w134,w152,w155,w181,w215],[w10,w99,w109,w155,w173,w181,w211,w215],[w10,w99,w134,w171,w181,w211,w215],[w10,w99,w148,w155,w181,w211,w215],[w10,w109,w124,w134,w155,w181,w211,w215],[w10,w109,w133,w155,w181,w211,w215],[w10,w109,0xcc44cccccc44cccc,w155,w181,w211,w215],[w10,w109,w134,w150,w181,w211,w215],[w10,w109,w134,w151,w181,w211,w215],[w10,w109,w134,w155,w181,w191,w215],[w10,w109,w134,w155,w181,w196,w211],[w10,w109,w134,w155,w181,w211,w216],[w10,w109,w134,w155,w199,w211,w215],[w10,w109,w134,0xf0faf0f0f0faf0f0,w181,w211,w215],[w10,w109,w134,w156,w181,w211,w215],[w10,w109,w134,w168,w181,w211,w215],[w10,w109,w134,w171,w181,w211,w215],[w10,w109,0xcceecccccceecccc,w155,w181,w211,w215],[w10,w109,w135,w155,w181,w211,w215],[w10,w109,w145,w155,w181,w211,w215],[w10,w109,w148,w155,w181,w211,w215],[w10,w109,w155,w173,w181,w211,w215],[w10,w124,w134,w155,w181,w211,w215],[w12,w64,w104,w109,w134,w155,w181,w215],[w12,w64,w109,w134,w155,w181,w211,w215],[w12,w104,w109,w134,w155,w181,w211,w215],[w12,w104,w109,w134,w155,w181,w215],[w12,w109,w134,w155,w181,w211,w215],[0xaa0000aaaa0000,w109,w134,w155,w181,w211,w215],[0xaa0000aaaaaaaa,w109,w134,w155,w181,w211,w215],[0xaa0000ffff0000,w109,w134,w155,w181,w211,w215],[w13,w30,w109,w155,w181,w211,w215],[w13,w34,w109,w155,w181,w211,w215],[w13,w35,w109,w155,w181,w211,w215],[w13,w41,w109,w134,w181,w211,w215],[w13,w42,w109,w134,w181,w211,w215],[w13,w56,w109,w134,w155,w211,w215],[w13,w57,w109,w134,w155,w211,w215],[w13,w88,w134,w155,w181,w211,w215],[w13,w109,w132,w155,w181,w211,w215],[w13,w109,w133,w155,w181,w211,w215],[w13,w109,0xcc44cc44cccccccc,w155,w181,w211,w215],[w13,w109,w134,w149,w181,w211,w215],[w13,w109,w134,w150,w181,w211,w215],[w13,w109,w134,0xf050f050f0f0f0f0,w181,w211,w215],[w13,w109,w134,w155,w181,w194,w211],[w13,w109,w134,w155,w181,w211,w215],[w13,w109,w134,w155,w181,w211,0xffffffff00aa00aa],[w13,w109,w134,w155,w183,w211,w215],[w13,w109,w134,w155,w202,w211,w215],[w13,w109,w134,w155,w203,w211,w215],[w13,w109,w134,0xf0faf0faf0f0f0f0,w181,w211,w215],[w13,w109,w134,w156,w181,w211,w215],[w13,w109,w134,w157,w181,w211,w215],[w13,w109,w134,w170,w181,w211,w215],[w13,w109,w134,w171,w181,w211,w215],[w13,w109,0xcceecceecccccccc,w155,w181,w211,w215],[w13,w109,w135,w155,w181,w211,w215],[w13,w109,w136,w155,w181,w211,w215],[w13,w109,w147,w155,w181,w211,w215],[w13,w109,w148,w155,w181,w211,w215],[w13,w109,w155,w173,w181,w211,w215],[w13,w126,w134,w155,w181,w211,w215]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 638) (nx := stop_x_6) (decHints stop_P 2633 [0x543df00643df5e0,0x75f332e0b3fb3f1,0xd50e1f10f10981df,0x1fc2f701051fc1ff,0x3c2dfc1ff2f40105,0xfe1f010033dc55c,0xf2b2e3533b13df01,0xe3c2f5f2f02b343d,0x482df7e0982df000,0x71e0885e0682df10,0x7ce2df70bb206c6c,0xfe2df0e09f2df07,0xe7002e72e15f2df1,0xbbb0e4df2df46e01,0xe0a03df0e0ab40b,0x40e1603df10003df,0xf2b13e01e42e10e0,0xe1f6f6e12e2b0c1d,0x1c1df889e100661,0xfebdb43f07bf0c8f,0x1df1b3c4b1dfda1d,0xdff8f03c1df0102b,0xab2cfb1dfabeb8b1,0x3d1df1e010db1df,0x1e8c5e012d1df16e,0xe00b9e0991e1f1f1,0x1e84e02e1ce1df10,0x19bf10e08bf7e010,0x90df9e0101e7b0ae,0x2e82e10f1df10e0c,0x1df74e0101e7b3e0,0xf1df10e03c00e71f,0x104e700e71e04e12,0xf1df10e0d90df9e0,0x1e7b3e02e2b0e13,0x2c02e44f1df42e01,0xe4004e15f1df10e0,0x10e00b9e0102e402,0xdfae00e83e011abf,0xe011682df10e0382,0x2df10e00bae02e87,0x1b1b0e0995e011d9,0xe70bb206c6c71e0,0xee2df0e0af2df0,0x2e72e15f2df1e1,0x1e40e0abab6e01e7,0xb03df0e0ab40bbbb,0x3df1e100ff2df0e0,0x1e42e10e040e160,0x70f323df70f70f4e,0xf70f00b823dfa22,0xf00eec1e01723df7,0x4b4b200423df123d,0x923df0e0a204e20,0xf1f1e0227e00b0e,0xe0a204e204b4b23e,0xdf1000b0e0533df0,0x1433df10780df780,0xf5e022002e10e05e,0xe0b3fb3f12e0643d,0xb101e202fe01e7b6,0xf4f10fd3f61f500,0xf22a24b4b20e022,0xf1efda23dffd0e1,0x2f10f077440010f1,0xe3e2f10ffd2e10fd,0x31e948f1e9332bf0,0x2e92e32ea3e9322e,0xe4062df9e4993233,0xfe40ebc5e4d52df3,0x2df8b935e41ebc0a,0xc0c0e8b3e98b8bcb,0xe91e0c2ea2e93320,0x54e0a82df0099235,0xdf1e02e87e0582df,0x5e702d2df0e0113,0x884f2df801b1b10e,0x3df8e01e701e70e0,0xe05e404d2df0e021,0x1e5503df50abab10,0x1df3ee01e40440e0,0x2f2e13e33e05e3ee,0x11e31e1fd10e00e9,0xee1993e1d1f1fd1,0xc0d4fd4fa1fd4f7e,0xe11e1c001c1c52f1,0x3373f3e3003ee102,0xe34e100e18f1df11,0xe02e71e13e35e12,0x1152f11e72e172e1,0xe14e9c2e104e13e7,0x2e10e02e41e13e35,0xe13e411a1f3e12e5,0xc00a2f15fa2f8e07,0xe31e01e11e1c14f1,0xdf1e102211995e11,0xe1c4e100760df760,0xe9d000e760df0e00,0x1e104b4b11009900,0xe6d4e052e100aa,0xf10e09900e760df0,0xdf5e70f2dfbe71bb,0xf0e73e088770e760,0xd2df1052f09fe714,0x554e4103dfbe416,0xe415f0e43e040e94,0x2efd0220a1f09f,0xfd0e10f22a24b4b2,0x7441eec1efda23df,0x1fd2e10f36f10f07,0x121a14b122e10d1f,0x90e10339e1fdfd10,0x3e03302204e7b009,0xaf0e07b7b73f3e7b,0xf001e83e03e8be00,0x8ee0610e00b9e002,0x115e00d1002f106e,0x3b3b72e00e87e088,0xae73e0453df70220,0x3df46e01e70e10e0,0xae43e04400e20416,0x221ec0b3e04e40e0,0x2f2010a3f23f81f0,0x3323f93f4010a3f8,0xe301fe12e313155,0x3224b7c2df1113f0,0xb2df30382f2b93f3,0x4f2b64f1e39c2dff,0x7b6e12e7b12b0e35,0xe2b05502e7b02b3e,0x111e013f3e7b3e01,0x201007744d70df10,0x7440555e31e2b202,0xe2b120e103e7b007,0xf003e7b8e14e7b10,0x5e19b2df16e06c2d,0x2200e3b0553e033,0xe021e11e06300e20,0x2ae31e9c2e05e35,0x2200e3b2e08e37e,0xb3f0e10e06300e20,0xfca1dfebdb2331e0,0xdf3b1dffa1dfe70d,0xeb7b1df40083f0b1,0xfeb1dfab1dfcbfab,0xc0c24b0076fbb1d,0x55fb12df8a12df82,0x323d65f333d26f2b,0x22330c0c32230e4b,0x22df2b30e53e3633,0xf2b033d32b2b84f3,0x4400e20e02bf22d,0x3db22df00441e10e,0xe02b432df2b0e01e,0x551e10e0aa00e20,0xa90df0e02bd22df0,0x3b0e03642df3000e,0xf00771e10e02200e,0x42df30e03303e32d,0x10e0a200e4b0e039,0x30e03442df00661e,0xf2e14e0e82df1e03,0x2f65ff3f6e01372d,0xc334e14e02000e17,0x3d9d2df8828224b0,0x820c0c62f3d3d72f,0x33ddd2df8cd2dfa2,0xf3d3df3f3b01df3d,0x3d0bb200e6c1e062,0xe11f2df10e0be2df,0xe13f2df0e16f2df0,0xf4e01e3d0e12e030,0xbbbb200cf2df3c0d,0xe1203df10e0ab40,0x3d1403df0e1703df,0xf1e01e3d0e13e03d,0xdf333dfa224b7c2d,0x1e03383f2b76f233,0x10e0a300e2005d2b,0x331e0c33df00551e,0xa300e2003b2b0e0,0xe0d33df00551e10e,0xf30a200e4b1e0331,0x33df00661e10e001,0xaa00e4b1e0331e0e,0x3df00661e10e0230,0x743df5e0331e0f3,0x331e0443df1e021,0x3df0e2b753df2b1e,0xf0e3943df32b2bd3,0x10503843df33f33d,0xe5c1e0331e1443df,0xe0630dcdc3005500,0x25e0331e0b3f0e10,0x1843df1e1743df10,0x302200e3b1e0331e,0x3df00dcdc1e10e06,0x200e3b1e0331e094,0xdcdc1e10e08302,0xe3b1e0333e0a43df,0x10e0e43df3d02200,0x1e0553df00dcdc1e,0xd02200e3b1e01e3d,0x771e10e0353df3,0xd0e10e030e0653df,0x3b3b30022b0e01e3,0x5c5c1e10e04b30,0x52b0e0331e0753df,0xe10e04b303b3b200,0x33e0853df005c5c1,0x2e3dc53df3d0e03,0xf005c5c1e10e04ba,0xdf0e03d3d1e0263d,0x4400e200063df3c0,0x363df00441e10e0,0xdf3c0df0e12e02b,0x3aa3322330c0c3ed,0xf7b30e63e3aa30e2,0xe3d18f3d33d863d,0x2df8c2df32b2b0e3,0x992df0e3e7f7e39c,0x71f305c3f0301c,0x24b4b20220e00e15,0xf1c1c538f0e18228,0x5f0110e0413df094,0xf08f46f04f35f000,0x1e2b202201145ff7,0xf2b34fb3f1e2b6e3,0xe3b1e05e7b00325,0x52e00e600e200220,0x1e01e7b1e0b3f5e1,0xe600e2002200e3b,0xb3f5e15510052e0,0xe2b120e101e7b7e,0x3e1b3f2e1004e7b1,0x32230e4b32115e7b,0xdf406e94e36333e9,0xe101e400e21e0032,0xe21e0332df405e42,0x2df703e45e11e400,0x101e703b3b71e074,0x71e0842df705e72e,0x3e75e11e704b4b,0xdf009900fe0b82df,0x4e02009900fe0d82,0xe2004b2b0e0336e1,0xe01e38e10e0a300,0x10e0a300e2005c2b,0xe2003b2b0e0338e,0x4b1e0338e10e0a30,0x338e10e0230aa00e,0xe0dc30a200e4b1e0,0xaa00e4b1e0338e10,0x127e0338e10e0230,0x2200e3b1e0335e,0xe0338e10e06300e2,0xe0331e1543df1e15,0xdcdc3005500e5c1,0x4e1643df2e10e063,0x55e0335e025e0330,0x2200e3b1e0335e0,0xe3b1e0338e10e063,0x338e10e06302200,0x10e0a302200e3b1e,0x2203b3b71e01e38e,0x1e79e177f43df70,0x53df702203b3b71e,0xe01e7100e76e1771,0x4b303b3b30022b0,0x20052b0e0338e10e,0x338e10e04b303b3b,0xb303b3b30022b0e0,0x3df40e0338e10e04,0x449e11e4099404d5,0x400e204f53df40e0,0x3e9344102e44e11e,0x7e94e3aa31e9aa33,0x4e06c2df001e90e3,0x336e1]) stop_cfg (stop_l_6) stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 : List (List Nat) := [[0xaa00aa000000aa,w109,w134,w155,w181,w211,w215],[0xaa00aa000a000a,w109,w134,w155,w181,w211,w215],[w14,w17,w109,w173,w181,w211,w215],[w14,w22,w109,w134,w171,w181,w211,w215],[w14,w22,w109,w148,w155,w181,w211,w215],[w14,w30,w41,w109,w181,w211,w215],[w14,w30,w99,w109,w155,w181,w211,w215],[w14,w30,w109,w150,w181,w211,w215],[w14,w30,w109,w155,w181,w205,w211,w215],[w14,0xc8c0c8c0c8c0c8c,w109,w150,w181,w211,w215],[w14,0xcae0cae0cae0cae,w109,w155,w181,w211,w215],[w14,w34,w41,w109,w181,w211,w215],[w14,w34,w109,w150,w181,w211,w215],[w14,w38,w109,w155,w181,w211,w215],[w14,w41,w79,w109,w181,w211,w215],[w14,w41,w109,w133,w181,w211,w215],[w14,w41,w109,w134,w181,w211,w215],[w14,w41,w109,w135,w181,w211,w215],[w14,w41,w109,w138,w181,w211,w215],[w14,w41,w109,w148,w181,w211,w215],[w14,w41,w109,w173,w181,w211,w215],[w14,w42,w109,w134,w181,w211,w215],[w14,w43,w109,w134,w181,w211,w215],[w14,w46,w109,w134,w181,w211,w215],[w14,w50,w109,w155,w181,w211,w215],[w14,w62,w134,w171,w181,w211,w215],[w14,w62,w148,w155,w181,w211,w215],[w14,w64,w134,w171,w181,w211,w215],[w14,w64,w148,w155,w181,w211,w215],[w14,w66,w134,w155,w181,w211,w215],[w14,w70,w109,w134,w155,w211,w215],[w14,w88,w134,w155,w181,w211,w215],[w14,w92,w134,w155,w181,w211,w215],[w14,0xaa0aaa0aaa0aaa0a,w134,w155,w181,w211,w215],[w14,w99,w109,w155,w173,w181,w211,w215],[w14,w99,w134,w171,w181,w211,w215],[w14,w99,w148,w155,w181,w211,w215],[w14,w104,w109,w134,w155,w181,w215],[w14,w105,w134,w171,w181,w211,w215],[w14,w105,w148,w155,w181,w211,w215],[w14,0xaaaaaaaa0a0a0a0a,w134,w155,w181,w211,w215],[w14,w108,w134,w155,w181,w211,w215],[w14,w109,w130,w155,w181,w211,w215],[w14,w109,w133,w150,w181,w211,w215],[w14,w109,w134,w149,w181,w211,w215],[w14,w109,w134,w150,w181,w211,w215],[w14,w109,w134,0xf050f050f0f0f0f0,w181,w211,w215],[w14,w109,w134,w151,w181,w211,w215],[w14,w109,w134,w154,w181,w211,w215],[w14,w109,w134,0xf0f0f0f0f050f050,w181,w211,w215],[w14,w109,w134,w155,w181,w196,w211],[w14,w109,w134,w155,w181,w208,w215],[w14,w109,w134,w155,w181,0xffff0000ff550000,w215],[w14,w109,w134,w155,w181,w211,w216],[w14,w109,w134,w155,w183,w211,w215],[w14,w109,w134,w155,w199,w211,w215],[w14,w109,w134,w155,w202,w211,w215],[w14,w109,w134,w162,w181,w211,w215],[w14,w109,w135,w150,w181,w211,w215],[w14,w109,w142,w155,w181,w211,w215],[w14,w109,w148,w150,w181,w211,w215],[w14,w109,w150,0xfcdcfcdcfcdcfcdc,w181,w211,w215],[w14,w109,w150,w173,w181,w211,w215],[w14,w109,w152,w173,w181,w211,w215],[w14,w109,w155,0xfc54fc54fc54fc54,w181,w211,w215],[w14,w109,w155,w173,w181,w205,w211,w215],[w14,w111,w134,w155,w181,w211,w215],[w14,w115,w134,w155,w181,w211,w215],[w14,w124,w134,w155,w181,w211,w215],[w14,w126,w134,w155,w181,w211,w215],[0xaa00aa00fa00fa,w109,w134,w155,w181,w211,w215],[0xaa00aa00ff00aa,w109,w134,w155,w181,w211,w215],[w15,w30,w109,w155,w181,w211,w215],[w15,w34,w109,w155,w181,w211,w215],[w15,w41,w109,w134,w181,w211,w215],[w15,w64,w134,w155,w181,w211,w215],[w15,w105,w134,w155,w181,w211,w215],[w15,w109,0xcc44cc4444444444,w155,w181,w211,w215],[w15,w109,w134,0xf050f05050505050,w181,w211,w215],[w15,w109,w134,w155,w203,w211,w215],[w15,w109,w134,0xf0faf0fafafafafa,w181,w211,w215],[w15,w109,w134,w171,w181,w211,w215],[w15,w109,0xcceecceeeeeeeeee,w155,w181,w211,w215],[w15,w109,w148,w155,w181,w211,w215],[w15,w109,w155,w173,w181,w211,w215],[0xaa00aaf0faf0fa,w109,w134,w155,w181,w211,w215],[0xaa00aaffaaffaa,w109,w134,w155,w203,w211,w215],[0xaa00aaffff00aa,w109,w134,w155,w181,w211,w215],[0xaa00ff00000000,w109,w134,w155,w181,w211,w215],[0xaaaaaa00000000,w109,w134,w155,w181,w211,w215],[0xaaaaaa0000aaaa,w109,w134,w155,w181,w211,w215],[w16,w30,w109,w155,w181,w211,w215],[w16,w34,w109,w155,w181,w211,w215],[w16,w41,w109,w134,w181,w211,w215],[w16,w109,0xcc444444cc444444,w155,w181,w211,w215],[w16,w109,w134,0xf0505050f0505050,w181,w211,w215],[w16,w109,w134,0xf0fafafaf0fafafa,w181,w211,w215],[w16,w109,w134,w171,w181,w211,w215],[w16,w109,0xcceeeeeecceeeeee,w155,w181,w211,w215],[w16,w109,w148,w155,w181,w211,w215],[w16,w109,w155,w173,w181,w211,w215],[0xaaffff00000000,w109,w134,w155,w181,w211,w215],[0xae00ae00ae00ae,w109,w130,w155,w181,w211,w215],[w17,w50,w109,w181,w211,w215],[0xfa00aa00fa00aa,w109,w134,w155,w181,w211,w215],[0xfa00fa00aa00aa,w109,w134,w155,w181,w211,w215],[w20,w22,w109,w134,w171,w181,w211,w215],[w20,w22,w109,w148,w155,w181,w211,w215],[w20,w30,w109,w155,w181,w211,w215],[w20,w34,w109,w155,w181,w211,w215],[w20,w41,w109,w134,w181,w211,w215],[w20,w109,w124,w134,w155,w181,w211,w215],[w20,w109,w132,w155,w181,w211,w215],[w20,w109,0xcc00cccccccccccc,w155,w181,w211,w215],[w20,w109,w134,w149,w181,w211,w215],[w20,w109,w134,0xf000f0f0f0f0f0f0,w181,w211,w215],[w20,w109,w134,w155,w177,w181,w215],[w20,w109,w134,w155,w181,w186,w211],[w20,w109,w134,w155,w181,w211,w217],[w20,w109,w134,0xf0fff0f0f0f0f0f0,w181,w211,w215],[w20,w109,w134,w157,w181,w211,w215],[w20,w109,w134,w171,w181,w211,w215],[w20,w109,0xccffcccccccccccc,w155,w181,w211,w215],[w20,w109,w136,w155,w181,w211,w215],[w20,w109,w148,w155,w181,w211,w215],[w20,w109,w155,w173,w181,w211,w215],[w21,w109,w134,w155,w181,w208,w215],[w21,w109,w134,w155,w181,w211,w215],[w21,w109,w134,w155,w183,w211,w215],[0xff000000aa0000,w109,w134,w155,w181,w211,w215],[w22,w25,w30,w109,w155,w211,w215],[w22,w25,w34,w109,w155,w211,w215],[w22,w25,w41,w109,w134,w211,w215],[w22,w25,w99,w109,w134,w155,w215],[w22,w25,w105,w109,w134,w155,w181,w211],[w22,w25,w105,w109,w134,w155,w211],[w22,w25,w109,w124,w134,w155,w211,w215],[w22,w25,w109,w132,w155,w211,w215],[w22,w25,w109,w134,w149,w211,w215],[w22,w25,w109,w134,w155,w177,w215],[w22,w25,w109,w134,w155,w181,w205],[w22,w25,w109,w134,w155,w186,w211],[w22,w25,w109,w134,w155,w205],[w22,w25,w109,w134,w155,w205,w215],[w22,w25,w109,w134,w155,w211,w217],[w22,w25,w109,w134,w157,w211,w215],[w22,w25,w109,w134,w171,w181,w211,w215],[w22,w25,w109,w134,w171,w211,w215],[w22,w25,w109,w136,w155,w211,w215],[w22,w25,w109,w148,w155,w181,w211,w215]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 638) (nx := stop_x_6) (decHints stop_P 2862 [0xe2002200e3b1e0,0xe3b1e033ae10e063,0xbe11ea00e2002200,0xa3e4b30e23b3b2e3,0x33286f21e2b2e32e,0xbaa323344990e3aa,0xf1bacebdb20202b2,0xbeb4d4040e02fa1d,0x4b232004ab1dfaba,0x2e30e234c330e24b,0x28b55324b22336e7,0x33224f24ba12df88,0xa230e4b32580df1d,0xea442b662e32e2a3,0x2df5536995c32331,0x230e4b32122df5f1,0xa442b662e32e2a3a,0x334b4b30e232331e,0xb992e30e4b339b9b,0x132df4032335e4b2,0xe03e44e12e040f40,0x5e11e20e0232df42,0x4c4c21e0442e03e4,0xe7c5e10e4232df40,0x340f40f333e02200,0x72e30e230e23b3b2,0xb20e040f2022336e,0x4c22e03e25e10e4,0xe25e11e203b3b21e,0x5e11e20e04c32e03,0x232234c331e03e4b,0x1e34e72e32e23b3b,0x40e04c401e2331e7,0x2e03e45e144042df,0xe32ea3e234c330e1,0x1e2331e91e34e92,0x4b4b71e077003c70,0x3c33e05e75e11e70,0xea200e4b1e06300,0x4c1e0222e05ea5e1,0xe035e120040f200e,0xf20f4c456f3e0330,0xf5b5b18f2e42e220,0x220f49b9bbe4a52d,0x14b4b21e1422441e,0x72e00e25e10e2122,0xe45e12e43e20e13e,0xe100e22e03e42e00,0x3e211c6f11e0221,0x441e101e400e20e,0x22de01e411acf11e,0x1a204e204b4b23e0,0x9e16e0200225e05e,0x3305e18e0200330,0x880e35e02e34e020,0xa232cd2df8a2828b,0xe0a580df580dffc3,0xbb200e6c1e01b1b0,0xf2df1e11e0580df0,0x580df0e12e034e11,0xb0df0e0abab4e01e,0x11e0ab40bbbb2000,0x14e09c2e1203df1e,0xe0441e0df0b0df0e,0xa204e204b4b25e11,0x2c6f1e2acf22e00e,0xe71e07700221e02,0x440e05e72e076e1,0xe00e44e11e400440,0x2e33e0550e03e42,0xf3302fe0200337e,0x2e42e24c48cf80f8,0xb9b5e4a33df5584f,0xe04e424f0e480f49,0xe0330be10e02e9b0,0xea002300ea00e4b1,0x200e4b1e0330ce11,0x1e0330be10e01e7c,0x1ea002300ea00e4b,0xea00e4b1e0330ce1,0x330ce11ea002300,0xdcdc3005200e4b1e,0xe4b1e0330ce11ea0,0xce11ea0023005500,0xe2b853df2b1e0330,0xa43df32b2bc33df0,0xf12e00e3e33df0e3,0x4e1443df10b3fb3,0xdc005500e5c1e033,0x1e7b0be10e06600e,0xcdc3005500e5c1e0,0x1e0330be10e0630d,0x30dcdc3005500e5c,0xe5c1e0330be10e06,0xe60dcdc3005500,0x304e1643df7e122e,0xe1743df10e027e03,0x1e0339e027e03306,0xae12001e7c200e9b,0x7c0e07c9b0e12e03,0xe40e0330be10e02e,0xe4e53df409b9b200,0x220e13e09b9b8e10,0x6e11e20e53df40e0,0xe9ba3440e12e00e4,0x331ea7b662e32ea5,0xe2a3aa2b2b1e31ea,0x662e32ea4b4b2330,0x30e2b3323344227b,0x4b5b5b33aa3aa993,0x44227b552e32ea5e,0x7b7baa991e33ea33,0x32e2a339b9b33aa3,0xe33ea331ea7b992e,0x553c4f969aa2b2b1,0x37b32663df5463df,0x1e255330ea3e32,0x3e3231e02248f1e2,0x1efb86f7efb330ea,0xe05e18e01e27e323,0x5e23b3b231e20220,0xa21df5e20554e300,0x552e3be22b2b0022,0xb4b2b2b200117e20,0xf70df1e90e8b0e94,0x93022df332b3e91e,0x2c402b2e92b2b6e,0xe03e45e17e40e21e,0x6e703b3b71e03c76,0x2009906fe03e75e1,0x3b2b0e01e7b04fe0,0xce153e0aa00e200,0xaa00e4b1e01e7b0e,0x7b0e0ce163e027b0,0x3b1e0997e055e01e,0xe13c3e067b02200e,0x3b3b71e01e7b0e0c,0x78e173e0ac70220,0xe3b0022b1e05e72e,0xe0ce12c2e00e5c00,0xe2004d40e01e7b0,0x3e42e00e46e17e4,0xe90ef70df1e90e8b,0x63df337b4e9aa7b2,0x7b7b4e97b7b4e935,0xe960df5e4b07b3e9,0x2bf5ea0225e30e05,0x120e101e7bce00ea,0x3e7bce14e7b10e2b,0x200e3b1e0220e011,0x38e10e06300e2002,0xe2002200e3b1e03e,0xe01e36e11e088300,0x8300e2002200e3b1,0xe4b321e3ae11e08,0x883322338b8b3223,0x33fbcf222df555e3,0xe21e02c9c04e31e,0xdf380df4e12e0440,0x2e04c0df4c0df380,0x200e3b1e03c30011,0x112e033034e12e02,0x200380df380df1e0,0xe31009e12e0a300e,0xe0230aa00e4b1e01,0xe3b1e01e31009e12,0x3009e12e06302200,0x33f02200e3b1e04e,0xf0e10e037e12e0ac,0x30033f33f2e01e33,0x11e090f90f303b3b,0x380df0e01e31009e,0x5e12e04400e2004d,0xdf380df0e12e09c,0xa3322338b8b3004c,0x3df556e3aa30e23a,0xe3d6f380df333f76,0x2e00e333f330e9c2,0x1e43e32e09e31e9c,0xe90f2e42e280f80f,0xf90f0e49b9b5e41,0xfee480f49b9b1e49,0x40ebc2e423e4162d,0x31e207e41ebc0dfe,0xe20556e35e23b3b2,0x23e01e2b22031df7,0xbe10ea204e203b3b,0xf8ba1dfebebdb722,0xb6b1dfdb4004cf06,0xb5320078fdbf5abd,0xe3612df2230e54b4,0x355f5f50e32e8220,0xe01e5632df50035b,0xb050e10e04400e23,0x20e3c42df31e05b5,0xe10e02200e3b3e0,0xa224b3c2df003303,0xe0a300e2005d53e0,0x52e0331e0c0f0e10,0xe10e0a300e2003b,0xe4b3e0331e0c0f,0x334e10e001f30aa,0x10e0230aa00e4b3e,0xe0335e0214e0334e,0x2e0c0fc0f30c0f52,0x51e3133df332e102,0x343df53e3dcdc335,0xe3b3e04e84cf578f,0xc0f0e101e802200,0x802200e3b3e0331e,0x1e31e0c0f0e101e,0xf00e2002200e3b3e,0x1033e10e0d43df4b,0xb3b300552e01e4bf,0x2e0334e10e04b303,0xe04b303b3b30055,0xb0df00e43e0334e1,0xe04400e200b53df5,0x2235b5b10e051e10,0x23aa33220e32c2df,0x9f5b35b82e3aa30e,0x1f91f0550e30e5ba,0xdf0e50e03e81e509,0x2e7b008631df5931,0x2202b2b6af0e2b11,0xf5f8f0226e30e520,0xc8c0e0113e300343,0xf58af0e56e31e508,0xb5e0113e3003831d,0x1e800e2002200e3,0x3994e5333e0551e1,0x9f51e35e2b0e361e,0xe59af3b9f35b3554,0xe2b0044114e5b4f0,0xe10e515b5b152e16,0xe7b00114e8111bf5,0x16bf5e13e3132e16,0xdf000b00b000ecc1,0xe088baf880e0541,0xe037f00fe07a1df,0xf00eb0df88feb0df,0xf0e0190df3af190d,0xe0b06e1dfb9faa,0xe100662e1ecf110e,0xc9affcf5e137f00f,0x1df5100b541df13e,0xe9c1e12e3112e5a4,0x811c41df00e36e15,0x6e13e33e12e3112e,0xe1ae311d41df00e3,0xe3001e3110b00e36,0x338e01b1b6e06602,0xe11e00b01e300330,0xb1033de10010e31,0xa41df01e561b3010,0x362e2b013f37e1df,0x2e00b00e50b5060e,0x2bc41df2b2b85f2b,0xc03d41df33f41df3,0xf3cfdb0df00b01ec,0xaf870df01bf5db0d,0x37f06bf3870df4,0xdf58f870df3002f,0x5870df870dfb4f87,0x3e8002e50e800e,0x800e508803fe02e5,0x8f2bf9f6e2b2e32e,0xb0b50e3113baf39,0xe33e12e30e1660e3,0x11f41df00e36e13,0xaa1dfebebdb07077,0x711b03c10e006f1b,0xb60dfb60df0e17,0xf1e13af103de198f,0xb33114af113eb60d,0x5e9c1e12e30e16b6,0x4401185f00e36e1,0xfababdb5b1dfdb04,0x2c10e0db]) stop_cfg (stop_l_6) stop_n_6 rfl (by decide +kernel)
def stop_d_7_2 : List (List Nat) := [[w22,w25,w109,w148,w155,w211,w215],[w22,w25,w109,w155,w173,w211,w215],[w22,w27,w109,w134,w155,w211,w215],[w22,w30,w64,w109,w155,w181,w211,w215],[w22,w30,w92,w109,w155,w181,w211,w215],[w22,w30,w99,w109,w155,w181,w215],[w22,w30,w105,w109,w155,w181,w211,w215],[w22,w30,w109,w124,w155,w181,w211,w215],[w22,w30,w109,w155,w178,w211,w215],[w22,w30,w109,w155,w181,w205,w215],[w22,w34,w41,w109,w181,w211,w215],[w22,w34,w64,w109,w155,w181,w211,w215],[w22,w34,w92,w109,w155,w181,w211,w215],[w22,w34,w99,w109,w155,w181,w215],[w22,w34,w105,w109,w155,w181,w211,w215],[w22,w34,w109,w124,w155,w181,w211,w215],[w22,w34,w109,w155,w178,w211,w215],[w22,w34,w109,w155,w181,w205,w215],[w22,w35,w105,w109,w155,w181,w211,w215],[w22,w36,w99,w109,w155,w181,w215],[w22,w37,w92,w109,w155,w181,w211,w215],[w22,w41,w64,w109,w134,w181,w211,w215],[w22,w41,w92,w109,w134,w181,w211,w215],[w22,w41,w99,w109,w134,w181,w215],[w22,w41,w105,w109,w134,w181,w211,w215],[w22,w41,w109,w124,w134,w181,w211,w215],[w22,w41,w109,w134,w178,w211,w215],[w22,w41,w109,w134,w181,w205,w215],[w22,w41,w109,w148,w181,w211,w215],[w22,w42,w105,w109,w134,w181,w211,w215],[w22,w43,w99,w109,w134,w181,w215],[w22,w44,w92,w109,w134,w181,w211,w215],[w22,w50,w109,w155,w181,w211,w215],[w22,0x5500555500000000,w109,w134,w155,w181,w211,w215],[w22,w60,w99,w109,w134,w155,w215],[w22,w64,w104,w109,w134,w155,w181,w215],[w22,w64,w105,w109,w134,w155,w181,w211],[w22,w64,w109,w134,w155,w181,w186,w211],[w22,w64,w109,w134,w155,w181,w211,w217],[w22,w64,w109,w134,w171,w181,w211,w215],[w22,w64,w109,w148,w155,w181,w211,w215],[w22,w64,w109,w155,w173,w181,w211,w215],[w22,w65,w109,w134,w155,w181,w211,w215],[w22,w66,w109,w134,w155,w181,w211,w215],[w22,w68,w109,w134,w155,w181,w215],[w22,w75,w109,w134,w155,w181,w211,w215],[w22,w76,w109,w134,w155,w181,w211,w215],[w22,w88,w109,w134,w155,w181,w211,w215],[w22,w90,w109,w134,w155,w181,w211,w215],[w22,w92,w99,w134,w155,w181,w215],[w22,w92,w109,w134,w165,w181,w211,w215],[w22,w92,w109,w134,w171,w181,w211,w215],[w22,w92,w109,w144,w155,w181,w211,w215],[w22,w92,w109,w148,w155,w181,w211,w215],[w22,w92,w109,w155,w173,w181,w211,w215],[w22,w93,w109,w134,w155,w181,w211,w215],[w22,w97,w109,w134,w155,w181,w215],[w22,w99,w109,w119,w134,w155,w181,w215],[w22,w99,w109,w124,w134,w155,w181,w215],[w22,w99,w109,w134,w155,w178,w215],[w22,w99,w109,w134,w155,w181,w215,w217],[w22,w99,w109,w134,w155,w199,w215],[w22,w99,w109,w134,w168,w181,w215],[w22,w99,w109,w134,w171,w181,w215],[w22,w99,w109,w145,w155,w181,w215],[w22,w99,w109,w148,w155,w181,w215],[w22,w99,w109,w155,w173,w181,w215],[w22,w99,w124,w134,w155,w181,w215],[w22,w99,w134,w171,w181,w215],[w22,w99,w148,w155,w181,w215],[w22,w104,w109,w134,w155,w181,w215],[w22,w105,w109,w134,w155,w181,w211,w221],[w22,w105,w109,w134,w155,w181,w211,w223],[w22,w105,w109,w134,w170,w181,w211,w215],[w22,w105,w109,w134,w171,w181,w211,w215],[w22,w105,w109,w147,w155,w181,w211,w215],[w22,w105,w109,w148,w155,w181,w211,w215],[w22,w105,w109,w155,w173,w181,w211,w215],[w22,w106,w109,w134,w155,w181,w211,w215],[w22,w108,w109,w134,w155,w181,w211,w215],[w22,0xaaaaaaaaaa00aaaa,w109,w134,w155,w181,w211,w215],[w22,w109,w110,w134,w155,w181,w211,w215],[w22,w109,w119,w124,w134,w155,w181,w215],[w22,w109,w122,w134,w155,w181,w211,w215],[w22,w109,w123,w134,w155,w181,w211,w215],[w22,w109,0xaaffaaaaaaaaaaaa,w134,w155,w181,w211,w215],[w22,w109,w124,w134,w155,w178,w211,w215],[w22,w109,w124,w134,w155,w181,w205,w215],[w22,w109,w124,w134,w171,w181,w211,w215],[w22,w109,w124,w148,w155,w181,w211,w215],[w22,w109,w124,w155,w173,w181,w211,w215],[w22,w109,w126,w134,w155,w181,w211,w215],[w22,w109,w130,w155,w181,w211,w215],[w22,w109,w134,w155,w177,w181,w215],[w22,w109,w134,w155,w178,w205,w215],[w22,w109,w134,w155,w181,w186,w205],[w22,w109,w134,w155,w181,w191,w215],[w22,w109,w134,w155,w181,w196,w211],[w22,w109,w134,w155,w181,w197,w215],[w22,w109,w134,w155,w181,w205,w217],[w22,w109,w134,w155,w181,w205,w223],[w22,w109,w134,w155,w181,w208,w215],[w22,w109,w134,w155,w181,w209,w215],[w22,w109,w134,w155,w181,w210,w215],[w22,w109,w134,w155,w181,w211,w216],[w22,w109,w134,w155,w183,w211,w215],[w22,w109,w134,w171,w178,w211,w215],[w22,w109,w134,w171,w181,w186,w211,w215],[w22,w109,w134,w171,w181,w203,w211,w215],[w22,w109,w134,w171,w181,w205,w215],[w22,w109,w134,w171,w181,w211,w215,w217],[w22,w109,w134,w171,w181,w211,w215,w221],[w22,w109,w134,w171,w181,w211,w215,w223],[w22,w109,w148,w155,w178,w211,w215],[w22,w109,w148,w155,w181,w186,w211,w215],[w22,w109,w148,w155,w181,w203,w211,w215],[w22,w109,w148,w155,w181,w205,w215],[w22,w109,w148,w155,w181,w211,w215,w217],[w22,w109,w148,w155,w181,w211,w215,w221],[w22,w109,w148,w155,w181,w211,w215,w223],[w22,w109,w155,w173,w178,w211,w215],[w22,w109,w155,w173,w181,w205,w215],[w23,w109,w134,w155,w181,w211,w215],[w24,w30,w109,w155,w181,w211,w215],[w24,w34,w109,w155,w181,w211,w215],[w24,w41,w109,w134,w181,w211,w215],[w24,w99,w109,w134,w155,w181,w215],[w24,w109,w134,w155,w181,w205,w215],[w24,w109,w134,w171,w181,w211,w215],[w24,w109,w148,w155,w181,w211,w215],[w24,w109,w155,w173,w181,w211,w215],[0xff00aa00aa00aa,w109,w134,w155,w181,w211,w215],[w25,0xff00ffaaaaaaaa,w109,w134,w155,w181,w211],[w25,0xff00ffffff0000,w109,w134,w155,w181,w211],[w25,w30,w88,w109,w155,w181,w211,w215],[w25,w30,w99,w109,w155,w181,w211,w215],[w25,w30,w105,w109,w155,w181,w211],[w25,w30,w109,w155,w176,w211,w215],[w25,w30,w109,w155,w181,w205,w211],[w25,w31,w109,w155,w181,w211,w215],[w25,w34,w41,w109,w181,w211,w215],[w25,w34,w105,w109,w155,w181,w211],[w25,w34,w109,w149,w181,w211,w215],[w25,w34,w109,w155,w176,w211,w215],[w25,w34,w109,w155,w181,w205,w211],[w25,w35,w105,w109,w155,w181,w211],[w25,0x4455445544444444,w109,w155,w181,w211,w215],[w25,w39,w109,w155,w181,w211,w215],[w25,w41,w105,w109,w134,w181,w211],[w25,w41,w109,w132,w181,w211,w215]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 638) (nx := stop_x_6) (decHints stop_P 2605 [0x1f9f00440e1441ab,0x5b5b1e188f1e15be,0xe8113cf111eb90df,0x7b0e35b0e3633992,0xaf27f5b35b81e35e,0xb5b58f6e5bfcf5ba,0x3303fe12e3112e55,0x2df66223a02df200,0xc8d33239f39cf20,0xb4ba5f38b35b590f,0xa5f22d8f8b0e21d4,0xdb581df552e1bdb8,0xdb331edb6cf79fdb,0x7f1d8b47f2af8b1b,0xb9f96f1b1edb95f0,0xdf590f69412df993,0xc339af307f35b1a1,0x995531d35bd8fa20,0x1df558b8b0e81e7b,0xe2b896f85b8558a,0xb4e81e7b991e50e3,0x85b82b2b9a1df2e2,0xb4f530e50e2b807f,0x4400ebc40eeb455,0xfebfbcbc0440e011,0x1010e0bcbc1eebeb,0x50402ba22df0e00e,0xeb7b1df2b04f51df,0xe057f04404d0e0bc,0xedb6d0a7f0011440,0xe00ea7f0e04d5e02,0x100bceb8b1df0441,0x5441104d57f02b2b,0x9e1515b5b1511005,0xb02e2b01e5114400,0x440e01bf9e0555b5,0x1df100061dfebdb0,0x1ebc0e029f022036,0xf5e0dbdb002edb00,0xb020e00ea7f0e0b5,0xa32df1e067febdb2,0xdf30277fe8f30703,0xac220e0ebebfca1,0x1b00110e087f022,0xac3e01e1b0edb9d,0xf0771e0db59fdb0e,0x3117f00ebebfda1d,0x100881e70ac87f03,0xe8111e79e11e8181,0x6bf9e01e802e7b01,0x1eebf04400eab400,0xeab0eeb0440e011,0x7fabab59fab0ebeb,0xe1010ebfebf77f1,0x61df90feb0770e0,0xdf0aa0d61df82100,0x2edb00110e0b61,0xfdb0e05af3e01e1b,0xf90feb30a0e0dbda,0xf4e6f352df40e067,0xeeb1ebc552df4418,0x44a9f20f20f5b5b1,0xbebbcbc5b5b752df,0x61dfbc1eeb68fbce,0x20fbceb0ebcebbce,0xfbc1af27f50f0ebc,0xf81f0b0110bc3fc3,0xf1e0481df4e0ec81,0xb5ffb070f89f70,0x2e05af8b0fbeaffb,0xdf2cf0070f19f70f,0x47f571df02cf671,0xf0301c0071f992df,0x337cf353030972d,0x720025fa92df0e9f,0xfb92df00e91df1b0,0x7ff91dfab0440034,0x2df62623c92df207,0x200c3f20bf335ba7,0x71dfc71df03c72df,0xc0df575f3050310b,0x1c1c8a8f1e82e00,0xf0095ffaf7e00b2e,0x792df03c3f0e0a4,0xdb3003ec00300fd3,0x5dbd70df0e033eb5,0x1e0c0e0ec1003eb,0xf4e00edb000edb2e,0xebdb54f0200a5f99,0xe03ebdb82f020e03,0xe090fdb564f04b0,0x320e0abeb2b93f04,0x38bc5f5b38d8d0c3,0x3eb5db30032099f,0x5e05e81e00b00b0e,0x7f1e007fb6f3e00b,0x361df6a1df020203,0xb4a1dfd61df5a1df,0xca81dfb81dfecec0,0xf57f12fec3022ece,0x9f000b00b87f7a,0xa4f1e00b5e05e80e,0x7d0df891df7d0df0,0x1b0dfb8f1b0df00,0x4e2df10f0096f97f,0x181df0a8f0c0df50,0xdf1b0baf69f991df,0xb6e010d81df04a1,0x1c0df5bf1c0df0e0,0x81df00791df5cf00,0xf02205a1df002af8,0x1b4e011dbdb0e0dc,0xb000edb0e0eaf1e0,0x2203c00dbdb00ed,0x1dbdb020a3f07af0,0x1e03c1e01b1b4e01,0xe01b0a7fa7f00edb,0xb4b06a1df00dbdb5,0xe01eab0e0091df04,0xdb0e089f2e0dbdb2,0xc00dbdb00edb000e,0x4023f012f004402,0xc3e031fdb2e01144,0xe059fab03edb0e02,0xcf8b0e2fc00dbdb5,0xe81edb0e1b99f22c,0x81df8ba6fdb1bdb3,0xfafb6ffc8b571df8,0xbe61df1edb1b1edb,0x2aaf97f1bdb1b0ed,0x3e1f4e2dfecec002,0x61dfdcf29f091df3,0xfccf1edbecd81dfb,0xa81df0541df09fd8,0x1b7edb02a3ffd2df,0xedb00751f769f00e,0x1df001b1ba7fa7f1,0xfedb1e0671df0079,0x1df03af0e0b8f004,0x7edb0423f0e2dfb8,0x4c1f4991df00eab,0xbf00daf3edb31fdb,0x4fedb1e019f005,0xb71f88f0e0891df,0x824b4b20220e0221,0xcf1c1c5e9f00e822,0xf91df000b0111e07,0xbfe8fe91dff51df,0xf1c8f0f23df1139f,0x3ebdb0770100033d,0xe08ebdb200770100,0x10090fdb5044010,0x17f00abeb540044,0x5b35b26db2df9931,0xdf0fcf5bb6f271df,0xeb5db0a13df02d70,0xec013bf3a1df3003,0x300320e03eb5db03,0x50220e30e03eb5db,0x7f575f981dfb13df,0xf03d70df00eec02e,0x1003eb5db0e23d,0x33df022020ecf00b,0x9f2b003eb5db001,0xa41df5000af2b00b,0x476f03c7af0283f,0x3ccf2a0c3302c12f,0x92f0220203fc5b,0x484f00b0033eb5db,0xb1eeb2e90f1c2df4,0xdf44f5f80f80f2ea,0xcfab79fab3eeb933,0x90f9cf1a1dfabab6,0xf8a1dfabab580f3e,0x35ecc00ab9a1df49,0x3e300306f2bdbf03,0x4e00e505e8001100,0x5e81e0cc0e02e7b,0x31103302e53e7b1e,0xa1df2bab1df1e023,0x33df0e0113e3003f,0xb1df07e7b2e2b032,0x14e7b0030b1df2bb,0xe36e0223e30e0300,0xf5cb1df001e51e03,0x800331b534e81b1d,0xc0e02e33e01e305e,0xe81e5091f91f0e0c,0x1df5db1df0e50e08,0xf0e2b112e7b0082b,0xe505e8002b2bf6,0x50023e34e02e7b4e,0x333df2e03e34e00e,0xeb1df0e56e31e503,0xe0113e30033b1df5,0xe057e31e508c8c0,0x34b1df5fb1df0e5,0xf670df1100113e30,0x8f1082e10088670d,0xf075e11e670df11b,0xe0210020e00e10c2,0x3c11270df270df4,0xdf0083e01b1df077,0x4cf004af5e01e270,0x98fb71df3bf69f07,0x2200703c1b1df1b1,0xe010071007001100,0x1e150e1005544110,0xea0df5b5b11891df,0xe10f2f045e1ea0df,0x11444e0410040e00,0x51e0cb1df04402c,0xf5e04b0df05b5b1e,0xdf991df0478f003c,0xdfab1f9fc71df3a1,0x11004400402ccb1,0xe8990e0100410040,0x5b85b558b8b3e5b0,0xe7b2e81e5b97f50f,0xb7e5b0e899880e30,0x5bb6f1af5b85b2e7,0x8f830e80e7b2e81e,0xe0de80e520220885,0x87bf53c1df0220,0xe2b112e7b1c1df5,0x22b0e522b2b0c1df,0x1e58b8b5e8512df2,0x4c1df85b8559c1df,0x2140e1055143e2b8,0xb5b150e10e055101,0x88121e2b001e1515,0x11e031013b120e10,0x33001e11e8180e,0xb7e03e1b1e102211,0xdf8c1df8d0df2e00,0xf7c1df2b0df008d0,0x4c1df6c1df02b0d,0x13e02e7b8e15e81e,0x101ec60df13b120e,0x17c1df1084e11e3c,0xe03c3c001ec60df1,0x12141ec70df0e10,0x1df1e151e101e2c1,0xdfc70df5b5b118c,0xdf227b002c2c00c7,0x338b8b9e5b1e8eb2,0xc1df5c1df5b85b88,0x23e03e7b2e81e5b6,0x23e09e804e203b3b,0x1e65e1608e17e02,0x3e38f1df316b55e1,0x9422df3e39e10100,0x98b933995c7d9339,0x3e12df324bac1df9,0xdf882312df2e02df,0x1d3399d1df55c912,0x9dc1df9b9f5b5fbf,0xe69ac1df0e98b2e,0xe98b7e9ed1df9944,0x39afcc1df4e9fbf0,0x35b533559e1df56e,0xe52e30e8cc1df93,0x5bae1df2e30e54e3,0xe54e3955fbf9335e,0x22df9932e5b4f330,0xe30e5c33cbcb0e34,0xf933cb3e5c45c5c2,0x3352e30e7bdc1d,0x922df402e4732df4,0xe00e10de42e107e4,0xf1df446e0441e010,0x10402e12e05e44,0x10e02405e4832df4,0x3e010e00e10be42e,0x44e0555b5b051e1,0xe100555e010e00e1,0xe46e0555b5b050,0x6e0441e0111bf14e,0x40010402e12e07e4,0xe22df004e4006b,0x10be42e101e400e2,0xa0f93e044010e00e,0x95e144832df40a0f,0xe00e1044e02b2b9,0x1f1df776e0221e01,0xe7ec1df7112e07e7,0x705e7e42df700101,0xe10be72e100e5c,0x10e]) stop_cfg (stop_l_6) stop_n_6 rfl (by decide +kernel)
def stop_d_7_3 : List (List Nat) := [[w25,w41,w109,w134,w176,w211,w215],[w25,w41,w109,w134,w181,w205,w211],[w25,w41,w109,w136,w181,w211,w215],[w25,w41,w109,w148,w181,w211,w215],[w25,w42,w105,w109,w134,w181,w211],[w25,0x5055505550505050,w109,w134,w181,w211,w215],[w25,w48,w109,w134,w181,w211,w215],[w25,w50,w109,w155,w181,w211,w215],[w25,w56,w105,w109,w134,w155,w211],[w25,w56,w109,w132,w155,w211,w215],[w25,w56,w109,w134,w149,w211,w215],[w25,w56,w109,w134,w155,w205,w211],[w25,w56,w109,w134,w157,w211,w215],[w25,w56,w109,w136,w155,w211,w215],[w25,w57,w105,w109,w134,w155,w211],[w25,w62,w109,w134,w155,w181,w205],[w25,w62,w134,w171,w181,w211,w215],[w25,w62,w148,w155,w181,w211,w215],[w25,w63,w109,w134,w155,w181,w211],[w25,0x55ff55ff55005500,w109,w134,w155,w211,w215],[w25,w88,w105,w134,w155,w181,w211],[w25,w88,w109,w155,w173,w181,w211,w215],[w25,w88,w134,w155,w203,w211,w215],[w25,w97,w109,w134,w155,w181,w211],[w25,w99,w109,w155,w173,w181,w211,w215],[w25,w99,w134,w171,w181,w211,w215],[w25,w99,w148,w155,w181,w211,w215],[w25,w104,w109,w134,w155,w181,w215],[w25,w105,w109,w132,w155,w181,w211],[w25,w105,w109,w134,w149,w181,w211],[w25,w105,w109,w134,w155,w176,w211],[w25,w105,w109,w134,w155,w181,w211],[w25,w105,w109,w134,w155,w202,w211],[w25,w105,w109,w134,w155,w203,w211],[w25,w105,w109,w134,w157,w181,w211],[w25,w105,w109,w134,w170,w181,w211],[w25,w105,w109,w134,w171,w181,w211],[w25,w105,w109,w136,w155,w181,w211],[w25,w105,w109,w147,w155,w181,w211],[w25,w105,w109,w148,w155,w181,w211],[w25,w105,w109,w155,w173,w181,w211],[w25,w105,w126,w134,w155,w181,w211],[w25,0xaaaaaaaa0000aaaa,w109,w134,w155,w181,w211],[w25,w109,w113,w134,w155,w181,w211],[w25,w109,w119,w134,w155,w211,w215],[w25,w109,w119,w134,w155,w215],[w25,w109,w124,w134,w155,w181,w211,w215],[w25,w109,w124,w134,w155,w211,w215],[w25,w109,w130,w155,w181,w211,w215],[w25,w109,w132,w149,w181,w211,w215],[w25,w109,w132,w155,w176,w211,w215],[w25,w109,w132,w155,w181,w205,w211],[w25,w109,w132,w155,w203,w211,w215],[w25,w109,w134,w149,w176,w211,w215],[w25,w109,w134,w149,w181,w205,w211],[w25,w109,w134,w149,w203,w211,w215],[w25,w109,w134,w155,w177,w181,w205],[w25,w109,w134,w155,w181,w186,w211],[w25,w109,w134,w155,w181,w194,w211],[w25,w109,w134,w155,w181,w198,w215],[w25,w109,w134,w155,w181,w201,w211],[w25,w109,w134,w155,w181,w208],[w25,w109,w134,w155,w181,w208,w211],[w25,w109,w134,w155,w195,w211,w215],[w25,w109,w134,w155,w197,w211,w215],[w25,w109,w134,w155,0xffaaaaaaffaaaaaa,w211,w215],[w25,w109,w134,w155,w199,w211,w215],[w25,w109,w134,w155,w201,w203,w211],[w25,w109,w134,w155,w202,w211,w215],[w25,w109,w134,w155,w203,w205,w211],[w25,w109,w134,w155,w203,w211,w215],[w25,w109,w134,w157,w176,w211,w215],[w25,w109,w134,w157,w181,w205,w211],[w25,w109,w134,w157,w203,w211,w215],[w25,w109,w134,w159,w181,w211,w215],[w25,w109,w134,w164,w181,w211,w215],[w25,w109,w134,w171,w176,w211,w215],[w25,w109,w134,w171,w181,w205,w211],[w25,w109,w136,w149,w181,w211,w215],[w25,w109,w136,w155,w176,w211,w215],[w25,w109,w136,w155,w181,w205,w211],[w25,w109,w136,w155,w203,w211,w215],[w25,w109,w140,w155,w181,w211,w215],[w25,w109,0xeeaaeeaaeeeeeeee,w155,w181,w211,w215],[w25,w109,w148,w149,w181,w211,w215],[w25,w109,w148,w155,w176,w211,w215],[w25,w109,w148,w155,w181,w205,w211],[w25,w109,w155,w172,w181,w211,w215],[w25,w109,w155,w173,w176,w211,w215],[w25,w109,w155,w173,w181,w205,w211],[w25,w126,w134,w155,w203,w211,w215],[w26,w62,w109,w134,w155,w181,w211,w215],[w26,w62,w109,w134,w155,w211,w215],[w27,w105,w109,w134,w155,w181,w211],[w27,w109,w134,w155,w176,w211,w215],[w27,w109,w134,0xf0fff0fff0faf0fa,w181,w211,w215],[w27,w109,w134,w171,w181,w211,w215],[w27,w109,0xccffccffcceeccee,w155,w181,w211,w215],[w27,w109,w148,w155,w181,w211,w215],[w28,w30,w109,w155,w181,w211,w215],[w28,w34,w109,w155,w181,w211,w215],[w28,w41,w109,w134,w181,w211,w215],[w28,w105,w109,w134,w155,w181,w211],[w28,w109,w134,w171,w181,w211,w215],[w28,w109,w148,w155,w181,w211,w215],[w28,w109,w155,w173,w181,w211,w215],[0xffffff00aaaaaa,w109,w134,w155,w181,w211,w215],[w30,w41,w87,w109,w181,w211,w215],[w30,w60,w99,w109,w155,w181,w211,w215],[w30,w64,w109,w155,w176,w181,w211,w215],[w30,w68,w99,w109,w155,w181,w211,w215],[w30,w68,w109,w155,w181,w211,w215],[w30,w74,w109,w155,w181,w211,w215],[w30,w77,w109,w155,w181,w211,w215],[w30,w81,w99,w109,w155,w181,w211,w215],[w30,w87,w99,w109,w155,w181,w211,w215],[w30,w87,w109,w155,w181,w205,w211,w215],[w30,w88,w109,w155,w181,w211,w215],[w30,w92,w109,w155,w181,w211,w215],[w30,w97,w99,w109,w155,w181,w211,w215],[w30,w97,w109,w155,w181,w211,w215],[w30,w99,w109,w155,w178,w181,w211,w215],[w30,w99,w109,w155,w181,w199,w211,w215],[w30,w104,w109,w155,w181,w211,w215],[w30,w104,w109,w155,w181,w215],[w30,w105,w109,w155,w176,w181,w211,w215],[w30,w109,w119,w155,w181,w211,w215],[w30,w109,w119,w155,w181,w215],[w30,w109,w125,w155,w181,w211],[w30,w109,w155,w177,w181,w211,w215],[w30,w109,w155,w181,w186,w211,w215],[w30,w109,w155,w181,w191,w211,w215],[w30,w109,w155,w181,w193,w211,w215],[w30,w109,w155,w181,w194,w211,w215],[w30,w109,w155,w181,w195,w211,w215],[w30,w109,w155,w181,w197,w211,w215],[w30,w109,w155,w181,w199,w211,w215],[0xcae0cae0cae0cae,w109,w155,w181,w211,w215],[w31,w109,w155,w181,w211,w215],[0x44004400cccccccc,w109,w125,w155,w181,w211],[w34,w41,w87,w109,w181,w211,w215],[w34,w41,w99,w109,w181,w211,w215],[w34,w41,w109,w131,w181,w211,w215],[w34,w41,w109,w176,w181,w211,w215],[w34,w41,w109,w178,w181,w211,w215],[w34,w41,w109,w181,w188,w211,w215],[w34,w41,w109,w181,w205,w211,w215],[w34,w42,w109,w181,w211,w215],[w34,w43,w99,w109,w181,w211,w215],[w34,w43,w109,w181,w211,w215]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_3 : LevelN true stop_T 7 stop_d_7_3 := levelStep_fast (nl := 638) (nx := stop_x_6) (decHints stop_P 2670 [0xe14e03e3031e13e0,0x30e100885e010e00,0x300116bf1ce05e30,0x1e72e04b0e3f42df,0xe14e03e3032e10,0x40ae4152df40010e,0x109e42e1044f32df,0xe1040e1ec1df0e,0xe09e76e0771e010e,0xf004e70067004e12,0x1e703b3b700542d,0x7010e00e10be72e1,0xf705cf42df5c3e07,0x14e03e35e177e42d,0x2df41d1df410e00e,0x5ba9f2e41e96e4c6,0x9e420f20f652df5b,0xf0e90e4993e4cbcb,0x1df0e420f27ffc1d,0x1e8c0e08bf9e040d,0x8c2e0999e1bd1df1,0x5001e1df10e034e0,0x2e08c4e010994e05,0xe066002e1df10e03,0x55003ae0108c8c4,0x92f995e13e1df11e,0xf10e032e08c4e01e,0x10994e066004e1d,0xe1df10e034e08c2e,0xe010994e06b6b005,0x999e1ad1df10e06c,0x3f010033110e08e1,0xd1df5d0df0066111,0x1df6d0df005d0df5,0xe80994e06d0df4d,0x2df715e74b4b73e1,0xe17e702e73e17757,0x16e4114d1df11771,0xe12e40e214672df4,0xf11441e17e402e43,0x99e1010558e15d1d,0x5500103ae011889,0xd1df107fe010994e,0xd9332107d0ac1df7,0xc4fc4f9398b2df97,0xfe07d7d1df998b9,0x6e105fe00b005e30,0xe00e1c0fbf8d1df,0xca2df3d23df337f1,0xbd2df8a2825b2df2,0x5b8d1dffc3c4f939,0xe6c3e01caaf1c80e,0xdf0bbbb200bb200,0x1b1b11e0ae2df37,0xe10e032e1de2df1,0x113af10e05e370df,0x6c6c43e052f111e0,0xbb200bf2dfca0df0,0x10abab11e0ab40bb,0xb0e12e050e1ef2df,0xe00e40ca0df05b5,0xe1a1f111e01188f1,0xe4b006b2df00224,0xbe11e1c00e200220,0xe06b3e0223e01e1c,0x994e1008e100aa0,0xe60aa5e0aa00108c,0x3fe0101e64e16e02,0x60cc1dfdd1df4e10,0xe64e104fe0220010,0x60994e101fe0101,0x8c1103d1df00fe01,0x1060991e078c0e04,0x1008e10e65e02200,0xe022001016f0994e,0xe0220010ae72e07d,0x70e01e71e12e067d,0x6b3e04b4b00104e,0x4400105c0994e1ce,0x108e42e00e4be0,0xdf4e44e06b4be044,0xe9102e40e00e4ec1,0xf99697d1df0e98b1,0xdf0e98b5e9a9cd1d,0xd1df0e90e69e98d1,0xc0994e101fe0fcfd,0x101e66e103fe0108,0xe00e20221e0223e0,0x7fe1080991009e11,0x8c9951d3f1100330,0x8a0df118c7a0df11,0xe01d1f0e13e1df11,0xdf06d1df00e1df2,0xdf8c7a0df5e1df7a,0xf4e1df8a0df8c1e1,0xb0b02e1df8c8a0d,0x8c048c040e8c08c0,0xf1f00bd1df078c07,0xc8c7a0df7a0df8c0,0xdf08c8a0df8a0df8,0xc8c0e2f10f10ffd1,0xe890df8c8c98c98,0xa224b7d2200e10f0,0x13e8c6e10150e033,0x18c11000b18c332e,0xf6e4117e1df11995,0xe41e94633df48e1d,0xf80f833df55f5f2,0x9d1df0e4cbcb1e48,0x9e1df9e4ed1df0e4,0x4ae1df0e480f49f,0x6e3ae10e02ecb2e,0x1006e36e05e9c010,0xe06e3ce15503e9c0,0x4e2b2e011c41df11,0x3e30e01006e37e05,0x14e80e01006e36e0,0x11d41df11e06e3ce,0x1006e37e062e34e0,0xe02e57e3ae0112e0,0x2e0c0fc0f30c0f52,0x29e00e1004e3be12,0x220e00e1004e39e1,0x2200e4b009b2df00,0xe3ae10e0a300e200,0x4e36e0229e01006,0x2b3f1df2b2e00e10,0x103e60f1df606b2b,0xf600e6b5f1df6b1e,0xdf009bf000e62f1d,0x4e6b03e60e102d1,0x6af2b11be1df06e6,0x3e61e566ee1552e1,0x11ce1df1010b0b10,0x37e029e011f6f12b,0xe08e304fe01006e,0x6e30e1ee073f11,0xe1243df10e059e01,0x1e300fe01006e37,0x6e37e029e00e10e,0x3f11e06e304fe010,0x1006e37e059e0111,0x1008e36e03e30e0,0x3ce101f01f01e30e,0x4e011f41df11e06e,0x3e01006e37e062e3,0xe10e01ea0f700ecb,0xe10cb07a0fa0fcbc,0xb2df00220e010e00,0xcb704e704b4b700a,0xe108e700e75e10e0,0x10e034e13e010e00,0x102eb70df05b5b0e,0x5e11b1b5e010e00e,0xf05b5b4d1df14e03,0x114af14e02e490d,0x6e3ae10e02ea0f2e,0x6e36e05e9c0100,0xe3ce15d5d03e9c01,0xe2b2e01185f11e06,0x42e01006e37e06b4,0x44a53df400ecb00e,0xe00e100ecb099de1,0xbb2df00440e010,0x1e400e200cb400e4,0xe00e106e402e44e1,0xa53df400e43e010,0x6e402e43e10e024,0xe052e13e010e00e1,0x406b0df05b5b0e12,0xabab5e010e00e10,0x5b5d1df16e051e10,0x14e00e409a0df05b,0xe38b2df993113cf,0xb7b2e32e9a33cbcb,0x3ec4fcd1df93443c,0x8c2b2b3c4fc4f0e3,0xf5b35b88e392e38c,0x83e5bdd1df93fc1d,0x84e30e82e35b5b3e,0x30d1df5b35b2e30e,0x3e82e5b9888d1df9,0x8f330e80e32e5b66,0x201125e300fe0665,0x136f1df7401318c1,0x11c16e8c0e18c8c1,0xf1e83e1780e1452e,0x101e206fe0887f1d,0xb3b24e04e39e13e0,0x4e3de10e6202203,0x3df204e203b3b24e,0x10ae700e28e122c4,0x303b3b200222e00e,0xe44e04e3de10e4b,0x1e400e200f90df40,0x520e108e402e46e1,0xdf5ae3f02df2230e,0x559f1df35b355cf1,0x2e04222e00e502e3,0x16e0555b5b052e1,0xe12e023b3b1e01e3,0xe0220016e01e3032,0x19f1dfbf1df2e1d,0x70df22023b3b3e,0xe070df0e1035e12e,0xe80df442e012e03,0xe10e053e12e0422,0x2312e0e80df05b5b,0xbaa33220e3da2df2,0xfaf1df5b35b838e5,0xe02e33e81e5bbf1d,0x1e21e33e0de80e52,0x233229b8b3e20e4b,0xb272df233e71e0c2,0xb812df5253072dff,0xdf47fcaf65f8b8bf,0xdfc12df38b332b72,0xf989255082df5282,0xbe9882df4e95b9c9,0x56e9c9f4e98b338b,0xef0f22e5402df95f,0xc2330ef0f592df0,0x5502df8b8b23322e,0x702df0cf0f712df5,0xfe90c802df8b8b0c,0x8b112df33502df02,0xb9b02df8b8b3e98b,0x330a2dffb6a2df24,0xd02df8bfb702df82,0x2df24b24bc02df8b,0x2702df88230e0c1b,0x95c680df8b212dfa,0x2df5502df558b69,0x4b7b2df92b02df58,0xf995e7d1e90e35e9,0x935e9602df33e02d,0xc2df4b20e9312df,0xe8d1c2df0e8d24b,0x1e0c23e0c1e8d0e3,0xc8d902df55412df,0xf5dc2df24b0c0c33,0xc9f998998255ac2d,0xdf3e94bcc2df525b,0x38b0e84e5b3e9ec2,0x507f54e9c9f998b3,0xb697e2df55c55fbf,0x2df58b2b8b2b2b8,0x3df96f4c1df5b5b4,0x2df3cd8e2df2b73,0x3df4e252afcd8b3d,0xdfde98b338bde271,0xdf5e21e539f55c12,0x2df012df05fe2813,0xf0cfe9102df45fd1,0x9338b35b913df590,0x9fe2cc1df9f1df9,0xe92e1d5e93e1d0ea,0x3ffe91e1da1afe22,0xdf35e5b833df1e1d,0xe58e3912df233e02,0xdf87e5b933df5532,0x8e8202df522b2412,0x53fa33df55331e53,0xe3a12df230c0c35e,0x23122df353f12dfa,0x2df30ffe93e306fe,0x9906fe231e2b33f1,0xe93e306fe21e91e3,0x212df35ecdb33df7,0xb1e32b2b5e323253,0x5e5c1e326fe4b1e2,0xfe45e6b1e326fe4b,0xdf00e4da0df1102d,0xe12e0447c00e4042,0x4ab44ab00e40e05,0xe14e044bb449d0df,0x1109e40e08e40e07,0x4f0ddddbcbc1e0bc,0x2e0eb4e00ebc02ee,0x1e05e106fe40e011,0x5e40e0ae4e52df44,0x4e16e007fe401ebc,0xe12e0bc11021fe4,0xe044006e6cab00e4,0xc11023fe40e07e14,0xe12e0b]) stop_cfg (stop_l_6) stop_n_6 rfl (by decide +kernel)
def stop_d_7_4 : List (List Nat) := [[w34,w45,w109,w181,w211,w215],[w34,w68,w109,w155,w181,w211,w215],[w34,w74,w109,w155,w181,w211,w215],[w34,w77,w109,w155,w181,w211,w215],[w34,w88,w109,w155,w181,w211,w215],[w34,w92,w109,w155,w181,w211,w215],[w34,w97,w109,w155,w181,w211,w215],[w34,w104,w109,w155,w181,w211,w215],[w34,w104,w109,w155,w181,w215],[w34,w109,w119,w155,w181,w211,w215],[w34,w109,w119,w155,w181,w215],[w34,w109,w125,w155,w181,w211],[w34,w109,w149,w181,w211,w215],[w34,w109,w150,w181,w211,w215],[w34,w109,w155,w177,w181,w211,w215],[w34,w109,w155,w181,w186,w211,w215],[w34,w109,w155,w181,w191,w211,w215],[w34,w109,w155,w181,w193,w211,w215],[w34,w109,w155,w181,w194,w211,w215],[w34,w109,w155,w181,w195,w211,w215],[w34,w109,w155,w181,w197,w211,w215],[w34,w109,w155,w181,w199,w211,w215],[w35,w42,w109,w181,w211,w215],[w35,w86,w109,w155,w181,w211,w215],[w35,w97,w109,w155,w181,w211,w215],[w36,w41,w99,w109,w181,w211,w215],[w36,w43,w99,w109,w181,w211,w215],[w36,w43,w109,w181,w211,w215],[w36,w60,w109,w155,w181,w211,w215],[w36,w68,w109,w155,w181,w211,w215],[w36,w81,w109,w155,w181,w211,w215],[w36,w97,w109,w155,w181,w211,w215],[w36,w109,w155,w181,w199,w211,w215],[0x4444cccccccccccc,w97,w109,w155,w181,w211,w215],[w37,w92,w109,w155,w181,w211,w215],[0x44cc44cc44444444,w88,w109,w155,w181,w211,w215],[w38,w109,w155,w181,w211,w215],[w39,w109,w155,w181,w211,w215],[0x50005000f0f0f0f0,w109,w125,w134,w181,w211],[w41,w46,w109,w134,w181,w211,w215],[w41,w50,w109,w181,w211,w215],[w41,w62,w148,w181,w211,w215],[w41,w64,w148,w181,w211,w215],[w41,w68,w109,w134,w181,w211,w215],[w41,w74,w109,w134,w181,w211,w215],[w41,w77,w109,w134,w181,w211,w215],[w41,w79,w87,w109,w181,w211,w215],[w41,w87,w109,w138,w181,w211,w215],[w41,w87,w109,w148,w181,w211,w215],[w41,w87,w109,w173,w181,w211,w215],[w41,w88,w109,w134,w181,w211,w215],[w41,w92,w109,w134,w181,w211,w215],[w41,w97,w109,w134,w181,w211,w215],[w41,w99,w109,w145,w181,w211,w215],[w41,w99,w109,w148,w181,w211,w215],[w41,w99,w148,w181,w211,w215],[w41,w104,w109,w134,w181,w211,w215],[w41,w104,w109,w134,w181,w215],[w41,w105,w148,w181,w211,w215],[w41,w109,w119,w134,w181,w211,w215],[w41,w109,w119,w134,w181,w215],[w41,w109,w125,w134,w181,w211],[w41,w109,w130,w181,w211,w215],[w41,w109,w131,w148,w181,w211,w215],[w41,w109,w134,w162,w181,w211,w215],[w41,w109,w134,w177,w181,w211,w215],[w41,w109,w134,w181,w186,w211,w215],[w41,w109,w134,w181,w191,w211,w215],[w41,w109,w134,w181,w193,w211,w215],[w41,w109,w134,w181,w194,w211,w215],[w41,w109,w134,w181,w195,w211,w215],[w41,w109,w134,w181,w197,w211,w215],[w41,w109,w134,w181,w199,w211,w215],[w41,w109,w148,w176,w181,w211,w215],[w41,w109,w148,w178,w181,w211,w215],[w41,w109,w148,w181,w188,w211,w215],[w41,w109,w148,w181,w205,w211,w215],[w42,w86,w109,w134,w181,w211,w215],[w42,w87,w109,w134,w181,w211,w215],[w42,w97,w109,w134,w181,w211,w215],[w42,w109,w147,w181,w211,w215],[w42,w109,w148,w181,w211,w215],[w43,w60,w109,w134,w181,w211,w215],[w43,w68,w109,w134,w181,w211,w215],[w43,w81,w109,w134,w181,w211,w215],[w43,w87,w109,w134,w181,w211,w215],[w43,w97,w109,w134,w181,w211,w215],[w43,w99,w109,w145,w181,w211,w215],[w43,w99,w109,w148,w181,w211,w215],[w43,w99,w148,w181,w211,w215],[w43,w109,w134,w181,w199,w211,w215],[w43,w109,w145,w181,w211,w215],[w43,w109,w148,w181,w211,w215],[0x5050f0f0f0f0f0f0,w97,w109,w134,w181,w211,w215],[w44,w92,w109,w134,w181,w211,w215],[0x50f050f050505050,w88,w109,w134,w181,w211,w215],[w45,w109,w148,w181,w211,w215],[w46,w109,w134,w181,w211,w215],[w48,w109,w134,w181,w211,w215],[w50,w87,w109,w155,w181,w211,w215],[w50,w99,w109,w155,w181,w211,w215],[w50,w109,0xab00ab00ab00ab00,w155,w181,w211,w215],[w50,w109,0xabab0000abab0000,w155,w181,w211,w215],[w50,w109,w152,w181,w211,w215],[w50,w109,w155,w176,w181,w211,w215],[w50,w109,w155,w178,w181,w211,w215],[w50,w109,w155,w181,0xff54ff54ff54ff54,w211,w215],[w50,w109,w155,w181,w205,w211,w215],[w51,w109,w155,w181,w211,w215],[w52,w99,w109,w155,w181,w211,w215],[w52,w109,w155,w181,w211,w215],[0x54fc54fc54fc54fc,w109,w155,w181,w211,w215],[0x55000000ff000000,w63,w109,w134,w155,w181,w211,w215],[0x55000000ffff0000,w109,w125,w134,w155,w181,w211],[0x55000000ffff0000,w109,w134,w155,w181,w211,w215],[w56,w63,w109,w134,w155,w181,w211,w215],[w56,w88,w109,w134,w155,w211,w215],[w56,w99,w134,w171,w181,w211,w215],[w56,w99,w148,w155,w181,w211,w215],[w56,w109,w134,w155,w181,w208,w211,w215],[w56,w109,w134,w155,w181,w208,w215],[w56,w109,w134,w155,w183,w211,w215],[w56,w109,w134,w155,w185,w211,w215],[w56,w109,w134,w155,w194,w211,w215],[w57,w63,w109,w134,w155,w181,w211,w215],[0x55005500ffaaffaa,w109,w134,w155,w181,w211,w215],[0x55005500ffff5500,w109,w134,w155,w181,w211,w215],[w58,w104,w109,w134,w155,w181,w215],[w60,w99,w109,w134,w152,w155,w181,w215],[w60,w99,w109,w155,w173,w181,w211,w215],[w60,w99,w134,w171,w181,w211,w215],[w60,w99,w148,w155,w181,w211,w215],[w60,w109,w134,w168,w181,w211,w215],[w60,w109,w145,w155,w181,w211,w215],[w61,w109,w119,w134,w155,w181,w211,w215],[w61,w109,w119,w134,w155,w181,w215],[w61,w109,w134,w155,w181,w211,w215],[0x5555000000550000,w109,w134,w155,w181,w207,w215],[w62,w68,w109,w134,w155,w181,w215],[w62,w87,w134,w171,w181,w211,w215],[w62,w87,w148,w155,w181,w211,w215],[w62,w88,w134,w155,w181,w211,w215],[w62,w94,w134,w171,w181,w211,w215],[w62,w94,w148,w155,w181,w211,w215],[w62,w97,w109,w134,w155,w181,w215],[w62,w99,w134,w171,w181,w215],[w62,w99,w148,w155,w181,w215],[w62,w105,w109,w134,w155,w181,w211,w223],[w62,w109,w113,w134,w155,w181,w205],[w62,w109,w113,w134,w155,w181,w211,w223]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_4 : LevelN true stop_T 7 stop_d_7_4 := levelStep_fast (nl := 638) (nx := stop_x_6) (decHints stop_P 2802 [0xe102e4d11021fe4,0x45e041e13e000fe4,0xdfac0df114113e04,0xf1bc0dfbc0df1ac0,0x4d1012140e10ac0d,0xae104fe41e05e11e,0x1e01e4f53df04100,0xf0e11e08e17e40e2,0xdf5d5d063df0dd0d,0x400e21e02c0df2c0,0xdf0410e06e11e00e,0x4400e21e01e4163,0x2fe43e0444e12e,0x51df1101e4ae12b1,0xe104f100bfe41e1f,0x4e401e4d1021fe43,0x40e4d01efe41e4d0,0x1021fe44d1103ffe,0x1021fe40e102e2b1,0x55b5b150e102e2b1,0x11e041021145e13e,0x5e06ec0f05002b1e,0xcf0cf4e15e05042,0xe9c1149c0df9c0df,0xe2b1411021145e10,0xfe49e108fe42e100,0xe2b1100afe46e10b,0x1ecd4e46e004fe42,0xe2b1e0426e03e2b,0xf11024fe41e04110,0x3df040e11e01061d,0x1e400e21e04400d5,0x440d0fd0f04007e1,0x44e12e04400e21e0,0x2001e6c00e23e04,0xe14e022bb229d0df,0xe2001e6c00ea0e07,0x7e11e01e122ebb0,0x12e0bc11028fea0e,0xe02efb0e01efb00e,0x50e0220112efb221,0x4e0df4e0c22df005,0xe5990e01e50e0b5f,0xf5e021e13e0a2203,0xfb113e0ad0dfad0d,0xefb0e0fbc53dffb,0x5e10e0aa00e20e0,0xe21e0990e055c05,0x91f91f4e12e0aa0,0x3e2bcdcd0e02b3e,0x21100e2b1e0a26e,0xe21e09901ed0f1e,0x91f91f4e12e0aa0,0xe21e08d8d01e5d3e,0xf10e06e11e00ea00,0xea00e21e09901e1c,0xe11e07e10e055000,0x400445e9c08e4c00,0x400404c132df0e4c,0x2e2b1108e4c05e1,0xe9c4ea0f01e400e1,0x732df0ea0f400445,0x8ea0f05e1400400,0x2dfe70e102e2b11,0x4c4c2e2005a0df11,0x4e4c4e75e3040f22,0x3e422332e72e34e2,0xebc5e4e52df443b,0xab1cfe41ebc0dfe4,0xdf23fe41eab02fe4,0x7f110ee4d32dfc32,0x3e002fe70e11e017,0x3e7932df70e021e1,0xe0c10c0c112113e0,0x8e131013b120e101,0xe2100ae104fe71e0,0x32e20e4b1e27c8b0,0xb8b2233e71e0c223,0xb233770c0e8b1e29,0xe235e71e0c2e21e4,0x32df40e01e49b040,0x20e10e00e46e1441,0x3990c0e8b1e29b8b,0x235e91e0c2ea2e23,0x71e01e7153df070e,0xe11e08e16e703b3b,0xc0c8d8d353df00c0,0x11e00e200e3b1e00,0x3e7453df0710e06e,0xe12e02203b3b71e0,0xdf04b3e01e7b7f71,0xe02202eab1e6c7c0,0xe01e1000eab3e12,0xe4bbbb447c0df04,0x2e043e12e0bc40e0,0xdfabab1e03e40041,0x6cbc6c02feab7c0,0x32df0e0b7f04411e,0x59f0eab108e6c09,0xe031002fe201e42e,0x1107e2c32df21e11,0x8f100bfe21e1e8f,0x2fe2d32df0e23e1,0x1fe4b7f0bfe41e0,0xec1df0e40117f110,0xe71e031008fe21e4,0x19fe20e7011eac04,0x4ac1103ffe70eac0,0x42eab02fe41e3b0e,0xe408e41eab00fe,0x21e0ab1106e409e4,0xe8b0e07c229b9b2e,0xe232237e70c0c111,0xe701e0c4e20e4b0,0x3103b1125e15e313,0xe05e8080031e101e,0x3136e13e8007b7b6,0x104e303b1125e15e,0x10bfe79e108fe22e,0xe22e7b1100afe76e,0xe05e3034e76e004f,0x1e02110e031e0336,0xab2e0dd02eab0edd,0x2e0ab0e0dddd40e0,0xe16e4000fe40e011,0xe01e49b9b1e41e05,0x1eab5e4abab5e40,0xe40e041e0b7f0de4,0xf43df074e16e05,0xe11e704b4b71e077,0xe05e7053df070e07,0xe08e11e704b4b71,0x4b71e01e70001f07,0xe42e05e12e07204b,0x40e12e090f11024f,0xab110de42eab0efe,0x8b0e01e8b00e12e0,0x111e024b4b1e02e,0xe0342df00660e0aa,0x1e80e05af3e0df4,0xe13e024b4b07e80e,0x63f142df63f0e0a1,0x8be43df8b8b118e0,0x200e4b0e00e8b0e0,0x253df0a005e10e0a,0x10ea200e4b1e07ea,0x3e80e08dc080e08e,0xf1e12e0a200e4b00,0xe6c6e041f242df41,0xab3e12e0aa02eab6,0x6c00e20e01e1000e,0xe12e0bc40e00e45e,0x6c1e02e41e12e043,0x11e06cbc6cceab5e,0x142df0e0242df044,0xe0daf0eab108e6c0,0x36e05e30e0301e42,0x4b1e02110e031e03,0x40e12e0ab11026fe,0x11000fe42eab10fe,0xe801e41f0e12e0ab,0x5e12e0aa00e4b003,0xb1e00c0c01e8d2e0,0xe06e11e00ea00e4,0x4b1e07d7d01e11f1,0x7e10e066000ea00e,0x42eab0efe40e11e0,0x4c00e102e2c110de,0x4c200775e3040f7e,0x5e12002040f40f0e,0xe102e7b1108e4c0,0x75c052df5c701e70,0x772e30e60e7d42df,0x922df77152df700,0xc11703305e170070,0xf40e102e7b1102e5,0x2e43e220f5e49b20,0xc3e4452df5b5b20f,0x442241e20f0e44c4,0xe41e20ebc3e42e5b,0x420f18fb52df20f0,0x2e4225b0e4bbbb5e,0xf1e4bce61dfbc422,0x24c4c7e420f2e420,0x52df5b5b20f2e45e,0xe5b0e4224421e42,0xe2bbbb0e43ebc2e4,0xfe6fc52df20f0e45,0x8fbc4222e423e420,0xfe4262df0cfe4bc6,0xbc3e422e4f52df02,0xdddbcbc5b5b7e41e,0xc1edd20f4952df4d,0xc0edd244d6f420fb,0xcddbcbc20f20f0eb,0x1df4420feb20f0eb,0xc1df20f20f0ebcaf,0xe96e430f30fbe4f,0x5b20f2e90e4991e4,0xf20f420f5c1df5b,0xe20f6e420f4420f5,0x4224e45e29b9b440,0x6f5b5b852df0e422,0xe494e45b5b00fe4e,0xb5b20f0e94e40e90,0xd1df5b1af5ba9f5,0xe94e4991cfe45e5b,0x4271df5b5b362df4,0xebc3ea2ebb0e25e,0x62df662df0ea1ebb,0x2dfaa462dfb01df8,0xea1ebb562df9976,0xfbcabbbb2eabb25b,0xea1ebb0efea9bca6,0xbc1ec4f7ebcbbbbc,0x1efc1cfea5ec4f1e,0xc4f5efcaa2e4c2ea,0x2e101e15772df31e,0x1fdfd10121a14b12,0xe10990e10fdfd9e,0x11e0310121313b12,0xe10fdfd993e122e,0x1e15872df12b110,0x20e0990e101fe050,0x80df01b1b10e05e,0xe07f2df0e0fd2df,0x4e20e020e05e2df,0xdf0abab10e05e46e,0x803df0e00e2df880,0xe41e02206e2df0e0,0xdf110323df114e04,0xe05e91f0e0115723,0x423df223df05510,0x995e0433df00550e,0x5e8c0e02d1df1e0,0x923df823df05510e,0xc6e0533df00550e0,0xd0e1fd1e30099008,0xf6e11e92fa23df1f,0x110110099de03e92,0xe22e01e15772df13,0x3df05511e0550e04,0x1e08e23e0423df32,0x1313b120e103d1df,0xe10e0220e1031012,0xb4b9e192f993e122,0xf001c1c2e0822024,0xdf1e005f0100313d,0x2df8201f102dfd62,0xfcaf172df72ffb7d,0xb8d2df828823f62d,0xff3ffb462dffb8bf,0x571dff62dfcafca,0x11e01b22024b4b0e,0xfd2df080df01b1b,0x2e2df0e08f2df0e,0xcaf990df2e0caf0e,0x671df080df0e03e,0xb11e0422070f444e,0xe00e2df880df0aba,0xf03e2df0e0903df0,0x522df70f70f4e070,0xe70f172df70f70f,0x8efb6e019f880df0,0xdf00dcdc0e022011,0xf080df6efb3e0b23,0xdf480df3b3b4e0ea,0x4b4b0111e0a22480,0xe0c23df005c5c0e0,0x70f1e480df0fbfb3,0xf0270f70f050089f,0xdf890df2e036f061,0xf9e0a22024b4b890,0xe0990d2f1e010f10,0x1e13e0322023b3b4,0x11e010f10f995e02,0x51e02b2b01e83e51,0x4e8088787554540e,0x8811001b110e581f,0x4a2f3e01c1c1100,0x100991e070e0df0e,0x214b4b2110221221,0x144113e75e10e212,0x3e45e12e43e21044,0xe2110e4b11e030e1,0x2110e21100992e10,0x43e11e25e17e200e,0xe45e17e400e4110e,0xe04d0fae02e83e11,0x21b21009900791f0,0xe4b3e72e22f2df9e,0x10dfe72e01b1b220,0x1f7e4303df9e4ab4,0x4050dfe42e043e23,0xe04d0f2e0881e17,0x74205995e0791f]) stop_cfg (stop_l_6) stop_n_6 rfl (by decide +kernel)
def stop_d_7_5 : List (List Nat) := [[w62,w109,w134,w155,0xff00ff0055000000,w211,w215],[w62,w109,w134,w155,w179,w211,w215],[w62,w109,w134,w155,w181,w183,w211,w215],[w62,w109,w134,w155,w181,w202,w211,w215],[w62,w109,w134,w155,w181,0xffaaffffff00ff00,w211,w215],[w62,w109,w134,w155,w181,w205,0xffffffff55550000],[w62,w109,w134,w155,w181,w205,w223],[w62,w109,w134,w155,w181,w207,w215],[w62,w109,w134,w155,w181,w208,w215],[w62,w109,w134,w155,w181,w210,w215],[w62,w109,w134,w155,w183,w211,w215],[w62,w130,w155,w181,w211,w215],[w62,w134,w171,w178,w181,w211,w215],[w62,w134,w171,w181,w193,w211,w215],[w62,w134,w171,w181,w205,w215],[w62,w148,w155,w178,w181,w211,w215],[w62,w148,w155,w181,w193,w211,w215],[w62,w148,w155,w181,w205,w215],[0x5555000055ff0000,w109,w134,w155,w181,w211,w215],[0x55550000ff550000,w109,w134,w155,w181,w211,w215],[0x55550000ff55ff00,w109,w134,w155,w181,w211,w215],[w63,w97,w109,w134,w155,w181,w215],[w63,w99,w109,w134,w155,w181,w215],[w63,w105,w109,w134,w155,w181,w211,w223],[w63,w109,w134,w155,w181,w202,w211,w215],[w63,w109,w134,w155,w181,w203,w211,w215],[w63,w109,w134,w155,w181,w205,w215],[w63,w109,w134,w155,w181,w211,w223],[w64,0x55ff000000ff0000,w109,w134,w155,w181,w211,w215],[w64,w76,w109,w134,w155,w181,w211,w215],[w64,w88,w134,w155,w181,w211,w215],[w64,w99,w134,w171,w181,w211,w215],[w64,w99,w148,w155,w181,w211,w215],[w64,w109,w134,w155,w181,w186,w211],[w64,w109,w155,w173,w176,w181,w211,w215],[w64,w130,w155,w181,w211,w215],[w67,w105,w109,w134,w155,w181,w211],[w67,w109,w134,w155,w181,w211],[0x55555555ff00ff00,w105,w109,w134,w155,w181,w211],[w68,w97,w109,w134,w155,w181,w211],[w68,w99,w109,w155,w173,w181,w211,w215],[w68,w99,w134,w171,w181,w211,w215],[w68,w99,w148,w155,w181,w211,w215],[w68,w104,w109,w134,w155,w181,w215],[w68,w105,w109,w134,w155,w181,w211],[w68,w109,w134,w155,w178,w181,w211],[w68,w109,w134,w168,w181,w211,w215],[w68,w109,w134,w171,w181,w211,w215],[w68,w109,w145,w155,w181,w211,w215],[w68,w109,w148,w155,w181,w211,w215],[w68,w109,w155,w173,w181,w211,w215],[0x5555ffff5500ff00,w109,w134,w155,w181,w211,w215],[w70,w109,w134,w155,w211,w215],[w72,w109,w134,w155,w181,w211,w215],[w73,w109,w134,w155,w181,w211,w215],[w74,w99,w109,w134,w155,w181,w215],[w74,w109,w134,w155,w181,w205,w215],[w74,w109,w134,w171,w181,w211,w215],[w74,w109,w148,w155,w181,w211,w215],[w74,w109,w155,w173,w181,w211,w215],[0x55ff00ff55550000,w109,w134,w155,w181,w211,w215],[w75,w109,w134,w155,w181,w211,w215],[w76,w109,w134,w155,w181,w211,w215],[w77,w105,w109,w134,w155,w181,w211],[w77,w109,w134,w155,w181,w205,w211],[w77,w109,w134,w155,w203,w211,w215],[w77,w109,w134,w171,w181,w211,w215],[w77,w109,w148,w155,w181,w211,w215],[w77,w109,w155,w173,w181,w211,w215],[0x55ff55ff00aa00aa,w109,w134,w155,w181,w211,w215],[w81,w99,w109,w134,w152,w155,w181,w215],[w81,w99,w109,w155,w173,w181,w211,w215],[w81,w99,w134,w155,w171,w181,w211,w215],[w81,w99,w134,w171,w181,w211,w215],[w81,w99,w148,w155,w181,w211,w215],[w81,w109,w134,w155,w199,w211,w215],[w81,w109,w134,w168,w181,w211,w215],[w81,w109,w145,w155,w181,w211,w215],[w82,w109,w134,w155,w181,w211,w215],[w83,w109,w134,w155,w181,w211,w215],[w84,w104,w109,w134,w155,w181,w211,w215],[w84,w104,w109,w134,w155,w181,w215],[w85,w109,w134,w155,w181,w211,w215],[w86,w109,w134,w155,w202,w211,w215],[w86,w109,w134,w170,w181,w211,w215],[w86,w109,w147,w155,w181,w211,w215],[w87,w99,w109,w155,w173,w181,w211,w215],[w87,w99,w134,w171,w181,w211,w215],[w87,w99,w148,w155,w181,w211,w215],[w87,w104,w109,w134,w155,w181,w215],[w87,w109,w130,w155,w181,w211,w215],[w87,w109,w134,w154,w181,w211,w215],[w87,w109,w134,w155,w181,w208,w215],[w87,w109,w134,w155,w183,w211,w215],[w87,w109,w134,w155,w199,w211,w215],[w87,w109,w134,w155,w202,w211,w215],[w87,w109,w152,w173,w181,w211,w215],[w87,w109,w155,w173,w181,w205,w211,w215],[0xaa00aa00aaa0aaa0,w109,w134,w155,w181,w211,w215],[0xaa00aa00aaaaaa00,w109,w134,w155,w181,w211,w215],[w88,w99,w134,w155,w181,w211,w215],[w88,w105,w134,w155,w181,w211,w215],[w88,w109,w132,w155,w181,w211,w215],[w88,w109,w134,w149,w181,w211,w215],[w88,w109,w134,w155,w181,w211,w215],[w88,w109,w134,w155,w183,w211,w215],[w88,w109,w134,w155,w203,w211,w215],[w88,w109,w134,w157,w181,w211,w215],[w88,w109,w134,0xfaf0faf0fafafafa,w181,w211,w215],[w88,w109,w134,w171,w181,w211,w215],[w88,w109,w136,w155,w181,w211,w215],[w88,w109,0xeecceecceeeeeeee,w155,w181,w211,w215],[w88,w109,w148,w155,w181,w211,w215],[w88,w109,w155,w173,w181,w211,w215],[w88,w134,w155,w181,w203,w211,w215],[0xaa00aa00faf0faf0,w109,w134,w155,w181,w211,w215],[w89,w104,w109,w134,w155,w181,w211,w215],[w89,w104,w109,w134,w155,w181,w215],[w89,w109,w134,w155,w181,w212,w215],[0xaa00aa00ffffaa00,w109,w134,w155,w181,w211,w215],[w90,w109,w134,w155,w181,w211,w215],[w91,w109,w134,w155,w181,w211,w215],[w92,w109,w124,w134,w155,w181,w211,w215],[w92,w109,w134,w155,w181,w211,w215,w217],[w92,w109,w134,w165,w181,w211,w215],[w92,w109,w134,w171,w181,w211,w215],[w92,w109,w144,w155,w181,w211,w215],[w92,w109,w148,w155,w181,w211,w215],[w92,w109,w155,w173,w181,w211,w215],[w92,w134,w155,w181,w203,w211,w215],[w93,w109,w134,w155,w181,w211,w215],[w95,w109,w134,w155,w181,w211,w215],[0xaaa0aa00aaa0aa00,w109,w134,w155,w181,w211,w215],[0xaaa0aaa0aa00aa00,w109,w134,w155,w181,w211,w215],[w97,w99,w109,w155,w173,w181,w211,w215],[w97,w99,w134,w171,w181,w211,w215],[w97,w99,w148,w155,w181,w211,w215],[w97,w104,w109,w134,w155,w181,w215],[w97,w109,w134,w155,w181,w208,w215],[w97,w109,w134,w155,w181,w211,w220],[w97,w109,w134,w155,w181,w211,w223],[w97,w109,w134,0xfafaf0f0f0f0f0f0,w181,w211,w215],[w97,w109,w134,w168,w181,w211,w215],[w97,w109,w134,w170,w181,w211,w215],[w97,w109,w134,w171,w181,w211,w215],[w97,w109,0xeeeecccccccccccc,w155,w181,w211,w215],[w97,w109,w145,w155,w181,w211,w215],[w97,w109,w147,w155,w181,w211,w215],[w97,w109,w148,w155,w181,w211,w215],[w97,w109,w155,w173,w181,w211,w215]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_5 : LevelN true stop_T 7 stop_d_7_5 := levelStep_fast (nl := 638) (nx := stop_x_6) (decHints stop_P 2873 [0x11e02b101e81e511,0x10e83e1780e1451e,0x11e02b101e81e52e,0x10e83e1780e1451e,0xe18c74021003100e,0x4021011007402100,0x2e12b18155110e07,0x1df1e81e1780e145,0x1e53e3887f1df86f,0x83e0780e0451e010,0x5e81f01e83e51e08,0x88787554540e50e0,0x18e91f0e181f4e80,0x1780e1451e11e02b,0x55013e30e10e83e,0x83e0780e045000e5,0x451e11e0318e8c3e,0x1e811e8c0e1780e1,0x1eab16fe4ab00fe4,0xe75e1de706e77e4,0x112f2df2e12e20e1,0xe73e028fe79e1be2,0x406e41b1b74d1df0,0xe12e40e10e45e1de,0xe49e1be411303df2,0xb45d1df0e43e026f,0x101e855120e10aba,0x855120e101e8ae13,0xe1451e11e02101e,0x20e100e10e81e178,0x550e102101e8551,0x81e1780e1451e10e,0x99de0880022e10e,0xfce0881e1022110,0x99007fd0df0e04d,0x5001031011077440,0x1e7b1e0174021011,0x48e00e85e04e0d11,0xfc3f0e0118800774,0x3f305092dfc3f3c3,0xdf15e05c3f992dfc,0xe05e20e0997e16b2,0x22e1bbf101b1b12,0xb12e05e44e06e70e,0xe20e16d2df10aba,0xc0f54e06e40e0440,0x72dfbe1b3f1e0c0f,0xf38b33235b202dfa,0x713df05fe462513d,0x5b72df11fe4813df,0xe20042be05e49cf5,0x22e0224e12e07204,0x2df11e72df12e04e,0xe0c8f11017fe21d7,0xe1ae0200661e055d,0x9001c1cc9ff72df4,0x2df9562df9892889,0x4b0e01c1c5b5b9f7,0x100713e01b22024b,0xb1e0710e082e1bbf,0xe0103f11182df5b5,0x20a2f440e014f112,0x16d2df100413e042,0x10e0142df40e050e,0xe044a2f05b5b1e04,0x200ed4f4e115f113,0x995e11e0885e082,0x1c994e102fe0221e,0x2df00fe0b3f1e01c,0x10e02e1c0402df78,0x23b3b2e0a4f100e,0x3f7e021e13e01b22,0xe701b3e0113e03e6,0x1e0772e021e13e04,0xbb052e0113e09e7,0x997e04b1e13e0a22,0x113e063f63fa2f0,0x41e13e04e40ab3e,0xe41e04932df2e40e,0xb1e90e86e9113e09,0x9e9f72df4e98b338,0x782dffaf82e92e1c,0x3e032200e52e02e8,0x2e87e0550e022011,0x1104e22e01c554e0,0x1017fe21e01c82df,0xe0322023b3b2e00e,0x10502dff82df4e12,0xe1310121313b120e,0x111e0602df192dfa,0xb9e01e1b1e1022,0xdf005d492df5d0e,0x2df0290df392df29,0x55111e800702df29,0xe01802df692df8e1,0x1ef0f13b12022e12,0x3c3c0c4e11e3c10,0x1e01ef0f11392df1,0x12141e390df042e1,0x1390df1e101e2c10,0xdf11492df102c2c1,0xdf390dfbc0df390,0xef0f2e0c2331e039,0x55f82df8b8b23325,0x52df5d0cf0f5c2df,0xe0c0ef0f5d292df4,0xc692df8b8b0cf0f0,0x1121313b120e100,0xb2e03e199ee15311,0xe12213e0322023b3,0x20220902df892df7,0xf0b0310322323b3b,0xfb92df0550e01ec3,0xa32dfa92dfa22d,0xe01100a02dfc92df,0x1e0994e100fe0221,0xdb02dfe92dfce155,0x10e099be012e07d7,0x6e70e00e76e1de7,0x40e02e44e1de410e,0x5e90e7d6e910e04e,0x8b8b0b2df33f82df,0xdf8b8b2e97d7d8e9,0x24b322de1de29e92,0x3a2df7a2dffb8282,0xa28233f92df1a2df,0x662dffb8bfb292df,0xdf5d4a2dffb8a2df,0x290df3822024bf92,0x2df4a2df9a2df8b,0xe6c1e05d1a2df5dc,0xb42dfa42df0bb200,0xc4e1392df10e0,0xdf5a2df10e0aa2df,0xf5d3e0112a2dfef1,0xab40bbbb200532d,0x1e05d2e1492df10e,0x622df5d10e0ba2df,0x82df8e05d5d3a2df,0x66fba2df66f1e10e,0xf1e0aa2df9a2df00,0x117a2dfd02df8a2d,0x2dffb02200e3b4e0,0xe03efb6e10efb94,0xa03b3b200432df5d,0xb3e0fbfb6e10e04b,0xe06300e2002200e3,0xdfca2df6e10e0550,0x2200e3b2e01e02,0x511e0550e06300e2,0x1f02dfda2df9e15,0xb2e071f011092df3,0xf4e013e0822024b4,0x20e10e0012dffa2d,0xdfae1310121313b1,0xdf7e0fd1112df0b2,0x3b3b71e0995e0d82,0x79e177842df70220,0x99404332df41e02e,0x30e0c00e49e11e40,0xdfa2a2292df8a282,0xa680df680df8b2b2,0x200e6c1e01b1b0e0,0x1b1b11e0680df0bb,0xdf000c4e1392df10,0xe01e680df10e03b2,0x2006c0df0e0abab4,0xabab11e0ab40bbbb,0x6c0df2e1492df10,0x6c0df10e04b2df1e,0x4b25e11e0442e0df,0x22be00ea204e204b,0x2e42e29b480f480f,0xc4c5e4592df5580f,0x41b2df80f80f0e44,0xdc005200e4b1e04e,0xe0990e0ae11ea00e,0x600edc005500e5c1,0xd92df00553e10e06,0x5500e5c3e0995e0,0x99ae10e06300edc0,0x6f4b2df66f1e16e0,0xdf3b2df3b0df006,0x212df2b2df0e03b,0xb0e3995e0b82df5e,0xc2ea5e4b5b5b8b8,0xea233244221e7d1e,0x697d7daa9920e8b1,0xdf5f82df558bc4f9,0x1e07da2e92df5692,0x6ea00e2002200e3b,0xe3b1e0990e0ae1,0x10e04e7d00e20022,0xe6c005500990e09e,0xe11e09e1bbbb2000,0xfb0df312df5b2df0,0xe103fe023e0fb0df,0x2002200ecb3e0990,0x5e10e05500aa300e,0x3e00e11fbb2df11f,0xe4b1e08c0990e1,0xe04e7d00ecb00ea,0xe07d7dab2df7d7e1,0xe3b1e07d7d0e12,0x10e04e7d00e20022,0xe5c1e0990e11e09e,0xe06300edc005500,0xdf5e0990e11e09e1,0xe3b1e0997e0b82,0x660e06300e20022,0xe12e0542df39e10e,0x200e3b1e011f0990,0xe0dcdc0e07d7d02,0xb71e0990e11e09e1,0x4e7742df702203b3,0x1e70e10e00e78e1,0xe3b006b6b00e3b1e,0xe06b6b004b4b300,0xe14e0e22df2b7e1,0xe3b0011f11f0e099,0x10e05c5c000e4b00,0xdf40e0990e11e09e,0xe46e17e40e204032,0xd1e90e3440e10e02,0xe9aa9b62df2e90e7,0x7e9192df33ca2df3,0xe97d7d3e95b2df93,0x4b0e030e01e37e02,0xe0c0330e05ec7f5e,0xf0ea3aa774402201,0x1103111e00eacb2d,0xe2171f11011092df,0xbe200225e0111e0a,0xc3f0227e0c3f110,0xe14e7d13b120e10e,0x2200e3b1e01e7de,0x2df8e12e06300e20,0x200e3b3e0412dfdb,0xfae12e06300e2002,0x24b3300512dfeb2d,0xdf0e8dc55c003aa2,0xc72df00c3f020792,0xc0c02200e3b2e01,0xe01e8d10e08e12e0,0x642df8d02200e3b1,0x1e8d10e00c7e12e0,0x4b00e3b008d8d0e0,0x8d5d10e08e11e00e,0xe200f22df5d0e0,0xd12e05d5e11e00e4,0xe0c1e8d0e32c0df5,0x33aa5da62df2e5d0,0x92df55db2df1e0c2,0xc33552df5d0c8d8,0xe00c8d0e0c8d8d0e,0x2200e3b1e03e35,0xe08e11e0aa300e2,0x2e0612df2c2df0e1,0xf8e12e0322023b3b,0x2dfe3f1712df5c2d,0x200e3b1e010e014c,0xe8b8e13ea00e2002,0xe2002200e3b1e04,0x2825599009e13ea0,0x72df99762df9899a,0x200e6c1e01c5b5bf,0xe082e0712e0880bb,0x1bc2df5b5b1e0710,0xb40bbbb200555e01,0xdf40e050e0412e0a,0x45b5b1e0410e0242,0x200e4b0550e14e04,0x885e0aa00e2002,0x5505c5c53e0995e1,0xe12e0660dcdc800,0x80550d2df51682df,0x1be02e802e8fc2df,0x9e00e81e1982df0e,0xe02e83e0a82df005,0xe12e08802200e3b6,0xe3b7e041f41f996,0x1f996e12e0880220,0x2203b3b77e041f4,0xb77e01e78e12e087,0x73e12e08702203b3,0x3b00556e05e71e07,0xf996e12e04b4b00e,0xb3b200556e041f41,0x41f996e12e04ba03,0x44099400546e041f,0x546e01e48e12e0,0xf2e41e12e04400e2,0x4e5b3e05e41e04b7,0x38ba9962df2e90e8,0xe1c7e9f72df998b3,0x888d1df8b6f82e92]) stop_cfg (stop_l_6) stop_n_6 rfl (by decide +kernel)
def stop_d_7_6 : List (List Nat) := [[w98,w109,w134,w155,w181,w207,w215],[w98,w109,w134,w155,w181,w211,w215],[0xaaaa0000aa000000,w109,w134,w155,w181,w211,w215],[w99,w104,w109,w134,w155,w181,w215],[w99,w105,w134,w171,w181,w211,w215],[w99,w105,w148,w155,w181,w211,w215],[w99,w109,w119,w134,w155,w181,w215],[w99,w109,w120,w134,w155,w181,w211],[w99,w109,w125,w134,w155,w181,w211],[w99,w109,w129,w155,w181,w211,w215],[w99,w109,w130,w155,w181,w211,w215],[w99,w109,w134,w152,w155,w181,w199,w215],[w99,w109,w134,w155,w177,w181,w215],[w99,w109,w134,w155,w179,w211,w215],[w99,w109,w134,w155,w180,w211,w215],[w99,w109,w134,w155,w181,w185,w215],[w99,w109,w134,w155,w181,w191,w215],[w99,w109,w134,w155,w181,w193,w215],[w99,w109,w134,w155,w181,w196,w211],[w99,w109,w134,w155,w181,w204,w215],[w99,w109,w134,w155,w181,w207,w215],[w99,w109,w134,w155,w181,w208,w215],[w99,w109,w134,w155,w181,w211,w216],[w99,w109,w134,w155,w181,w211,w218],[w99,w109,w134,w155,w181,w211,w219],[w99,w109,w134,w155,w182,w211,w215],[w99,w109,w134,w155,w183,w211,w215],[w99,w109,w152,w173,w181,w215],[w99,w109,w155,w173,w178,w181,w211,w215],[w99,w109,w155,w173,w181,w199,w211,w215],[w99,w126,w134,w155,w181,w211,w215],[w99,w130,w155,w181,w211,w215],[w99,w134,w171,w178,w181,w211,w215],[w99,w134,w171,w181,w199,w211,w215],[w99,w134,w171,w181,w203,w211,w215],[w99,w134,w171,w181,w211,w215,w220],[w99,w134,w171,w181,w211,w215,w221],[w99,w134,w171,w181,w211,w215,w223],[w99,w148,w155,w178,w181,w211,w215],[w99,w148,w155,w181,w199,w211,w215],[w99,w148,w155,w181,w203,w211,w215],[w99,w148,w155,w181,w211,w215,w220],[w99,w148,w155,w181,w211,w215,w221],[w99,w148,w155,w181,w211,w215,w223],[w100,w109,w134,w155,w181,w211,w215],[w100,w109,w134,w155,w181,w215],[w101,w109,w134,w155,w181,w215],[w102,w109,w134,w155,w181,w211,w215],[w103,w109,w134,w155,w181,w211,w215],[w104,w105,w109,w134,w155,w181,w215],[w104,w109,w134,w155,w176,w181,w215],[w104,w109,w134,w155,w178,w181,w215],[w104,w109,w134,w155,w181,w195,w211,w215],[w104,w109,w134,w155,w181,w195,w215],[w104,w109,w134,w155,w181,w200,w215],[w104,w109,w134,w155,w181,w205,w215],[w104,w109,w134,w155,w181,w215],[w104,w109,w134,w171,w181,w211,w215],[w104,w109,w134,w171,w181,w215],[w104,w109,w148,w155,w181,w211,w215],[w104,w109,w148,w155,w181,w215],[w104,w109,w155,w173,w181,w211,w215],[w104,w109,w155,w173,w181,w215],[0xaaaaaa00aa00aa00,w109,w134,w155,w181,w211,w215],[w105,w109,w118,w134,w155,w181,w211,w215],[w105,w109,w118,w134,w155,w181,w215],[w105,w109,w119,w134,w155,w181,w211,w215],[w105,w109,w119,w134,w155,w181,w215],[w105,w109,w123,w134,w155,w181,w211,w215],[w105,w109,w125,w134,w155,w181,w211],[w105,w109,w134,w155,w181,w194,w211],[w105,w109,w134,w155,w181,w195,w211],[w105,w109,w155,w173,w176,w181,w211,w215],[w105,w126,w134,w155,w181,w211,w215],[w105,w130,w155,w181,w211,w215],[w105,w134,w155,w181,0xffaaffaaaaaaaaaa,w211,w215],[w107,w134,w171,w181,w211,w215],[w107,w148,w155,w181,w211,w215],[w108,w134,w155,w181,w203,w211,w215],[w109,w111,w173,w181,w211,w215],[w109,w113,w134,w155,w181,w211,w223],[w109,0xaaaaffffaa00ff00,w134,w155,w181,w211,w215],[w109,w114,w134,w155,w181,w215],[w109,w115,w173,w181,w211,w215],[w109,w116,w119,w134,w155,w181,w211,w215],[w109,w116,w119,w134,w155,w181,w215],[w109,w116,w125,w134,w155,w181,w211],[w109,w116,w134,w155,w181,w211,w215],[w109,0xaaff0000aaaa0000,w134,w155,w181,w211,w215],[w109,w119,w134,w155,w181,w205,w215],[w109,w119,w134,w155,w181,w211,w215,w222],[w109,w119,w134,w155,w181,w215,w222],[w109,w119,w134,w171,w181,w211,w215],[w109,w119,w134,w171,w181,w215],[w109,w119,w148,w155,w181,w211,w215],[w109,w119,w148,w155,w181,w215],[w109,w119,w155,w173,w181,w211,w215],[w109,w119,w155,w173,w181,w215],[w109,w121,w134,w155,w181,w211,w215],[w109,w122,w134,w155,w181,w211,w215],[w109,w123,w134,w155,w181,w211,w215],[w109,w124,w134,w155,w178,w211,w215],[w109,w124,w134,w155,w181,w186,w211,w215],[w109,w124,w134,w155,w181,w205,w215],[w109,w124,w134,w155,w181,w211,w215,w217],[w109,w124,w134,w155,w181,w211,w215,w223],[w109,w125,w134,w155,w181,w205,w211],[w109,w125,w134,w171,w181,w211],[w109,w125,w134,0xfafffafff0f0f0f0,w181,w211],[w109,w125,w148,w155,w181,w211],[w109,w125,0xeeffeeffcccccccc,w155,w181,w211],[w109,w125,w155,w173,w181,w211],[w109,0xae00ae00ae00ae00,w130,w155,w181,w211,w215],[w109,0xae0cae0cae0cae0c,w155,w181,w211,w215],[w109,w129,w155,w181,w211,w215],[w109,0xaeaeaeae0c0c0c0c,w155,w181,w211,w215],[w109,w130,w155,w176,w181,w211,w215],[w109,w130,w155,w178,w181,w211,w215],[w109,w130,w155,w181,w205,w211,w215],[w109,w132,w149,w181,w211,w215],[w109,w132,w155,w177,w181,w211,w215],[w109,w133,w150,w181,w211,w215],[w109,w133,w155,w181,w191,w211,w215],[w109,w133,w155,w181,w194,w211,w215],[w109,w134,w149,w177,w181,w211,w215],[w109,w134,w150,w181,w191,w211,w215],[w109,w134,w150,w181,w194,w211,w215],[w109,w134,w155,0xff00000055000000,w181,w208,w215],[w109,w134,w155,w176,w181,w208,w215],[w109,w134,w155,w176,w183,w211,w215],[w109,w134,w155,0xff000000ff550000,w181,w211,w215],[w109,w134,w155,0xff000000ffaa0000,w181,w211,w215],[w109,w134,w155,0xff000000ffaa0000,w183,w211,w215],[w109,w134,w155,0xff000000ffaaaaaa,w181,w211,w215],[w109,w134,w155,w177,w181,w205,w215],[w109,w134,w155,w178,w195,w211,w215],[w109,w134,w155,w178,w197,w211,w215],[w109,w134,w155,w178,w199,w211,w215],[w109,w134,w155,w178,w202,w211,w215],[w109,w134,w155,w181,0xff00ffaaffaaffaa,w211,w215],[w109,w134,w155,w181,w186,w211,w221],[w109,w134,w155,w181,w186,w211,w223],[w109,w134,w155,w181,0xff00ffffaa00aaaa,w211,w215],[w109,w134,w155,w181,w189,w211,w215],[w109,w134,w155,w181,w190,w211,w215],[w109,w134,w155,w181,0xff550000ff000000,w211,w215],[w109,w134,w155,w181,w191,w205,w215],[w109,w134,w155,w181,0xff550000ffff0000,w211,w215],[w109,w134,w155,w181,w192,w211,w215],[w109,w134,w155,w181,0xff555555ff000000,w211,w215]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_6 : LevelN true stop_T 7 stop_d_7_6 := levelStep_fast (nl := 638) (nx := stop_x_6) (decHints stop_P 2844 [0xdc8005505c5c51e0,0x2df003e52e0660dc,0x2df80553d2df5058,0xe3b8e02e802e81d,0xe12e06300e200220,0x80554d2df50e0551,0xb6e02e800e82d2df,0xe06300e2002200e3,0x4b22e11e02e88e12,0x21e15e0a204e204b,0xbbf1e26d2df22e02,0xe071e00e70e01e2,0xe070bb206c6c74e1,0xe46e05e700713,0xb1e43e10e0440044,0xe400413e0ab40bbb,0x4e204b4b20226e05,0xe2df20e026e0a20,0x221e01e2fd2df1e2,0xb0b0fc23dfb0f7e0,0xbb23dffb00c22dff,0xe11e08b342df8b0f,0xdf00b0f3e2dfb0f1,0xdf6e10e02e2df1e2,0xe17d2df812df8d2,0x4b4b25e0481df10,0x2df21e12e0a204e2,0x5e01e25e2df1e26e,0xe4b2ebb2e5001e2,0x2df55f733df6a2df,0x2df55dc2df4b4b27,0x1eab1ebb40eab428,0xe59ab581dfab6e4b,0xfb33df80f0e42e22,0xab44bbbb8e480f84,0xce451e424f41b2df,0xd7a2dfcd4ab79fab,0x14e0201fad2dfcdc,0x80df2e0243df1e02,0xdf00980dfef2df9,0xe100980dfde2df98,0x3e1c912dfbd2df0,0xcdc8005505c5c51e,0xdf00551e12e0660d,0xdf8055ff2df50382,0x5c56e02e802e8ee2,0x660dcdc8005505c,0x50482df00551e12e,0xe8fe2df8055003df,0x3dfd4f00fe02e802,0xf2df1c0d4fd4f10,0xdf5e09e1c1e01c1c,0x5c0df2e0210e0743,0x80df005c0df203df,0xe100a80df1f2dfa,0xce01eaa12dfcd2df,0xe22f2df1e2303df2,0x21f263df21f3e09,0xdf043df00d22df2b,0xdf0e0442df300553,0x112e0372df0e0843,0x2df0021f403df21f,0x2df0e10e03f2df9e,0xe0119d2dfb12dfdd,0x2df01fa01fa4b330,0xf40ef80df41c1c47,0x55eaed2df2ea1e01,0xc8005505c5c51e05,0x3e500e53e0660dcd,0x55503df50582df00,0xe02e802e84f2df80,0xdcdc8005505c5c58,0x682df6e1213e0660,0x5f2df8055603df51,0x5c5c56e02e802e8,0x12e0630dcdc80055,0xf2df8055703df53e,0x4b4b24e02e802e86,0xf202e52e06204e20,0x1e27f2df1e2803d,0x5505c5c57e01e20,0x2e52e0660dcdc80,0x88f2df8055903df5,0x505c5c56e02e802e,0xe12e0630dcdc8005,0x9f2df8055a03df53,0x5c5c54e02e802e8,0x12e0630dcdc80055,0xf2df8055b03df53e,0xb0e02e80e10e088a,0xdfa2e4b222ebb2e1,0xf62df62fad2dff92,0xdfbea1ebb7ea5e1c,0x1e1c6ea0e92eaed2,0x7b8b7b7b8bc4f969,0x1c880e5b782df68b,0xdfcd3cd97f6c1df8,0x80ecd8b38a2df862,0x16e028881dfad2df,0xbbbb2006c6c21e,0x5ebb0e51e01e22e1,0xf26f8e2df0a2dfab,0x2dfac2df44ab072d,0x44882df082df44ec,0x47e2df6cf15fe90f,0x80e050e4559d1df4,0x24b05b5b0e14e0,0x1b1b11e03ec80df2,0xb8f101e17c1df10,0xdf2e0aa2df0036e,0xe70df2e0becd00e7,0x2201b1b11e0791df,0x115e0ee72e026e0,0xbe73e00e70e05e7,0xe73e01e71107117e,0x3e021e16e0be2002,0xe77e0be73e00e7,0xb5b0e16e051e03e7,0x420fa0dffa0df405,0xdf10abab1002e400,0x4e0891df101e18c1,0xcbf2e0ba2df1e09c,0xdf08c0df8c0df00,0xf2e0cdcd04202e18,0x440abab11e05bfcb,0x115e0ee43e0224e0,0x17e0be47e1405e40,0x2e100221e03e4041,0xe041e041e16e0be4,0x400e47e0be43e040,0xe51e03109e20e03e,0x23e575f55000fe20,0xd4f00d7fc03df09e,0xb3e22e1c016fe22e,0x3dfea2dfa3e20e4,0xe23ed4fe62dfd9fd,0xe1c02fe2e03df04f,0xf202e52e04e22e01,0x5e2f03df1e2013d,0x5513e032200e58e,0xdf8055213df502e5,0x7e12e02e800e8113,0x22be07204e20042,0xdf8e010071f2010e,0x820024b0c12df513,0xed4f09900fe16e0,0x100310113e04e1c0,0x6fe2171f101171f1,0xdf613dfbe1015e00,0x71f2114b4b112d12,0xde121101e7b002e1,0x25e088200e508805,0x17fe23e171f109e,0xe125f109e21b111e,0xae71e1bbf0e1227,0xe2bbf01e1e91df11,0x2c6f9e23e146f10b,0x4a2fa2f110afe72e,0x2df2e45e134f108e,0xe41e16d2df0e14c3,0x2df01e1f91df110a,0x8e42e135f109e46d,0xffe4acf1e4d32df,0xaee98b338b5e25e8,0x80bf88513df5e94e,0xfa2df3e20ea2e21e,0xfe9d62dff7f613df,0xe3b1e09e95e1c0d,0x11e0aa300e200220,0xdfd70df0881e08e,0xdfd70df077443d7,0x523df0e01772dfd7,0xfb004480df0074f0,0x99be078b007fb004,0xb70f70f0ad1df1e0,0x72df70f70f072442,0x420028fecec0e018,0x1e022be07204e200,0x72df0077443bd1df,0x7204e200423e0109,0xe129e02200ce12e0,0x5b35b1e202fe099b,0x1df6699338b362df,0x228e16e0dd1dfbf,0xe4ec2df6e43b4e40,0x41a1df55913df13f,0xe27e01e4ed1df2e,0x1016fe72d2dfbe70,0xd2dfbe40e104e3c1,0xe104e2c11014fe44,0x62df8e202e35e00,0xfe92e1b2248f1e2,0xe03df1b0e9a21df0,0x5e61e1b00fe92e1b,0x50e00e20880058e0,0x4e12e032200e56e0,0xa3e20e4b08fe21e8,0x1cfbf21dfc13dffb,0x1c02fe2d13df223e,0x86f1e2162df8e23e,0x1b0e23bde22e1b22,0x1b00fe92e1bd13df,0x3dffda224b57e61e,0xfd9e0f13df1002,0xaa00e2002200e4b,0xe13df0010f10f3e,0xbbe0fd1df1e0990e,0xe0aa00e2002200e4,0xf91f990e10e02e12,0xe2002200e3bbe091,0xf10f990e12e06300,0x3b3b29e01e11e010,0x1e22e12e06204e20,0x10f10f20201e8be0,0x24b0990e0623df0,0x3df003e1df6e0a20,0x10f623df70f10502,0x2077440e010f10f2,0x10f10f0e13df20,0xf24b4b10f10f299,0xc10f10f0b10f01e1,0xdf010f10fec10fe,0xf080df03c4e21e08,0xe2080df080dffd2d,0x11e3c0be71e3c108,0xc3cee2fd2df00e70,0xf00efe70e3c0be23,0x80df02c4e41e880d,0x880df880df0e2df8,0xe2c0be41e2c108e4,0xc2cee40e2df02e41,0xefe40e2c05e41e02,0xe93efc5e21ea9e20,0xe22e92efc5e94ea4,0x8e91efc3e20ea07f,0xe3b9e000fe91ea,0x2e12e06300e20022,0xe12dfd23df1e00b,0x29e010017a1df10e,0x22e12e07204e2004,0xf007744202011002,0x323b3b2972dff23d,0xb0b523df0310322,0xf033df1990551e01,0x1e87e12b10016e1d,0xb21e19911000e0af,0x91f0e01150e05202,0xe5091f001e80e03e,0x2df007e1df1e0990,0x23df010f2a13df4e,0xafec1002d70df5e,0x204fe01031050e0,0xa20024b0990e11e,0xc3cee214e092f92f,0xc11020fe75e2df03,0xe4c90df11031fe73,0x1cfe46e2df02c2ce,0xdf1102dfe42c110,0xefc6e24ea21fe9d9,0xf90f0e44c4c5e41,0xe90f2e43e280f449,0xe4b1e480f80f7e41,0xb7e4b1e5c5e1d26f,0xe5c1eab1bfe4b1eb,0xdd5e41e90f26fe45,0xabab4bcf480fab3e,0xfbe90fb72df913df,0xabcf1df4480fab80,0x1e49e1df80f80f0e,0xe47e2df4e430f30f,0x80f9c1df5580f03f,0xf4480f8a1df80f4,0xec2df5445b5b1e48,0x580f03fe4550e455,0xae1df59a1df5f5f5,0x2e2b11026fea5e5,0x31e107e33e533ae1,0x102e2b11024fea00,0x2e104e309e53fae,0xe16e7b02e2b0999e,0x1e109e31e9c3300f,0x34b4b112337e1003,0x2b07b7b9e02e10ae,0x885e05e18e7b00e,0xabf003e502e800e5,0x885e0be1df2e0110,0xbf003e507e800e50,0x35e0ce1df2e0110a,0xe0112e04e3003303,0xe107e35112337e10,0x7e800330337e031,0x4e300330338e05e5,0x800330338e0112e0,0x1e107e88e05e50ce,0x995e00e105e7bde0,0x3e7bbe010e04e7b0,0xe105e7b9e02e10,0x85e0ee800330337e,0xe30335e0104e7b08,0xe80e50885e030e06,0xb0f12df463df5e0d,0x63dfce17e0320023,0x2114b4b112022df5,0xe081f81f2b12110,0x6e300330335e02e1,0x22df663df9e030e0,0x33ee15511003e7b1,0xe02e108e34b4b112,0x23b0222df763df7,0x7e02e102218e0320,0x2211e06e30033033,0x1e030]) stop_cfg (stop_l_6) stop_n_6 rfl (by decide +kernel)
def stop_d_7_7 : List (List Nat) := [[w109,w134,w155,w181,0xff55ff0000000000,w211,w215],[w109,w134,w155,w181,0xff55ff0055550000,w211,w215],[w109,w134,w155,w181,0xff55ff00ff00ff00,w211,w215],[w109,w134,w155,w181,w193,w205,w215],[w109,w134,w155,w181,0xff55ff00ffffff00,w211,w215],[w109,w134,w155,w181,w194,w211,w215],[w109,w134,w155,w181,w194,w211,w223],[w109,w134,w155,w181,0xff55ff55aa00aa00,w211,w215],[w109,w134,w155,w181,w195,w211,w215],[w109,w134,w155,w181,w195,w212,w215],[w109,w134,w155,w181,w196,w211],[w109,w134,w155,w181,w196,w211,w215],[w109,w134,w155,w181,0xff55ffffff00ff00,w211,w215],[w109,w134,w155,w181,0xffaa000000000000,w211,w215],[w109,w134,w155,w181,0xffaa0000aaaa0000,w211,w215],[w109,w134,w155,w181,0xffaa0000ff000000,w211,w215],[w109,w134,w155,w181,w198,w211,w215],[w109,w134,w155,w181,w198,w215],[w109,w134,w155,w181,0xffaaaaaa00000000,w211,w215],[w109,w134,w155,w181,0xffaaaaaaff000000,w211,w215],[w109,w134,w155,w181,0xffaaff0000000000,w211,w215],[w109,w134,w155,w181,0xffaaff00aaaa0000,w211,w215],[w109,w134,w155,w181,0xffaaff00ff00ff00,w211,w215],[w109,w134,w155,w181,w200,w211,w215],[w109,w134,w155,w181,w201,w211,w215],[w109,w134,w155,w181,w201,w211,w223],[w109,w134,w155,w181,0xffaaffaa0000ffaa,w211,w215],[w109,w134,w155,w181,0xffaaffaa55005500,w211,w215],[w109,w134,w155,w181,w202,w211,w215],[w109,w134,w155,w181,0xffaaffaaff00ffaa,w211,w215],[w109,w134,w155,w181,w203,w206,w211,w215],[w109,w134,w155,w181,w203,w206,w215],[w109,w134,w155,w181,w203,w208,w211,w215],[w109,w134,w155,w181,w203,w208,w215],[w109,w134,w155,w181,0xffaaffff00000000,w211,w215],[w109,w134,w155,w181,0xffaaffffff00ff00,w211,w215],[w109,w134,w155,w183,w203,w211,w215],[w109,w134,w155,w185,w203,w211,w215],[w109,w134,w155,w194,w203,w211,w215],[w109,w134,w156,w181,w191,w211,w215],[w109,w134,w156,w181,w194,w211,w215],[w109,w134,w157,w177,w181,w211,w215],[w109,w134,w159,w181,w211,w215],[w109,w134,w162,w181,w211,w215],[w109,w134,w164,w181,w211,w215],[w109,w134,w168,w181,w199,w211,w215],[w109,w134,w169,w181,w211,w215],[w109,w134,w171,w177,w181,w211,w215],[w109,w134,w171,w179,w211,w215],[w109,w134,w171,w181,w183,w211,w215],[w109,w134,w171,w181,w185,w211,w215],[w109,w134,w171,w181,w186,w211,w215],[w109,w134,w171,w181,w191,w211,w215],[w109,w134,w171,w181,w193,w211,w215],[w109,w134,w171,w181,w194,w211,w215],[w109,w134,w171,w181,w195,w211,w215],[w109,w134,w171,w181,w197,w211,w215],[w109,w134,w171,w181,w199,w211,w215],[w109,w134,w171,w181,w205,w211,w223],[w109,w134,w171,w181,w207,w211,w215],[w109,w134,w171,w181,w207,w215],[w109,w134,w171,w181,w208,w211,w215],[w109,w134,w171,w181,w208,w215],[w109,w134,w171,w181,w209,w211,w215],[w109,w134,w171,w181,w210,w211,w215],[w109,w134,w171,w181,w211,w213,w215],[w109,w134,w171,w181,w211,w218],[w109,w134,w171,w183,w211,w215],[w109,w135,w150,w181,w211,w215],[w109,w135,w155,w181,w191,w211,w215],[w109,w135,w155,w181,w194,w211,w215],[w109,w136,w149,w181,w211,w215],[w109,w136,w155,w177,w181,w211,w215],[w109,w138,w181,w188,w211,w215],[w109,w140,w155,w181,w211,w215],[w109,w142,w155,w181,w211,w215],[w109,w145,w155,w181,w199,w211,w215],[w109,w146,w155,w181,w211,w215],[w109,w148,w149,w181,w211,w215],[w109,w148,w150,w181,w211,w215],[w109,w148,w154,w181,w211,w215],[w109,w148,w155,w177,w181,w211,w215],[w109,w148,w155,w179,w211,w215],[w109,w148,w155,w181,w183,w211,w215],[w109,w148,w155,w181,w185,w211,w215],[w109,w148,w155,w181,w186,w211,w215],[w109,w148,w155,w181,w191,w211,w215],[w109,w148,w155,w181,w193,w211,w215],[w109,w148,w155,w181,w194,w211,w215],[w109,w148,w155,w181,w195,w211,w215],[w109,w148,w155,w181,w197,w211,w215],[w109,w148,w155,w181,w199,w211,w215],[w109,w148,w155,w181,w205,w211,w223],[w109,w148,w155,w181,w207,w211,w215],[w109,w148,w155,w181,w207,w215],[w109,w148,w155,w181,w208,w211,w215],[w109,w148,w155,w181,w208,w215],[w109,w148,w155,w181,w209,w211,w215],[w109,w148,w155,w181,w210,w211,w215],[w109,w148,w155,w181,w211,w213,w215],[w109,w148,w155,w181,w211,w218],[w109,w148,w155,w183,w211,w215],[w109,w155,w172,w181,w211,w215],[w109,w155,0xfc54fc54fc54fc54,w181,w211,w215],[w109,w155,w173,w177,w181,w211,w215],[w109,w155,w173,w181,w186,w211,w215],[w109,w155,w173,w181,w191,w211,w215],[w109,w155,w173,w181,w193,w211,w215],[w109,w155,w173,w181,w194,w211,w215],[w109,w155,w173,w181,w195,w211,w215],[w109,w155,w173,w181,w197,w211,w215],[w109,w155,w173,w181,w199,w211,w215],[w109,w167,w173,w181,w211,w215],[w109,w173,w181,w184,w211,w215],[w109,w173,w181,w188,w211,w215],[w109,w173,w181,w204,w211,w215],[w112,w134,w171,w181,w211,w215],[w112,w148,w155,w181,w211,w215]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_7 : LevelN true stop_T 7 stop_d_7_7 := levelStep_fast (nl := 638) (nx := stop_x_6) (decHints stop_P 1891 [0x4e7b00e2b0997e0,0x4b1129901fe10e01,0x1f0e12115102114b,0x3004fe22e1002e8,0x16e7b7e02e2b110e,0x8e34b4b1123301fe,0xb00e2b0999e02e10,0x11005e35e05e16e7,0xe006fe25e108fe2,0xe03006fe22e2b11,0x1f363df21f2e0311,0xdf143df0b22df2b2,0xe16e0e32df30653,0x322df2b863df21f3,0x15e7b09c115e2b03,0xb9e00e103112e031,0x7e1de7b4e2b07b7,0x11e03e300330337e,0x997e032e0b3f0331,0x6e07b7b0320023b0,0xe04e14e004fe22e1,0x30e08e300330337,0xe25e16e300cfe23e,0xe20e102e2b11024f,0x30335e02e14e002f,0xb9e03110e04e3003,0x104e7b00e2b07b7,0xe2b07b7b5e02e10e,0x30337e07e14e7b00,0x12e2b110e04e3003,0x128e34b4b112337e,0x5e02e14e002fe27e,0x7b00e2b0997e05e3,0x5e050004fe25e16e,0x7e01e21e2b1108bf,0xb110e02e30033033,0x2e300330337e02e2,0x50201032e2b110e0,0x7b00e2b0997e02b5,0x12e2b550ee1df6e,0x2b0997e02b110211,0xe2b1109bf6e7b00e,0x35e04e14e006fe22,0x2b110e02e3003303,0x112e07e8c7e0302e,0x553e30036e12e2b,0x2e106e7b7e04e11e,0x104e309e53f2e103,0xe7b00e2b0999e02e,0x1e310bed5f00fe18,0xa0f0ecb70e031e10,0x2df0700700770770,0xcb71e1572df0e1ae,0x11b43df77dea0f0e,0xa1df1100771002df,0x7c0e9b200e11e01a,0x25e1200200220220,0xdf118b22de7c0e9b,0x102eac1100771ff1,0x1012fe22e1bbe20e,0xbecd7e00e12e01b1,0xe02110e0e70df0e0,0x1da1df11028fe71,0x30e11e71f1df0e7,0x9ed5f11de2df2e1,0xbe71106f1e11e071,0xe3c11016fe7ee2df,0x7fe706e70e00e104,0xf111e014b1df1100,0x10f2df18e70e0143,0xe12e080e0be1de71,0xdf137e14e0dec0f0,0x1f2df1021e10e990,0x1df121109e53f1e1,0x222e1220e128e1fa,0x9e1be21e12f2df1,0xe06e104fe704e70e,0x25f11003fe704e20,0xde74e01b1e023e01,0xb2df0030e04e76e0,0xdf0e00ee70df1e03,0x70df0e0becd00e70,0xe00e74e02110e0e,0x2df82e74e84e05e7,0x7884f2df81e7882d,0xdf07fe77e3c003fe,0x2e77e3c016fe71d2,0x5f2df1022e1770e1,0x1043f11003fe71e1,0x2dfbe78e172b1df1,0x1631df11018fe7fc,0x20e01e72f1df0e70,0x4e14e0de74e01b02,0x76e0be70e02e70e0,0x5b5b1e08030e04e,0x12e0803e0a0df088,0x16fe27f2dfbe23e8,0x7af2df01fe75e3c0,0x1e01831df11018fe,0x2e2b11024fe4b0e1,0x9c112332e1035e10,0xb0999e02e109e30e,0x4fe4b5e16e7b02e2,0xed5fae102e2b1102,0xb220031e101e3109,0xb223228be52df0e9,0xe9b3e71e1b223228,0x3e1b1e61e30e200f,0xdf0ecb1e404407e6,0x1bf2df0400400f32,0x445ecb1e1672df0e,0xecb1822df11953df,0xe11e015b1df110e,0x400400042df7e9b0,0x2df11fb445e9b5e1,0x4d1108e9b0044172,0xe09ecd7e00e102e,0x6fe41e02110e0cbf,0xdf0e4018b1df1102,0x2fe42eab00fe44f1,0xbbe40e12e0ab1101,0x2e0ab11012fe42ea,0x12fe42eabbe40e1,0xdf5e151e12e0ab11,0x3e1a0df5b5b11ef2,0xdbf1e11e04102114,0x14fe4ff2dfbe411,0xe409e40e104e2c11,0x11e01fb1df11005f,0x3df18e40e01f8f1,0xe14e050be1de4111,0x201ee90df405b5b0,0x9c5e14e0c0fc0f04,0x1041e10e2a0df0e1,0x9c0df0cf1e1203df,0xdf1411021143e0cf,0xe1440e11e45e1ab1,0x1be41e1303df1442,0xe46e102fe407e49e,0xe0134f11001fe407,0x42e00ecbf1e00e41,0xdf1e02b04e46e0de,0xbf0e00ecbf1e04b2,0xdf08c0df180df00c,0xe0cbf1e04202e180,0x5e40e02e42e04110,0x54d2df52e44e54e0,0x3fe455503df51e45,0x3d2df07fe47e2c00,0x2e17e47e2c014fe4,0x3fe41e1603df144,0x14db1df110f8f110,0x16fe40d2dfbe48e,0xf1df0e401931df11,0xe44e0ab01e401e45,0xe40e04e404e14e0d,0x1e050e0504e46e0b,0xe050042005405b5b,0xfe4803dfbe43e512,0x3df01fe45e2c014,0x1e018af11016fe4b,0xb4eacbcb12fea0e1,0xea5ec4f1e3bea2ec,0xea2e9b4ea9b9b10f,0xdf5b35b5ec4f1e3b,0xbd2df232ca2df652,0x37e5b1e3233e8533,0x52df5b85b8832e83,0xa72df827b2db2df7,0xbc0f4e82e5b0e2b8,0xf353f88331e83ae5,0x2df230c0ca52df0c,0x321e36330e9c33cd,0x3df5e31e0cf353f3,0xeace23663df35346,0x3fe93e37e933224,0xbe91ef70df321e7b,0xce231e7b33463df3,0xe91e3ae91ea221e3,0x36e94ea221e3ae21,0xfb52dfcd3cd7e93e,0xe30e2b3232832b2d,0x1ecd2b2b0e363320,0xe21e7b1e37b7b1e3,0xf04fe5b3e2262df8,0x13fe5b3b1e5b031d,0x993938bd52df2ecb,0xcb1e61e1b993238b,0x63e1b3e66e1b02fe,0x28be52df0e9b227e,0x61e1b223228b2232,0xe61e30e202fe9b1e,0x52df2e5b7e63e1b1,0x2df1b22e5ba338bf,0x5e1b07fe5b1e1bed,0xe2f03dfce204fe5b,0xdfce42e75e3c016f,0x2e45e2c014fe4013]) stop_cfg (stop_l_6) stop_n_6 rfl (by decide +kernel)
def stop_d_7 : List (List Nat) := (stop_d_7_0 ++ (stop_d_7_1 ++ (stop_d_7_2 ++ (stop_d_7_3 ++ (stop_d_7_4 ++ (stop_d_7_5 ++ (stop_d_7_6 ++ stop_d_7_7)))))))
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append stop_l_7_0 (LevelN_append stop_l_7_1 (LevelN_append stop_l_7_2 (LevelN_append stop_l_7_3 (LevelN_append stop_l_7_4 (LevelN_append stop_l_7_5 (LevelN_append stop_l_7_6 stop_l_7_7)))))))
def stop_x_7 := toC16 stop_d_7
set_option maxHeartbeats 0 in
theorem stop_n_7 : 1168 = stop_d_7.length := by decide +kernel
def stop_d_8_0 : List (List Nat) := [[0xaa00aa,w14,w109,w134,w155,w181,w211,w215],[w0,w22,w109,w134,w155,w181,w211,w215],[0xaaaa0000,w99,w109,w134,w155,w181,w211,w215],[w1,w14,w109,w134,w155,w181,w211,w215],[w1,w22,w109,w134,w155,w181,w211,w215],[w1,w25,w109,w134,w155,w181,w211],[w1,w56,w109,w134,w155,w181,w211,w215],[w1,w62,w109,w134,w155,w181,w211,w215],[w1,w64,w109,w134,w155,w181,w211],[w1,w87,w109,w134,w155,w181,w211,w215],[w1,w99,w109,w134,w155,w181,w211,w215],[w1,w109,w134,w155,w176,w181,w211,w215],[w1,w109,w134,w155,w181,w203,w211,w215],[w1,w109,w134,w171,w181,w211,w215],[w1,w109,w148,w155,w181,w211,w215],[w3,w14,w109,w134,w155,w181,w211,w215],[w3,w87,w109,w134,w155,w181,w211,w215],[w3,w109,w173,w181,w211,w215],[w4,w62,w109,w134,w155,w181,w211,w215],[w4,w99,w109,w134,w155,w181,w211,w215],[w4,w109,w134,w171,w181,w211,w215],[w4,w109,w148,w155,w181,w211,w215],[0xffaaffaa,w109,w134,w155,w181,w203,w211,w215],[w5,w14,w109,w134,w155,w181,w211,w215],[w5,w25,w109,w134,w155,w181,w211],[w5,w56,w109,w134,w155,w181,w211,w215],[w5,w87,w109,w134,w155,w181,w211,w215],[w5,w99,w109,w134,w155,w181,w215],[w5,w109,w134,w155,w181,w203,w211,w215],[w5,w109,w134,w171,w181,w211,w215],[w5,w109,w148,w155,w181,w211,w215],[w6,w109,w134,w155,w181,w211,w215],[w7,w22,w109,w134,w155,w181,w211,w215],[w7,w109,w134,w155,w181,w211,w215],[w9,w25,w109,w134,w155,w181,w211,w215],[w9,w109,w134,w155,w181,w211,w215],[0xa000a000a000a0,w14,w109,w134,w155,w181,w211,w215],[w10,w14,w109,w134,w155,w181,w211,w215],[w10,w22,w109,w134,w155,w181,w211,w215],[w10,w99,w109,w134,w155,w181,w211,w215],[w10,w109,w134,w155,w181,w211,w215],[w13,w14,w109,w134,w155,w181,w211,w215],[w13,w25,w109,w134,w155,w181,w211,w215],[w13,w105,w109,w134,w155,w181,w211,w215],[w13,w109,w134,w155,w181,w211,w215],[w14,w17,w109,w134,w155,w181,w211,w215],[w14,w22,w109,w134,w155,w181,w211,w215],[w14,w25,w109,w134,w155,w181,w211,w215],[w14,w30,w109,w155,w181,w211,w215],[w14,w34,w109,w155,w181,w211,w215],[w14,w41,w109,w134,w155,w181,w211,w215],[w14,w41,w109,w134,w181,w211,w215],[w14,w56,w109,w134,w155,w211,w215],[w14,w62,w109,w134,w155,w181,w211,w215],[w14,w64,w109,w134,w155,w181,w211,w215],[w14,w80,w109,w134,w155,w181,w211,w215],[w14,w99,w109,w134,w155,w181,w211,w215],[w14,w105,w109,w134,w155,w181,w211,w215],[w14,w109,w133,w155,w181,w211,w215],[w14,w109,w134,w150,w155,w181,w211,w215],[w14,w109,w134,w150,w181,w211,w215],[w14,w109,w134,w152,w155,w181,w211,w215],[w14,w109,w134,w153,w155,w181,w211,w215],[w14,w109,w134,w155,w181,w191,w211,w215],[w14,w109,w134,w155,w181,w194,w211,w215],[w14,w109,w134,w155,w181,w203,w211,w215],[w14,w109,w134,w155,w181,w205,w211,w215],[w14,w109,w134,w155,w181,w211,w215],[w14,w109,w134,w155,w181,w211,w215,0xffffffff00aa00aa],[w14,w109,w134,w155,w181,w211,w215,w221],[w14,w109,w134,w155,w181,w211,w215,w223],[w14,w109,w134,w155,w203,w211,w215],[w14,w109,w134,w156,w181,w211,w215],[w14,w109,w134,w171,w181,w211,w215],[w14,w109,w135,w155,w181,w211,w215],[w14,w109,w148,w155,w181,w211,w215],[w14,w109,w155,w173,w181,w211,w215],[w15,w109,w134,w155,w181,w211,w215],[w16,w109,w134,w155,w181,w211,w215],[w17,w109,w173,w181,w211,w215],[w20,w22,w109,w134,w155,w181,w211,w215],[w20,w25,w109,w134,w155,w181,w211,w215],[w20,w109,w134,w155,w181,w205,w211,w215],[w20,w109,w134,w155,w181,w211,w215],[w22,w25,w109,w134,w155,w181,w211,w215],[w22,w25,w109,w134,w155,w211,w215],[w22,w30,w109,w155,w181,w211,w215],[w22,w34,w109,w155,w181,w211,w215],[w22,w41,w109,w134,w181,w211,w215],[w22,w64,w109,w134,w155,w181,w211,w215],[w22,w92,w109,w134,w155,w181,w211,w215],[w22,w99,w109,w134,w155,w181,w215],[w22,w105,w109,w134,w155,w181,w211,w215],[w22,w109,w124,w134,w155,w181,w211,w215],[w22,w109,w134,w155,w178,w211,w215],[w22,w109,w134,w155,w181,w186,w211,w215],[w22,w109,w134,w155,w181,w203,w211,w215],[w22,w109,w134,w155,w181,w205,w215],[w22,w109,w134,w155,w181,w211,w215,w217],[w22,w109,w134,w155,w181,w211,w215,w221],[w22,w109,w134,w155,w181,w211,w215,w223],[w22,w109,w134,w171,w181,w211,w215],[w22,w109,w148,w155,w181,w211,w215],[w22,w109,w155,w173,w181,w211,w215],[w24,w109,w134,w155,w181,w211,w215],[w25,w30,w109,w155,w181,w211,w215],[w25,w34,w109,w155,w181,w211,w215],[w25,w41,w109,w134,w181,w211,w215],[w25,w56,w109,w134,w155,w211,w215],[w25,w62,w109,w134,w155,w181,w211,w215],[w25,w64,w109,w134,w155,w181,w211,w215],[w25,w88,w109,w134,w155,w181,w211,w215],[w25,w99,w109,w134,w155,w181,w211,w215],[w25,w105,w109,w134,w155,w181,w211],[w25,w105,w109,w134,w155,w181,w211,w215],[w25,w109,w126,w134,w155,w181,w211,w215],[w25,w109,w132,w155,w181,w211,w215],[w25,w109,w134,w149,w181,w211,w215],[w25,w109,w134,w155,w176,w211,w215],[w25,w109,w134,w155,w177,w181,w211,w215],[w25,w109,w134,w155,w181,w203,w211,w215],[w25,w109,w134,w155,w181,w205,w211],[w25,w109,w134,w155,w181,w205,w211,w215],[w25,w109,w134,w155,w181,w211,w215],[w25,w109,w134,w155,w203,w211,w215],[w25,w109,w134,w157,w181,w211,w215],[w25,w109,w134,w171,w181,w211,w215],[w25,w109,w136,w155,w181,w211,w215],[w25,w109,w148,w155,w181,w211,w215],[w25,w109,w155,w173,w181,w211,w215],[w27,w109,w134,w155,w181,w211,w215],[w28,w109,w134,w155,w181,w211,w215],[0xa0a0a0aaaaaaaaa,w109,w134,w155,w181,w211,w215],[0xa0aaaaa0a0aaaaa,w109,w134,w155,w181,w211,w215],[0xaaa0aaa0aaa0aaa,w109,w134,w155,w181,w211,w215],[w30,w41,w109,w181,w211,w215],[w30,w56,w109,w155,w181,w211,w215],[w30,w62,w109,w155,w181,w211,w215],[w30,w64,w109,w155,w181,w211,w215],[w30,w87,w109,w155,w181,w211,w215],[w30,w99,w109,w155,w181,w211,w215],[w30,w105,w109,w155,w181,w211,w215],[w30,w109,w155,w176,w181,w211,w215],[w30,w109,w155,w178,w181,w211,w215],[w30,w109,w155,w181,w203,w211,w215],[w30,w109,w155,w181,w205,w211,w215],[w34,w41,w109,w181,w211,w215],[w34,w56,w109,w155,w181,w211,w215],[w34,w62,w109,w155,w181,w211,w215],[w34,w64,w109,w155,w181,w211,w215]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 1168) (nx := stop_x_7) (decHints stop_P 8722 [0x9b00aa1df0050f00,0xf309b9b2007c200e,0xbd0e37b1df332b1d,0xe5c3e15b1df10bd,0xe0630dcdc300550,0xc1e35e051f0053e1,0xe53762df3862df3c,0x353e72df33cc2e31,0x557e30e53f2f3f1f,0xc1f3e1f5c2ff4f53,0xd000d001e54e3,0xbbbb200bb206c6c5,0xe0884df0e01b1b0,0x53e1484df10d74df,0x60dcdc8005505c5c,0xf50e2f0051e12e06,0x2e802e8d3f8055d2,0x50f005000b0054e0,0x9b2007c200e9b1e0,0xb1df0e01b1df309b,0xf10bdbd1000b0e07,0x5200e5c3e14b1d,0x553e10e0660dcdc2,0xe501e7b9e028f00,0xdf3552b2b192df2b,0x522f22f0e50d5002,0x551b88ebeb883eb5,0xb0e50b0b53082df3,0x22055c72df551b1,0x52f0e50e03e80e52,0xe7b5e3f5500803f5,0x602b2b61f0e2b112,0x1fe6cc2df66b92df,0xdfbe2df3e600b0b0,0xb15f2b0020200ae2,0xe103e636f606b2b2,0x614f600e6b02f6b1,0xe10a1f0073f000e,0xd1f06e604e6b03e6,0xe00c3df0061f2b11,0xe0a204e204b4b21,0xeec000b0e0cb3df,0xe22e0bb3dfab3df0,0xe093f64f05510e05,0x21e026e074f00550,0xb21e10d11a1f1e02,0xbd3df11a215e24b4,0x1ad3df81f113e3df,0x1e11e3df111b1b0e,0xe1421e11e0216e2,0xe15222e11e20e172,0x6b0e262ef3df2600,0x21fe265f2e200bfe,0x144df00500e3f110,0x200e4c1e00b00500,0x34dfa04c4c20040f,0xb0e0634df0e04,0xe1534df10e0fe0f1,0xdcdc2005200e5c3,0x13f00553e10e066,0x1b0551e0992e16e,0x206c6c51e00d0550,0xe01b1b0bbbb200bb,0xc74df0e0984df0,0x53e1484df101b1b1,0x60dcdc2005205c5c,0x5023f00551e12e06,0x10e08854f805582f,0xf50dddd56e02e84e,0x5001b30dddd800e4,0xb0b055004f4df05,0xb3000b0e00f4df00,0x89e055fe4df501b1,0xf003e502e800e508,0xb21e0d1f2e0110a3,0x5df0e0a204e204b4,0x25df000b0e092,0x5df525df000f00f3,0x1073f3e07e2de062,0x3b4e7020e020e021,0xe7335df0e7bb1e70,0x3c1e7845df635df1,0xe709d1b0e70535df,0x4fee7345df245df0,0xe70103f11019fe75,0x255df2e401e714f0,0xe4555df1e403b2e4,0x2c1e4a65df855df1,0xe406d6d0e40755df,0x2fee4565df465df0,0xe40152f11017fe48,0xd1df335331e402f0,0xc1df23399f335336,0x30e9b329a1df0323,0xc3e4b325e30e07c2,0x7442b552e32ea5e7,0x2000ea72faa32337,0x8b8bc44df8b1ea02,0xaa1e4c202200b0a5,0xc0c111e8b0e040f,0x2ea5e40f1e4b2332,0x233277441e7d1e0c,0xf66022000ea62faa,0x675df663b2e6eb4d,0x2ff3f3e3b0e1b5e6,0xe3b1e61e1b972f96,0x3df152205e61e1b9,0x22e51221225510de,0x3df551b1b0e51882,0x1e02b2b01e85e50e,0xe8088787554540e5,0xf94df0551e0181f4,0x1e52e0074df05500,0xdf501b1b10e08822,0x5505c5c502e5384,0x3e52e0660dcdc80,0x55f805584f5026f0,0x5df1e75e02e802e8,0xc00fe7bb4df2e797,0x45df0e709d1b2e3,0x16fe755fee7145df,0x75df1e402e76e3c0,0x2c00fe4cb4df2e4a,0xf265df0e406d6d2e,0x14fe484fee4365d,0xe04e22e02e46e2c,0x15df000b0e0925df,0x325df000f00f300d,0x7f3e07e2be0425df,0x115111e20e02020e,0x1181df115118d1df,0x4e14e7b10e2b121e,0x6610edc115510e5c,0x3e7b002bbe12b2b1,0xd2df2e6c92df60e1,0xf2b2e1cc610bce67,0x63345f316b2b2b08,0x6b05f6b110e5111e,0x3d9f310e604f610e,0x6cccc1176f183ffd,0x2053ecc7e65e6b3e,0x200e92f51c3dffd1,0x92f22a24b4b20220,0xf001efddb3dffd0e,0xf655c5c0e2b70f70,0xcfd551fdfd110e92,0x25f1fd1e92f1f7fe,0xf199002b12b17744,0xecec92f083f1fd92,0xb11511054df11511,0xd12e7d14b120e100,0xc115510e5c5e1fdf,0x553e1fdfd16610ed,0x90e12b2b2e194f11,0xf274df1c102e17d9,0x4dfde1c24e1c7a4d,0xf760df0e503e1ce7,0x1f1c0d4f5760df38,0xcd7f2e1c2e00e1c7,0xdf35f760df4d4f01,0x1c71c045760df760,0xf03e1c5e01e1c46f,0x22076f9e1c04ed4,0xa25df3103221e2b2,0x12252215050b013,0x2b177443300f15df,0x7b1e2b9900fdfd0e,0xf34f00f7bd9f7e,0xdf09fe7032e2b12e,0xe71e9d713c0e7735,0xd12fe72e9d46f9dc,0x71b2e704f1e711e9,0x12c0e4955df09fe4,0xe6d35f6dce41e6d4,0x5f2e41e6d12fe42,0xe5200d506d6d2e4,0x203b1e806b1e503b,0xb0e5af4df55060e8,0xe58cf6e5066e500,0x6f2e52e00e8acf80,0x1fe88e501e86e5c,0xbd333e824f2e856f,0xdf33bd2e32e2bec3,0xcfd6f3222e2b3972,0x1df0e2b5e31e2b3b,0x2b4e348f386f2ba2,0xe200f22bd03fe21e,0x326fe2725df0e250,0xf2bf0e2be6f2b1e,0x50f001e00ff21df0,0xcb3006b500ecb1e0,0xc100ce2df00630cb,0xe2df118e2df10ccc,0xe4b0078f0020e19,0xe10e0a300e200220,0xe203b4e201006e3a,0x2061e203b1e206b1,0xf0e201b51e2d05df,0xd15df22615df515d,0xe102e2b11026fe2,0x200e9b003bf00200,0xe4b9e123306f307c,0x30ce11ea02e7c200,0xe9b001a1df005003,0xdf309b9b2007c200,0xdf01e38b1df330b1,0x2b1e03b1df0e06b1,0xf32b2b88f0e2bf9f,0xbdbd1e3ecf0e34a,0xe0f321e308e149f1,0xe3eb5322f22f2b33,0x3300f331b33ebeb0,0xb35f72df533772df,0x2ba5f3af2b872df2,0xe2b5e32e2b27f02b,0x3831df2b931df0,0xe0f000b1e0113e3,0xbbbb200bb200e6c0,0xe1f74df10e01b1b0,0xe1184df0e1584df0,0x9af2b03d58f3d1,0xf0e01bf303d98f3d,0x1df3d3e106bf00f6,0x1003daaf3d003d54,0x1e01137ff8fbaf0e,0xb3b3cf2b20e0f27f,0xf3606b2fcf2b3b03,0x6a41df3203b2f41d,0xf0bd49f100ff6f06,0x1df05066d41df043,0xf3d0f05df015dfc4,0xd85f3d0b9f2b3d47,0x5f3d34e12e0b4f33,0xe2b5e9c03d8af3d9,0x2e2b1100e7b5e300,0x9b000bf005000e10,0xf309b9b2007c200e,0xb2e02e3dbf33fa1d,0xb2b5af0e2bb71df2,0x3d61df0e3671df32,0x8f0e01af02e3c5f3,0xecb1e0200335e06,0x630cbcb3006b50,0x117e2df2e101f2df,0x1df2b11e8f0e1faf,0x9f32b2b17f0e2bc7,0x6e36e04e3daf0e31,0xe34df000b00100,0xf32f2006b200eb1f,0x5b4df2e10e066032,0xf2b0e5fc8fe5f1e1,0xe5feafe5f00361d,0x59f00a6f0e077f3,0x144dfe8f0e099ce1,0x2b3b03b3b9cf2b20,0x571df3606b2b61df,0x6f066e61df3203b2,0xf1505143f0125dfa,0x5f1a05df68f1205d,0xe5f029f2be5fa4fe,0xc5f0067f3e5f89f,0xfa8fe5f34e1087f0,0xe2b5e9c0e5fb5fe5,0x2e2b1100e7b5e300,0xe4b30e25e9b00e10,0x22e2b2e32ea5e7c3,0xe9b323bf0324c1df,0x440e2b4e3007c230,0xb04eab6faa3233aa,0x30b32324ebd302b2,0xe3eb5322f22f2b3,0x31b1b2e31b33ebeb,0xc1df22e2b3772df3,0xe31e2b21a1df0325,0x81df2b581df0e2b5,0x113e3000b0b0e34,0xe020050060050f1e,0xcbcb3006b500ecb1,0x663e103f2df00630,0x6c1df0e07e2df00,0x7c200e9b000bf0e,0x4e3da1df309b9b20,0x1df2b221006e38e0,0x9b24b4b633df4bb8,0xb881df6e9b0e1d0e,0xdf353538af30e269,0x33df2b1e9b5f3033,0x4fe9b2ba1df22b2,0x297f1d1e21d1d79f,0xe2b1e32326e32e93,0xdcf2b32b2b981df1,0xe7c04d4d0763df7c,0x440053df7cd81df5,0xf1353df15051b9f0,0xb9b4553df00e4129,0xe404d009f05fe7c9,0x2b1108e7c05e14d0,0xb232234c330e102e,0x32ea3e26200e23b3,0xc229b9b1e21e7b2e,0x9b2e20e7b5e30e07,0x279f22b8f2e2330e,0x3df891df30725e30,0x4b20acac04a3dfa6,0x91df23b03b4bccf,0xf18081b4f02202d2,0x3df00e7167f1683d,0x7af226cf20e7c288,0x9f775cf2e75e32,0x203305e1ac0e20ac,0x2e7b1100e704b11,0x2d04df2f91df00e1,0x10a3e20e4b200b0b,0xfe2eb3df0e187f1e,0xb4b21e1e0f2e102f,0x16e27e10ea215e24,0xbf1e275f21e11e02,0xf1e02211e20e1225,0x4e204b4b21e0e14d,0xd12e05e28e10ea20,0x9f20e16a1df10bdb,0x225e0227cf1e2e,0x3b3b21e06004e9b,0x9b9b29e10ea204e2,0xe020e012f207c20,0xebd0022002e38e12,0xbb200e6c1e00b004,0x11e01b1b0bbbb200,0x9b5e1f74df101b1b,0xf309b9b2007c200e,0xb0e08b1df0e0791d,0xdf5a1df0b0df4e10,0xf4a1df580df000b0,0xf3a1df0e13e0580d,0x50060050f3e0aa97,0x6b200eb1f1e00b00,0x10e066032f32f200,0x9b1e05b4df00663e,0xf309b9b2007c200e,0x4e10b0e0dbf0e069,0x2d0df8a1df2d0df,0x3d0df7a1df3d0df0,0x1e9b4d4d0e0996e0,0xe4df7cca1df5e7c0,0x4df1505188f02208,0xae4df050515af19e,0xd0091df4e7c09b20,0xcfe7c5e14d0e204,0x3e4b30e102e2b110,0x664e33e9b6303e7c,0x7c1e9b332337ea7b,0x881df7c7cfb1df3e,0x33115e7b5e30e07c,0x1df2ba0acac00e7b,0xdfa4b4b945df4bbb,0xa00e9b38e4dfaca1,0x1ce4df18081ecf0a,0xde4df06061d61df,0xbaad81dfaadb1dfa,0x1ac0ea0ac012f309,0xaa81dfaeb1dfa35e,0xe7b5e300e2b5e9ca,0xe4b30e102e2b1100,0x3301f3001f333ea3,0x552e32ea3b3b3366,0xc39b9b4ea335ea7b,0xb6e37c7c0c1df1e7,0xe3b1e07b7b2111e7,0xdc00dc001ea200,0x1fe11ea03b3b2066,0x7e301e7c01e9b000,0xca45df9c1e10e020,0x5df39c9c9e4df0e9,0x1051e3ce4df0e3c2,0x2e1038e1bd0e149f,0x2e108e34b4b11233,0xdf0e2bb45df2b1e0,0x7bd25df7b2b2bae4,0xb25df7b7bde4df0e,0xf0e168f2e1057b7b,0xe2b07b7b4e04e151,0x2000b005e16e7b00,0x1e30a204e204b4b,0x2b11000fe24e0b6e,0x500e60f5e021102e,0x3f1e06600e60f005,0xef4df005005004,0x4e08e1105df10551,0x320024b0981df7bf,0xb0b04e16e07b7b0,0x67c06f9e7c5e9b0,0x505050f04ebd022,0xf3e7c0e9b20a05df,0xb5e10b0e20b0b012,0xe102e2b1100cfe9,0xedc005500e5c1e0,0x5111af2e10e0660,0xe2b099be0a05df0e,0xb21e02e1007e7b00,0xf7e10ea204e204b4,0x2e07e24e04e1c05d,0x3005500e5c1e02e1,0x5502e30e0630dcdc,0x20050f00b05df00,0xa1df9e0d05df0050,0x33033e91df1e0a,0xb0b0e02e306e7b,0x100e0baa3e20e4b2,0xe21b25df0e1c5f1e,0xe9b03c3c00e102af,0xf022067c06f1e7c5,0xc25df101f001f14a,0x5df0dc0dc1671df1,0x12f3e7c0e9b20d2,0xcfe9b5e13c0e203c,0xc3c00e102e2b1100,0xcab1df1e7c5e9b03,0x1b185f0220035df7,0xe7189f1935df11b0,0xc7c0e9b20b35df00,0x3c0e203c07c12f7,0xa1df15bf0e14a1df,0x1100efe9b7cf0e17,0xc2c00e11e01481df,0xbbb1df5e9b01e7c2,0x1f9f04b4b0945df9,0x71df1a45df15d05d,0x9b0b45df05c05c1b,0x2c0ccf1e9b07c1e,0xcfe9b5e12c0e4b,0xb2c2c00e102e2b11,0xe9b055df9bcb1df9,0x440455df9bdb1df6,0xb55df1ab0ab147f0,0xc4d55df00e41a4f1,0x2c05cf0e9b407c7,0x5f0e15a1df02c0e4,0xe9be9f0e18a1df17,0x11e01581df1100cf,0xbfb1df6e9b0efc0e,0x5df9b1c1df6e9b69,0xdf3838395f30e2c6,0x75df7b1e9a8f3f65,0xf2e9bb8f0e9b27b1,0x1dffc1e2fcfc991d,0x9bb6f3e9b3e9323a,0x9b72f5e9b0c1df9b,0x7b7b7bf1e7b1e3ce,0xb3d1df2b200b0b03,0x6b2ec1df2b3b03b3,0x7b203b21d1df7b60,0xb0d1df05066fc1df,0xf4df1505157f04e0,0xa05df0502150f1f,0xb9b0df4d1df9b0df,0xd1df590df0ac1df2,0xb0b0fbf7b590df2,0x1df1e101e0b0d1df,0x90df2bcc1df0e1dc,0x9c1df590df5d1df5,0x111e2b590df590df,0x11e7b00e2b09b0df,0xb1100e7b0590df1,0xf9c200b0b00e104e,0x1df9c3b03b3b3e1d,0x3b21e1df3606b2fd,0x4e0b0660e1df320,0xf05050ad1df04ebd,0xf4e1df380df0305d,0xf33f0dd1df9c380d,0xb0ed1df333f2e1d,0xdf33f31e02ebd02e,0x3f33fcd1df33f5e1,0xe3009c380df5e9c3,0xe105e0b100333f5,0x1b1e3b2e62c4df66,0xfc8e1df2e3b1e65e,0x9e3b1e61e1bab6fa,0xc62df35337e61e1b,0x22f22f2b33e42df3,0x31b33ebeb0e3eb53,0xdf2b2b3472df3353,0xdf55e32e2b02b0f1,0xce1df6f1df0357f1,0x113e3003be1df2b,0x6b500ecb3e051e,0xf0e10500630cbcb3,0x2bcf1df2b3e16e2d,0xf1df32b2b1f1df0e,0xcccc1e33f1df0e39,0x1006e37e15f1df10,0x80055060f60f53e0,0x100b001e8060f60f,0x887e042f115f4df,0x1e02e50e02e800e5,0x54df0202043f04e1,0xb03b3bbf1df2b20b,0x1df3606b52f1df53,0x664f1df3203b28f,0x6f1df0cc5f1df155,0xb0dfabf5b0df042f,0xaf1df4bf0ee1df55,0xbf34e12e09bf34bf,0xf4bf8bf4bfef1df4,0xe85e300e55e9c4b,0xecc330e102e2b110,0x2e2b03bd2df03e51,0xdf36e2df030e66e3,0x22f2b33642df3272,0x33ebeb0e3eb5322f,0x472df331b1b2e31b,0x3312df2b612df2b3,0xe7b702df000b331,0x1e0b1010b3e31e2b,0x3133d02df030b533,0x2df902df11e50ecc,0x60e362e2b12bf3cd,0x10e5112df510b0b3,0xb512df2b2e1e02df,0x212df32ba02df2b2,0x2df2ecc33b02df33,0x2dfb90df10b0b1c0,0xdf1402df5b90df71,0xdf3b60df412dfb60,0x1cccc11602df1502,0x60df3161f11802df,0xdfc9fb60df812dfb,0x6e82e511b60dfb60,0x2eccf02df012dfcc,0x232e12df8af35eeb,0x1b6eeb323dfb12df,0xf2b1e58bf31d1d4e,0xeeb372dfeb2bf23d,0x2df1b1d331d1b05f,0x2df55d12df1e1bc1,0xdf2b2e1b1dae1ba1,0x22df5c9f0e2bf12,0xdfb9f2b5eeb1b0e5,0x43df322df42b4622,0xdf2b0e4d0e55eeb8,0xf253df2b5542bee1,0xd122df07feeb0e22,0xf422df31f4d2b2b4,0x222df55522df1e31,0x1f31f0e54d4d9eeb,0x2df0e2b722df2b3,0xe1b31f0e5822df54,0x2df232032dfb4f35,0xeb1eebf23673dfd2,0xe89bf3acac1e1beb,0xfe1b1eeb583df7b1,0xbebf332dfebfeb01,0xdf1bac33ac122dfe,0xdf88f22df1e1be22,0x8eb1e1bac33ebc22,0x2df7b2e1bac3ebf8,0x32df8502df0e7b13,0xdf542df2031b0e82,0xf39f96f3714df6f3,0x24b4b2022020832d,0xe6d32df0e00e8226,0xb0e5af3df0c32df0,0xb330b3ebeb35dbd,0xd52dfada32df2ead,0xf222dff32df0db7f,0xf5b7f00c22dfe32d,0x10a12df042df5e3,0x3ec354dfec000e1,0xdbcfd6f3354df27f,0xe0c8d8d0c8d5d5d8,0x5330f2f454df0e00,0x2df22f22fdbb42df,0xf0eeb942df3eb5b2,0xb00b330b1b3632d,0x55742df0b1b3030b,0xf322dfc42df442df,0xfe0f033d22dfa42d,0xfd42dfe0fe0f842d,0x2df0e00e1010b12d,0x248f0b574df0b05,0x8f2a52df152df00b,0xfdbdba7f842df024,0xf02e1bdbdb1b1ba7,0xb1b001cc1f1c352d,0xdfa7fdb752dfdb01,0xf1bdb552dfdb0a22,0xf00452df00b0532d,0xe0f42df00b0b932d,0xdb852dfdb0342df0,0x22dfa7fdbdbc52df,0xb52dfdb652dfdb04,0x1b5e0e22df1bdbdb,0xdbc12dfdb952dfdb,0xb00a7fdb00a7fdb0,0x252df001bdb001bd,0x2df43f03602df0e0,0xa9f33d4df3b4dfb6,0x20154df0742dff5f,0xe00e822624b4b202,0x2fdb262df0e50550,0x2df3eb5922df22f2,0xb1b3432df0eeb06,0x2e0df42df0d00b33,0xf522df362dfadb7f,0xe52df00f22df162d,0xd12df462dfb7f55,0xf1702dff52df1101,0x223a5f3af300802d,0xe0f354dfe0f354df,0xafececa22a24b4b2,0x1f7d4df0f1df0af0,0x2df072df335d4dff,0xdf33032dff62df62,0xb5ececa52dfec152,0xb330b3ebeb35dbd,0xdf1eec30b0b962df,0xf172df832df55a62,0xd62df0eec0afe12d,0x2df1ece62df902df,0xe2b1e6f2b4d4dfd6,0xe510e0b1e80e7b62,0xdf882dfea0df111,0xdf670df1722df5ea,0xe1132df8670df182,0xe142f42f11252df2,0x70dff82df670df51,0x670df670dff12df6,0x111e7b12e5111e2b,0xcc2e0b550b0b12e8,0x4df042f0e1572df1,0x54e7b2e2b02b5d,0xdff4f0e2b6f1df03,0x42df7b282df2b982,0xdf2b00832df7b7b7,0xf5e7b3e2b7b7bc32,0x133110101e542f42,0xb1b3030b0b0e02df,0x2b2b672df042f0e2,0xe2b2a54df030e230,0xb3323322bdbd4e31,0xf2ba82df0e2b0e01,0xb0b330b0b3382d,0xe30b0b7e31e2b330,0x4e2b1b0e3972df0,0x21df2b6d4dfe62df,0x501e80e7b62e2b0f,0xa72df500b055660b,0xf4b0df0672df00e5,0x822df54b0dfb82d,0x8270df482df270df,0xf00f42df2e0232df,0x92df270df52e056,0xf270df022df270df,0x1e7b04e51e2b270d,0xdf0050b5500b04e8,0xd02df00b72df0572,0xb1b1b0f02df012df,0xe2b454df2b7d4df2,0xe57f1df5352b2e82,0xdf5c82df42f2b2b1,0xd32df88352df8582,0xe588142df88562df,0xb112df530e55e7b4,0x51b0e2b42f42f2b2,0x1b1e50b1e5a72df5,0xe03e80e52022033,0x2b2bbf4df2b2b1e5,0xb2b0e522b2b202df,0x2df2bd82dfdf4df2,0x8ad0e5e52df00868,0x2b2b0e14e7b1e50e,0x2b2b912df0e2b30b,0xf0551b1e5d72df55,0x30e57e31e5038d4d,0x32e5cccc33cf4df0,0x3782df5e82df1b3,0xdf55662df5f52df0,0xc2e2b6e31e533242,0xe72df1e3b72df03c,0xf85f831df551b1e3,0xdfa42df286f2f62d,0xf0e3c0e1bdeeb654,0xf7582dfaf1dfbe1d,0x22f835df282df7e1,0x82df3c1b1bebeb2e,0xd652df9d3c481df3,0xf162df2e9db52df9,0xfeebe32df03f682d,0x82df3c2e9d3c3c0e,0x2df312df3c782df1,0x1df1e9d482df9d41,0xa21df4072df47f93,0xd80df854dfc42df4,0x2c2eab1eebabab5e,0x4c82dfabfce1df0e,0xeba55df982df4c2f,0x332df0e22febab0e,0x6d2c581dfa82df2c,0x2e6dc52df6d852df,0x2df52fd82df362df,0xe6d2c2c0efe22ff3,0xf2ce82df882df2c2,0xb82df6d712df612d,0x232172df95f31e6d,0xeb4e1b954dfd42df,0xef1df3fcfc1e1bae,0x1eeb7be65df7b1e8,0xc33fc732df2eeb1b,0x62df1e1b952df1bf,0x7e1b4eeb042df884,0xbfc39eeb1b1bebeb,0xdf0e7bf82df7b2e1,0xf11b0e8092df8812,0xf155254df1212157,0x122b2188210ec70d,0xf10e51cc14e0b2e8,0xdf892dfc70df142,0xdfc60df1392df5c7,0xb1492df8c60df792,0x2f42f11592df10e0,0xf992dfc60df51e14,0xdfc60df292dfc60d,0x2e7b2e5111e2bc60,0x1692df19e0b2e811,0x4b2a2df2b2342f0e,0x1e9b5f33e6b733df,0xe66ecb223dfd92df,0x6e23df30e538bf33,0xfecb9dd2df991d1d,0x9e92df993931d606,0xdf3de699f92df993,0xf3e61d6c9f0e30a2,0xaa2df2b401e61a2d,0x29f03e6b863df6b,0xf5ea0f0743df00e4,0x440f43dfa0f5a2d,0x1153df10e51ee1df,0x7fea0fcbcb44d4d,0xf1e104004003a2df,0xaea0f06b6b114a2d,0xb402df2b116a2df0,0xb7a2df0e6b4404d2,0xa3df63b2df3201e6,0x3df00e7067f03e65,0x3bcbfa2dfcb2057,0xf07702d7ca2df73b,0xcac1483df10e819b,0x7003fe6a0fa0f67a,0x7003a2df770b2df,0x6611ba2df1e1070,0xda2df02e5c117033,0xf2e60ac0502df311,0xb0c2df01e6ea2d,0xb0df07b3df0e087f,0x2df8c7b0dfab2df7,0xdf9b2df8b0df8c6b,0xb1e107b2df8c8b0,0xe0b066e0b3f2df1e,0x60e0bad2df9d2df3,0xc048c048c00b0506,0x15b2df1e1078c078,0xc8c98c98c8c1a1f1,0x92f92f07b0df118,0xe92f08b0df118c,0x11210183f118b2df,0x12119d1df11514df,0xe4b110d3df11220e,0xe151aa10e2112210,0x10b011cb131cb155,0xdf1166111e02bf31,0xdfeb2df4a0df18d2,0xfdb2df4a0df114a0,0x1f1e188996e14a0d,0x20011cb2df0e18,0x220e020050f000b,0x2200e4b007f3df0,0xe6b6e11e600e20,0xb0e0ce2df0e00e6,0x118c2df10cccc100,0xe101e67e1cc2df,0x8f0e0e8f0020010e,0xf01cf744df1cf007,0x44df11f00f34df11,0x7d7d044df7d011f4,0xecb006b500ecb7e1,0xe100b00660e06300,0x3c2df4e060e00b2,0xc2df111c2df0e10e,0xe00e107d0d92df2,0xf001d4df0043f001,0x84df0e0724df006a,0xe6c00d34df0e0d,0x1b1b0bbbb200bb2,0xe1b74df101b1b11e,0xecb006b500ecb3,0xb0e0fe2df0e063,0xdf0060e14c2df0e1,0xf00ca0df7c2dfca0,0xe0370df6c2df370d,0xc0e92df5c2df2e11,0xe011602df10e00e1,0xb4b4df0b0076f111,0x2026d2df000b0200,0xd2dfb80df01c2df0,0x6f09c2df6bb80df2,0x6ac2df616ffc2df1,0xdfb80df0661e100e,0x8a2df6bb80df3d2,0xb2df616f0d2df16f,0xb2df00dc2df00b01,0xb2df0e14c2df00bb,0x80df4d2dfb80df1f,0xd2df16f04a2df6bb,0xc2df00ba2df616f1,0x16f60e105b2df00e,0x6f16ff92df16fbbf,0xdf116b06bb80df1,0x16f11606616f60b8,0x2df702df11bc2df0,0x2000b0050f0080,0x4df0e08b4df0e00b,0x2006b200eb1f00e3,0xecb7e11e6032f32f,0x630cbcb6006b500,0x6de10b0e01f2df0e,0x1102e600660660,0x200faf000e100e6,0x2200e4b00144df0e,0xf09e10e0aa00e200,0x16d2df0e10e0703d,0xecb006b500ecb1e,0x2e100b00660e0630,0xe108c099060e00b,0x4df0202017f010e0,0xd2df5ea0f01ecbf3,0x1df05506e4dfa0fe,0xdf17e4df10e511f,0xb003df6b0da0dfda,0xca2df1ea0f00e6,0x1e106b2df001e2df,0xfea0f1e6b119c2df,0xa02df311fd2df00c,0xe2df2e6b0da0df0,0x4df0a0a0daf01e6b,0x5df4bbf2df2ba004,0x4dfaed2df2b4b0c4,0x3f1df06600ecb36e,0x5a0df1be4df10e81,0xbcb103dfcb05a0df,0xe68f2df605a2df2,0x107b2df004e2df00,0xe9c05e611ac2df1e,0x2df3112e2df0ee65,0xe2df2e605a0df0b0,0x9ccf2df9c2e01e63,0x34f2df39cfd2df9c,0x110e5105532e2df3,0xf203df6b0df00b0b,0xb70df06a2df56b0d,0xda2df3b70df9f2df,0xf1e100b00ee2df00,0xb70df31d1f11bc2d,0xf0a2dfb70df503df,0xe55e9cb70dfb70d,0xcc0b35e8060e0b0,0x12ecc00e0b550b0b,0x4df0e9cd45df9c3e,0xf0e3e25df39c9c7e,0x5f1df100e533be4d,0xe31e9c33de1cc0e1,0x10b11000e51cccc5,0xe3c02df331ecc0e,0x220e0115e2df0e1,0x2200e4b00b44df0,0x20050f1e0a300e20,0xe0b7e01e30600200,0xb0ce34e2b033000,0xe09e2df033111e0,0x9cdf2df9c2e03006,0x35f2df39c0e2df9c,0x2ecc005533e2df3,0xdf05e2df2ecc100b,0xdf59a0df303df9a0,0xdfaf2df490df07a2,0x2f2df00ea2df3490,0xf004c2df08b2df00,0xf3cb2df0ecc10024,0x31a2df5603df9a0d,0x800633604e500330,0x50b5500b0361161e,0x2dfccd02df2ecc00,0x60f60f53e066ccf0,0x1e6060f60f600550,0x551000b004ecc00,0xe506600fe15f4df1,0xf11e01e50e08e604,0xf001e67e5001012d,0xecb0144df0202050,0xb04ecc03e69ea0f5,0x63ea0f1ecb00b0,0x2df1e100b003f2df,0xcc008fecb5e611cc,0xf02ecc2e60b0b02e,0xf3c2df00703df0c5,0x2b2bef2df2b0344d,0xf336f2df32b1e2df,0x5df60053c5f34e2d,0x48c00b0b1e10692,0xb0b073078c042b,0xc3173f11ec2df1e1,0xb9c9c113e8c92b98,0xe7b2e30633600e2,0x2df02bf311de2df0,0x2f2df005e7f0500f,0xf0202019f01d9f11,0xe61ea0f5ecb0444d,0x101f001f19f1df03,0xc90dfc90df1e25df,0x2b2df3ea0f1ecb0,0xe109b2df006f2df0,0xfecb136f11fc2df1,0x212df3114f2df00e,0x6c90df660c90df0,0x89f0145f115f2df,0xf5ecb0644df00e7,0xf25dfa0f7f2df9ea,0x11b01b1af1df0770,0xecb703c3c1435df,0xf070070066a0fa0f,0x2df1db2df0e16c2d,0xf012fecb114f111d,0x412df312df119f2d,0x1af2df073c7703c1,0xb04b0c71df0104f1,0x5ecb01e6b744df04,0xb6b0c45dfcbbf2df,0xdf15d05d1cf1df06,0xb0d90dfd90df1d45,0xa2df2ecb9a2df1ec,0xab2df00ef2df00f,0xcb115f112d2df1e1,0x2df311cf2df00efe,0xdf6b6b0d90df051,0x108f11df2df06bd9,0xb0944df00e40a4f0,0xbf45dfcbff2df5ec,0x355dfcb103df6ec,0x5df1ab0ab1abf044,0xcb406b6b42c2c165,0xdf04004000b2df0e,0xd2df1eb2df0e17c2,0xdf010fecb102f114,0x1712df612df11203,0x11303df042c4402c,0x2c2df1e9a8f3105f,0x6ecb0e66ecba44df,0x30e6b65dfcb403df,0x6d65df30e83ef1df,0x2df2ecb62ecbfcfc,0x395c2df99393fc4b,0xe64ecb1e699bbf99,0x3df3becb662ecb5,0xf3e6fc6812df0e35,0xb00e200b01e6603d,0xb03b3be03df2b200,0x603b6c03df6602e6,0x4df10e51202df05e,0xe6bf03df6e6b11f,0x200200622d03df20,0xb05e611a03df1e10,0xf311b03df0be68e6,0xad1df05e600912d,0xe80df20824df0202,0xcc03e8202360551e,0x3dfe80df00b0b08e,0xdf0113df5e80df51,0xdf3070df413df070,0x11313df1e12e0213,0xf613df070df31a3f,0xdf070df013df070d,0xe85e300e55e9c070,0xb4ea02ecc08e0b00,0xe603b1ea06b1ea03,0x1baadcdcaadcdc02,0xc2e1b01fea4e604e,0xe12e01b11012fed,0x1ea06b1ea03b4ea0,0xf01faa00b02e603b,0x4e600e1b00e2aa01,0x1010fea2e1b01fea,0xe9b4ea00e12e01b1,0xe0b00e200e69e7c1,0xe0bcea4e604e1b00,0x6fea8e602e1b02,0x2263b20e102e0b11,0x3df9e6ee3b2183df,0x1b1e71e1b279f281,0xb52e1d18fe25e61e,0xe2c23dfb23df1e21,0xd9e9d23df91e2661,0x9e22e96e1d02fe21,0x2133df0ffe24e3df,0x1eb2f9e91b221d0e,0xe27e91e1bde258e2,0x333df0ffe2cf3df9,0xdf1e21b51e21d0e2,0xf10fe922923df823,0x225e6a12df55a13d,0xe4c1d0e4df1d4b4b,0x1d1d00fe4c334df4,0xe1d0e2661d6e4c9b,0xe1dd13df1d0c0c50,0xe4c22e13df1d0e90,0x23df2e1d22813df0,0xf5e1d9e4c2e90c20,0xdf4b4b220c99123d,0x74df6ebb1e4df874,0x3e1b03febbe84df9,0xf1df13df0e1b3ebb,0xf8aff8f533df723d,0xdf423df0e21d913d,0xc13dfb13df1e5523,0x297f2023df1b5ebb,0xdf01fe1b3e90e50e,0x5e92df55623dfc12,0x92e4df0e92250e95,0x9fe99b4df43e6b0e,0x9b5f0e91d93e63b0,0x14fe950e9523df0e,0xf2e6d12df55a23df,0xd3e4dfdd51e6f92d,0x1df320e1d1b0dfed,0x5a23df1e1b3e1dcd,0x1b1d06fe1ba13df5,0x1b3013df30e50e1d,0x991e50a2df3e1d2e,0x1d60efe30f94e4df,0x1d1d999c1df2b20e,0x62e955623df0e1d9,0x2df2b0e50e1d07fe,0xf12df2e1d61d2b29,0x3fe21e51d1e61d1d,0xe91e329b12fe21d1,0xf55be950e9433df4,0xdf60afe5b2e55e4d,0x523df59981df9123,0xd05fe82e92e522e5,0x5022df2e58bf2e51,0x63df44ae51a2df2e,0xe33df4ce2d2e3b4b,0xdf0e41ebc4b33df4,0xbc4a33df409f4933,0x22dfbcbcc33df2e4,0x3df3a2df44d33df1,0x52e4d1afe4bc44f3,0x43dfc43df0e4031f,0x4e43df1e406b2e4d,0xe45e4d002fe44d9e,0xe4453df10fe46dd,0x1e090df9e4bb414d,0x5fe41e31fde458e4,0x50e404d0e4653df2,0x43dfa43df0e4031f,0x1222df11012fe4b,0xe11e]) stop_cfg (stop_l_7) stop_n_7 rfl (by decide +kernel)
def stop_d_8_1 : List (List Nat) := [[w34,w87,w109,w155,w181,w211,w215],[w34,w99,w109,w155,w181,w211,w215],[w34,w105,w109,w155,w181,w211,w215],[w34,w109,w155,w176,w181,w211,w215],[w34,w109,w155,w178,w181,w211,w215],[w34,w109,w155,w181,w203,w211,w215],[w34,w109,w155,w181,w205,w211,w215],[w35,w105,w109,w155,w181,w211,w215],[w36,w99,w109,w155,w181,w211,w215],[w41,w56,w109,w134,w181,w211,w215],[w41,w62,w109,w134,w181,w211,w215],[w41,w64,w109,w134,w181,w211,w215],[w41,w79,w109,w181,w211,w215],[w41,w87,w109,w134,w155,w181,w211,w215],[w41,w87,w109,w134,w181,w211,w215],[w41,w99,w109,w134,w181,w211,w215],[w41,w105,w109,w134,w181,w211,w215],[w41,w109,w131,w134,w181,w211,w215],[w41,w109,w134,w176,w181,w211,w215],[w41,w109,w134,w178,w181,w211,w215],[w41,w109,w134,w181,w188,w211,w215],[w41,w109,w134,w181,w203,w211,w215],[w41,w109,w134,w181,w205,w211,w215],[w41,w109,w134,w181,w211,w215],[w41,w109,w138,w181,w211,w215],[w41,w109,w148,w181,w211,w215],[w41,w109,w173,w181,w211,w215],[w42,w105,w109,w134,w181,w211,w215],[w42,w109,w134,w181,w211,w215],[w43,w99,w109,w134,w181,w211,w215],[w43,w109,w134,w181,w211,w215],[w45,w109,w134,w181,w211,w215],[w50,w109,w155,w181,w211,w215],[w56,w99,w109,w134,w155,w181,w211,w215],[w56,w105,w109,w134,w155,w181,w211,w215],[w56,w109,w134,w155,w181,w205,w211,w215],[w56,w109,w134,w171,w181,w211,w215],[w56,w109,w148,w155,w181,w211,w215],[w56,w109,w155,w173,w181,w211,w215],[w57,w105,w109,w134,w155,w181,w211,w215],[w60,w99,w109,w134,w155,w181,w211,w215],[0x5555000000000000,w109,w134,w155,w181,w205,w211,w215],[0x5555000000000000,w109,w134,w155,w181,w211,w215],[w62,w87,w109,w134,w155,w181,w211,w215],[w62,w94,w109,w134,w155,w181,w211,w215],[w62,w99,w109,w134,w155,w181,w215],[w62,w105,w109,w134,w155,w181,w211,w215],[w62,w109,w113,w134,w155,w181,w211,w215],[w62,w109,w134,w155,w178,w181,w211,w215],[w62,w109,w134,w155,w181,w193,w211,w215],[w62,w109,w134,w155,w181,w205,w215],[w62,w109,w134,w155,w181,w211,w215,0xffffffff55550000],[w62,w109,w134,w155,w181,w211,w215,w223],[w62,w109,w134,w171,w181,w211,w215],[w62,w109,w148,w155,w181,w211,w215],[w62,w109,w155,w173,w181,w211,w215],[w62,w134,w171,w181,w211,w215],[w62,w148,w155,w181,w211,w215],[w63,w105,w109,w134,w155,w181,w211,w215],[w63,w109,w134,w155,w181,w211,w215],[w64,w87,w109,w134,w155,w181,w211,w215],[w64,w89,w109,w134,w155,w181,w211,w215],[w64,w99,w109,w134,w155,w181,w211,w215],[w64,w104,w109,w134,w155,w181,w211,w215],[w64,w104,w109,w134,w155,w181,w215],[w64,w105,w109,w134,w155,w181,w211],[w64,w105,w109,w134,w155,w181,w211,w215],[w64,w109,w134,w155,w176,w181,w211,w215],[w64,w109,w134,w155,w178,w181,w211,w215],[w64,w109,w134,w155,w181,w195,w211,w215],[w64,w109,w134,w155,w181,w205,w211,w215],[w64,w109,w134,w155,w181,w211,w215],[w64,w109,w134,w155,w181,w212,w215],[w64,w109,w134,w171,w181,w211,w215],[w64,w109,w148,w155,w181,w211,w215],[w64,w109,w155,w173,w181,w211,w215],[w66,w109,w134,w155,w181,w211,w215],[w68,w99,w109,w134,w155,w181,w211,w215],[w68,w109,w134,w155,w181,w211,w215],[w74,w109,w134,w155,w181,w211,w215],[w77,w109,w134,w155,w181,w211,w215],[w80,w87,w109,w134,w155,w181,w211,w215],[w81,w99,w109,w134,w155,w181,w211,w215],[w86,w105,w109,w134,w155,w181,w211,w215],[w87,w99,w109,w134,w155,w181,w211,w215],[w87,w105,w109,w134,w155,w181,w211,w215],[w87,w109,w134,w152,w155,w181,w211,w215],[w87,w109,w134,w153,w155,w181,w211,w215],[w87,w109,w134,w155,w181,w205,w211,w215],[w87,w109,w134,w155,w181,w211,w215,w221],[w87,w109,w134,w155,w203,w211,w215],[w87,w109,w134,w171,w181,w211,w215],[w87,w109,w148,w155,w181,w211,w215],[w87,w109,w155,w173,w181,w211,w215],[w88,w109,w134,w155,w181,w211,w215],[w92,w109,w134,w155,w181,w211,w215],[0xaa0aaa0aaa0aaa0a,w109,w134,w155,w181,w211,w215],[w97,w99,w109,w134,w155,w181,w211,w215],[w97,w105,w109,w134,w155,w181,w211,w215],[w97,w109,w134,w155,w181,w205,w211,w215],[w97,w109,w134,w155,w181,w211,w215],[w99,w105,w109,w134,w155,w181,w211,w215],[w99,w109,w134,w152,w155,w181,w215],[w99,w109,w134,w155,w178,w181,w211,w215],[w99,w109,w134,w155,w181,w199,w211,w215],[w99,w109,w134,w155,w181,w203,w211,w215],[w99,w109,w134,w155,w181,w211,w215,w220],[w99,w109,w134,w155,w181,w211,w215,w221],[w99,w109,w134,w155,w181,w211,w215,w223],[w99,w109,w134,w168,w181,w211,w215],[w99,w109,w134,w171,w181,w211,w215],[w99,w109,w145,w155,w181,w211,w215],[w99,w109,w148,w155,w181,w211,w215],[w99,w109,w155,w173,w181,w211,w215],[w99,w134,w171,w181,w211,w215],[w99,w148,w155,w181,w211,w215],[w104,w109,w134,w155,w181,w211,w215],[w104,w109,w134,w155,w181,w215],[w105,w109,w134,w155,w176,w181,w211,w215],[w105,w109,w134,w155,w178,w181,w211,w215],[w105,w109,w134,w155,w181,w202,w211,w215],[w105,w109,w134,w155,w181,w203,w211,w215],[w105,w109,w134,w155,w181,w205,w211,w215],[w105,w109,w134,w155,w181,w211,w215],[w105,w109,w134,w155,w181,w211,w221],[w105,w109,w134,w155,w181,w211,w223],[w105,w109,w134,w170,w181,w211,w215],[w105,w109,w134,w171,w181,w211,w215],[w105,w109,w147,w155,w181,w211,w215],[w105,w109,w148,w155,w181,w211,w215],[w105,w109,w155,w173,w181,w211,w215],[0xaaaaaaaa0000aaaa,w109,w134,w155,w181,w211,w215],[w107,w109,w134,w155,w181,w211,w215],[0xaaaaaaaa0a0a0a0a,w109,w134,w155,w181,w211,w215],[w108,w109,w134,w155,w181,w211,w215],[w109,w111,w134,w155,w181,w211,w215],[w109,w112,w134,w155,w181,w211,w215],[w109,0xaaaaaaaaffffaaaa,w134,w155,w181,w211,w215],[w109,w113,w134,w155,w181,w211,w215],[w109,w115,w134,w155,w181,w211,w215],[w109,w119,w134,w155,w181,w211,w215],[w109,w119,w134,w155,w181,w215],[w109,w124,w134,w155,w181,w211,w215],[w109,w125,w134,w155,w181,w211],[w109,w125,w134,w155,w181,w211,w215],[w109,w126,w134,w155,w181,w211,w215],[w109,w130,w155,w181,w211,w215],[w109,w134,w149,w181,w211,w215],[w109,w134,w150,w181,w211,w215],[w109,w134,w154,w181,w211,w215]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 1168) (nx := stop_x_7) (decHints stop_P 7516 [0x55df4df90dff90df,0x4d000fe40f4c4c40,0x43df44d4e40f407c,0x3df15054d4d00e43,0x643df00e44d4d154,0x4d40933df0e40f40,0x105e40f04205e12e,0xd6dbbbb0e102e4d1,0x55000febb0e6c46,0x243dfbb143df5ebb,0x4d0b9f0853df04d0,0xdf00e40943df0441,0x1e0a33df4ebb0443,0x1f10aebb4e40e541,0x401e42e0422df0e3,0x403b0bfe4255df0e,0x29f4404d4043df1e,0x4fe450e4943df0e4,0xdf0e401522df1101,0xdfee4f0edd1e44a2,0x1df044d4d0c33df0,0xf2e031f552e040dd,0xeb4d4d55001fee4,0x31f113df04044d4d,0x40e506a2df3e4d3e,0xe6b0e30f4430f30f,0x33df0eb50df4003f,0x40ac1df044d4d0d,0x3feb50df6e140040,0x2df10e54d4d04400,0x22df1e4d06b4d139,0x40e104d00e44d4d7,0xc047c12fe44d15fe,0x50e4753df3e400e9,0xe50e60f4460f5ce4,0x33df0ea50df4003f,0x455040943df2e0f,0x3fea50df4e4041,0xdf2e5ee1df1e504d,0xe4ae57a2df2e5822,0xdf1e40bb0efe43b0,0x61df0e4a53df4953,0xfe450e4b53df0e43,0xf0e401922df11014,0xe6c201e6c1e48a2d,0xf5ebb055004febb0,0x63df0e53dfbbd53d,0x53df09af0363df01,0xf00e50263df0221f,0xe0c53df4ebb0063d,0xaebb2e0210e5211,0xf12e0a22df0e31f1,0xac1afe20d4f31f31,0xfe73df0e201b1b2e,0xdf70e20671e2f73d,0xac002fe2ac9e7083,0xdf090df8e22e75e,0xc0e2783df0ffe209,0xbe7c63df9e71b21a,0x1bfe27e71e1bde28,0x1b0e20ac0e2983df,0xc73dfb73df0e201b,0xdfe7d63df2e722,0x3b0e11e01c22df11,0xe2d2183df229e63e,0x71e1b27af2173dfb,0xe29b8b25e61e1b1e,0xe8b0e040f224c4c2,0x4b2330e7d0c0c111,0xc2ea3e26200e21e,0x3220e4c2e21e7d1e,0x2813df22473df1e2,0xf8b07202110e8b20,0xe40f2035dfac383d,0xb2173df22273df20,0xfac00e70c0c111e8,0x20eac03b3b1eac12,0xdf1808acac02202d,0x73df00e7acac1f63,0x2933df22373df200,0x1120eac05e12eac2,0xe102eac1100e704b,0x1b1ebb29d9d1b1b0,0xb4b873df4b2004fe,0xac02d2c53df23b03,0x221ac0b4f0b83df0,0xe63df00e70773df0,0x6ca73df6c973df20,0xe1b211e0a33df26c,0xe701b112024b3e71,0x12e0e22df0e1b100,0xbfe7335df0e700e7,0xf770ac02d1e703b0,0xe780e7773df0e767,0xdf1100dfe7d73df6,0x1e7ba2df0e701f22,0x6acac6e6ac634c62,0xe2012f02acac09e,0x200b33df22283df,0x2e20e4b34e702020,0x33203304e604e1b0,0x4f0772e00e302e5c,0x83dfdd007fe1b1ee,0xacac0c33dfe4fddc,0x1b332e020ed1df02,0x1b2eac0233b322e0,0x1bac0e1b008801e,0xe1b213df0707acac,0x678830da2df3eac3,0x9fe6b50dfb50df,0xac0d33df77d83df7,0x170070020fbf02ac,0x2eac07730f30f26e,0x10e8acac05e5c117,0xdf1eac06ac1492df,0xe10ac00e7acac132,0xe45df9b627c7c620,0x225e61eac5e69b9b,0x228be33df22e83df,0xb2212f322acac223,0x3b328b8b332e71e1,0x1e35e5c3324b4b22,0xc15fe29e65e1b1e6,0x700e30212f12fe2a,0xf6ce780e7a83df3e,0x7009fe6a50dfa50d,0xf2e0f33df77f83df,0xe70710288020773d,0xc6e83b2e820075c4,0x232df2e89bf1e80a,0x65e3bae8ea2df2e8,0x12f2ac2d0e3b22ae,0x1e1b8e3b2e71e1b2,0x6e45df622e2d25e6,0xf0e3b221e60e1b5e,0x1b26cf2273dfb63d,0x5e61e1b8e3b2e71e,0x4e83df4183df5e3b,0xd2d1e41eab4283df,0x973df45cf4373df2,0xf4c63df4ab4a73df,0x9e3bd63df0e4d73d,0xdf332dfababc83df,0x4f83df0b2df44d83,0x5df623b60e3b2ab4,0x3b221e60e1b5e677,0xb8f2473dfb63df0e,0x1e1b9e3b1e61e1b2,0x3df0efe73b0e75e6,0x93df7953df2e739,0xe7293df0e777f0e7,0x1432df11014fe780,0xe63b3e71b2df0e70,0x43df77493df7703f,0x71e1b769f7193df0,0xe1b1e72e90f74b2e,0xe1b1ebb01ebb5e61,0xdf4ba93df4ba009f,0xdfad53dfa4b4be93,0xd93df0793df0e53,0x3df0aa1593df01bf,0xdfa0693df00e8099,0xfa6c6cc93df6cb93,0x2e0a2e1b11e0143d,0x1b1008801e1b0a4b,0xc1b1b12e0532df0e,0xdfaa04fe63b0e601,0xa893df243dfaaf93,0x4ba1e61e1ba791df,0x7e61e1b1e62e90fa,0xaa3a3dfaa03fe63b,0x1e61e1b1e0b343df,0x65e0b1e61e1b1e0b,0x3e3bb63df0e3b41e,0xcbc48a3df4da3df4,0x3df3e3b3e49a3dfb,0xdf4991df46a3dfb6,0xdf3b3b23e4bc47a3,0x5e3baa3df3b3b8e1,0xdfbcbcba3df3bf3f,0xf4b2df44ca3df732,0xe000f00bc44ea3d,0xdfec01b1b10e05e2,0xdf0e0684df0e0574,0x4e204b4b21e0774,0x29b3df22e022e0a2,0x1e02002e28b3df1e,0xe20e0025df5e01e2,0xf1b4df00d0d10e05,0x4b4df00660e02b4d,0xb007204e200421e0,0xf70f70f0087f0e00,0xb2df1e022be06b3d,0x6dcdc055c5c0e05,0x6c4df0020050021e,0xe08c4dfec055100,0xb099be09d4df0055,0x7e092f92f0a20024,0x3fe2002eec08b2df,0x4df0e209d1b2e3c0,0x745df71e2cc4dfbc,0xdf03cce7ad4df2e7,0x2e75e3c018fe28b3,0xe406d6d2e2c03fe4,0xdf2e4ec4dfdc4df0,0x2cce4cd4df2e4965,0x5e2c016fe49b3df0,0xc7e262e23b5e22e4,0xffc4df1e21b1b2ef,0x4df91e2661e20d4d,0x94eace2fc00fe9ed,0x5df002e96efc01fe,0xe0622024b4b2e012,0xb4dffa4df00d0d11,0x1e04b4df00660e00,0x7fb004fb004480df,0x59f0e00b0078b00,0xfb3dfd70dfd70df,0xf00bb2df1e0999e,0x822024b4b0e00e0,0x574dfec01b1b11e,0x674df0e0784df0e,0xfb070f8c3df70f1e,0xfb7c3dffb00f53df,0xf0e00b00593df8b0,0x6c3df70f2e0ec06b,0xcaf5c3dfcaf0070f,0x3df4c3df0ecec1e0,0xdfec00eec3c3df91,0x3e00e800e54e0932,0x4e00d116a4df100d,0xe02e800e508802e5,0xe2705df04fe24e16,0xd207a4dfad210b0,0x2e12e0ad11024fe2,0x24b4b28e1218e2bd,0xfc3df26e10ea215e,0x225e11e2ec3df1e2,0xe10e211ae2bd1100,0x1e22d3df26e16e27,0x1b2e12214e21d3df,0x21c2e2084df9e23e,0xa3e20e4b201b1b1e,0xdc3df0e03d3df2e0,0xd3df5e25d3df0e20,0xe21e5111e010fe24,0xf17216e2428e1215,0x13d3df1081f1cd3d,0xe1720e1421e11b0e,0x5e2554e16d3df227,0x144e20e12110e021,0xdd3df14e26e1720e,0x1b0e13d3df1081f1,0xdf0e18d3df3e20e1,0xf16130f151e17d3,0x1211605df1120e13,0x11e0e6f2b12e81f1,0xc0df8e3dfec0df1e,0xdf5e3dffc0df11e,0x1821124b1998e1fc,0x1de22e181f5e11e8,0xf22e1084df110b0e,0x18e26e3df1e29e3d,0x60e91f10e5ae19e2,0xf805df10691f91f1,0x61e3df100f21df91,0xed3df103d3df0516,0xdf491f07d3df00e5,0xdfaa0dfae3dfaa0,0xdfba0df791f045aa,0x78ba0dfba0df7e3,0xe05c6f5503d3df2e,0x5aa0df0895991f52,0xe8008ba0df04e500,0xcb2df00fd3df3e04,0x21c0e1218e21b1b0,0x1720e14210d0e13e,0x9d3df181f15be29e,0xf11903df1803df11,0xb1e11e3df1e1ed3d,0x51e03301e83e5111,0x202fb4df58d3df1e,0x554540c4df012e51,0x156d3df0e5088787,0x181f1e80e5288212,0xdf1e5fd3df551155,0xf04fe2551b1e52e3,0xae7bb213c0e2a35d,0x90df090df221eb2f,0x25bf0e2ec3df0e20,0xfe72e9d4d3df9d1e,0xdf04fe47e71e9d16,0xfde46c412c0e4c55,0xc3df4c63df441eb2,0xd3df6d1e475f0e4f,0xe41e6d16fe42e6d5,0xe2aeb2f1e1b3e27,0xe91b22fc0e2075df,0xe21eb2f2e21eb2f9,0x1e1bde97e1b8e288,0xe3df22eb2f2e27e9,0x9d4d3df9d1d3df26,0xdf1e9d0cfeb2f3e7,0xe3df9ddb2df775e3,0x9e3df47eb2f1e9d7,0x46d5d3df6d2d3df4,0x3df1e6d0cfeb2f3e,0xae3df6deb2df448e,0x14b12110e5111e6d,0x4d0f8e1a9f101216,0x78117690df114511,0xdf11fb3df11f3df1,0x3df999e10d0e1ee3,0xf15561210e51e10f,0xf690df2188210ed0,0xdf10b3b3df61690d,0xf10b1f5f031df905,0x10d10e51210dee3d,0x817690df14514d0f,0xdf16b3df12f3df17,0xdf50e10e0d11fe3,0x2ed0f5d0f5895969,0x690df8690df80e51,0x154f3df511e0d5e8,0xd0e13f3df1fb2df,0x2e05e20e0c05df00,0xe1234df10e0fe0f1,0x10ea204e204b4b23,0xe0d05df00224e0ae,0x4dfc3f0e20e07e20,0xe44dfd44df0c3ff4,0x15f3df1106e24e0,0x2e05e21e51e022ae,0x23e1274df101b1b1,0xe12e06204e204b4b,0x28f3df1e29f3df23,0x1e5111e01e23e01e,0xe2d44df23a4df5e2,0x6f105e23e11ead11,0x32df1107e201fe19,0xdf04fe2adad22e1a,0x4df22e44df0e24a4,0xfe23e107f109e20a,0xe62e003fe21c1c03,0x20667e26b4df7e23,0x7fe21e12e074e204,0xe202e6b00b7f1101,0xa4df100d0d12e01,0x7204e2004205511,0x12e04e203e66e12e,0x3dddd05dddd0e00e,0xb00200405df00200,0xdfad01b1b32e00b0,0xa13dfbf3dfbe01a4,0x2e0ad1e0620024b0,0x2000e600e6b3e011,0xb0b00200a05df00,0xf1000b0e06f4df00,0x26e12a4df1042f42,0xe6b0664e0cc1df00,0xde2111e05e14e600,0xf03e05df3000b0e0,0x6b4df004a4df3a4d,0x196f110e09e2be0,0x4ead3e00e600e53e,0x6a4df10551000d00,0xe50664e050026e1,0xf04fe24e16e02e60,0x1b50e200b0e2d05d,0xe6b207a4dfad0e20,0x1006fe24e606fe20,0xdf04fe20e12e0ad1,0xfad22f44df0e2e05,0x25508fe20d207a4d,0x20e12e0ad1100bfe,0x203c0e2c35df04fe,0xf8a4df0e209d1b0e,0xdf777cfbe7229a4d,0xe32df1101bfe78f3,0x55df04fe40e11e01,0x406d6d0e402c0e4e,0xfbe4ba4dfaa4df0e,0xf3df44e9f1e4d63d,0x1f32df11019fe49,0xe262e23b5e20e11e,0x1b1e2fc0e2275df8,0x2da4dfca4df1e21b,0xdf01fe94e611fe92,0xfe25e6042df88bf3,0xe200b0e2d05df04,0x94dfb94df0e201b5,0xfbe20e6b22e61e2c,0x6fe25e68e2e91d,0xe5006e60242df55,0x13e0822024b4b0e0,0x2f3e1274df101b1b,0x63df50a2f904dfa,0xf8063f704df63f00,0xf11dc3df12e0693d,0xdfa2f1e2f0e1004d,0x204df63f00a2f304,0x3df104df2e10063f,0x50d7f113e01c1cb1,0x551ea2f201b0200e,0x5df00b0881e63f60,0xdf4ead00b06af011,0x4df07a4dfad404,0xf5a2fa04dfa2f00d,0x63f804df63f0443d,0xdf0ead12e0e63df8,0x5023f00504df0dc3,0xc13df63fb04df63f,0x63f05e505a2f063f,0xe80adad111c808,0x604df0342df0ead1,0xd101c2ead0026f00,0x1f0ff0fe0f12121b,0xff0f210c0c210e5d,0x51e04df18e0b61f0,0x314df5d1c54df151,0xdff0f1543dff0f5d,0xb1f63df0cf0f214,0xe0fe0f11014df10e,0xf414dff0ff0f1e1,0xe0bf0ff0fd13dff,0xc1e0b1f0f5d11e5d,0xdf17e0b10cf0f2e0,0x2050f0e0f0e1114,0x1e790df20144df02,0xd7d1ec7f60c7fc7f,0x5051e04df04e0b07,0x90df00b0b1b24df1,0xdfc7f790dfc14df7,0xdc7fb14dfc7f0643,0xb00a14df00073df7,0x113f11814df1e100,0xdfc7fd14dfc7fc7f,0xc7f0e0bc7fc7fe13,0xb007d7d0790df11,0x100e7d0c7f117d0e,0x94f11914df04e0b1,0xc3e20aa001e4c001,0xacac20f90df204c4,0x3b3b29e120e0200,0x2e28e10ea204e2,0xe6c00bd00bd0022,0x1b1b0bbbb200bb20,0xdf5d5e1014df10e0,0xb00163dffb05d624,0x793df8b0fb524dff,0xd4e10b0e0424df00,0xf124df005d324df5,0xf024df0e10e0224d,0xf2e011f14dff13d,0xeb1f00dc1df005,0x66032f32f2006b2,0xdf1e1814df2e10e,0xffb0480dfe24df48,0xfbd24dffb00a53d,0xe0c24df00093df8b,0x4ee0f1e099de10b0,0xbb200e6c1e0bd00,0xb11e01b1b0bbbb20,0xe4c5e1014df101b1,0xfa04c4c20040f200,0xb0e0734df0e0893d,0xf005d134df5d4e10,0xe0680df034df680d,0xaa023dff24df2e13,0x50f005006000b3e0,0x6b20b1fb1f4b1e0,0xe10e066032f32f20,0xe4c1e0814df00663,0xfa04c4c20040f200,0xb0e0834df0e0193d,0x4b23300994e08e10,0xba001f8b8b3ea1e,0x7d1e0c2ea1e4c1ea,0x40f4c4c3ea37ea1e,0x1140f40f934df2e,0xd7d2111e7d021e8b,0xc001ea200e3b1e07,0x3b3b2066000b00d,0xf01e4c1e0ee11ea,0xf4e022e13e8b01e4,0x600e60f005500e60,0xdf005005000b1e06,0x1114df1055100e04,0xdfbe0914df00550e,0xa20024b0123dfa34,0xb21e04e16e07d7d0,0xf7e10ea204e204b4,0x7e24e11e02e1e14d,0x9e0b0e20b02e12e0,0xdf1e0b1e10d04df2,0xb3c00e102bfe2a14,0xf4c3c1e40f5e4c09,0xb01b3c3c02204a3d,0xe73c3c1214df11,0xf40f0e4c20b14df,0x34df02e3c204cac4,0xfe4c1e1ec3df0e10,0x2c00e102e3c1100e,0xe4c763df4c2c2c9b,0xc2c00e43a3df42c6,0xe2c314df2c2c0ab2,0xf90df4c14df00e40,0x373df0e4c40f90df,0xf0e1134df02e2c40,0x1100cfe4c1e1fc3d,0x4c9bfcfc0e102e2c,0x3dfafc6e4c66fc6e,0xdf0efc80efc0ea2b,0x14dffc0e90efc414,0x2e4c473df0e4c22d,0xf24df2efc226a3df,0xfafcfc3e4c3e90c2,0xcce4c62f5e4c934d,0xe8f00c99a34df5ef,0x1cf844df1cf2050f,0x11f663df11f3b03b,0xb11f544df11f606b,0xb067d2a3df7d203,0x7b3df05066244df0,0x4df15051724df02,0xf1cf00b050200b1f,0x743df11f1cf944d,0x3df7d11f644df11f,0xf0b44df344df0057,0xe1d34df07b3df00b,0xf0e1e34df10d3df0,0xfa44df11f11f7f3d,0x1cf11f11f223df11,0xd7d01cf1111f011f,0x11f117d07d11f007,0xe01642df1100e7d0,0xdf5d20bd27f00e11,0x63df8d3b03b5d754,0x8d554df8d606b8d5,0xf060c1a3df0c203b,0x4df04ee0f0202ee0,0xf5d0614df0505015,0x8d0843df8d5d854d,0x673df0c8d654df,0xe0f001a1df0a54df,0x8d954df8d8d1e02e,0x5d08d5d8d8d323df,0xc00c8d008d5d01e,0x2e0e0f11000c8d2e,0x9e40f1e4c4ea00e1,0x4e1b0202e4c00e6,0xe1baa3bf00fea4e6,0xe12e01b11010fea2,0xbb200e6c02e5000,0xf12e01b1b0bbbb20,0xfb64dfd0f3e1fe3d,0xdf41f00263df50d0,0x2e0993df8041f764,0xe1464df113d3df1,0xf164dfd0f1004df,0x41f064df41f00d,0xc1c423dff54df0e1,0xb200eb1f02e55e01,0x2e066032f32f2006,0xdfd0f1e1504df0e1,0xf00b53df50d0fc64,0x93df8041f864df41,0xee3df100d0d12e02,0x60f57e01c1c999e1,0x60f60f80055060f,0xd113f3df1023e066,0xe50880e01e53e0a,0x1e1001c16e02e80,0x3bd0fa64dfd0f1e5,0x1f606b5463df53b0,0xdf8203b41f664df4,0xf0b15df00b0680a3,0xdf00dee3df10b043,0xfd64dfd0f0ad004,0x964df41f0943df5d,0xe0d12e0773df841f,0xf41f50e00d3d3df0,0x41f523df41fe64d,0xc80841f05e505d0f,0xe0d100e800d0d111,0xf00564df00f42df0,0xe0d0e00e1c104c2d,0x6b200eb1f04e5001,0x12e066032f32f200,0x6c1e0504df00661e,0x1b0bbbb200bb200e,0xe3df101b1b13e01b,0xd0f474dfd0f0e1f,0x1d0df374df1d0df0,0x4b20e83e0aa996e1,0x4dfa4ebb225ebb1e,0xc3c3df37fa74dff1,0xea1ebbaea5e6c3e1,0x284dfeeaa84df01f,0xe30f1e0de1c2ea,0xb006600e30f006b5,0xb0057f00a15df000,0xb0e08f4df000b0,0xdf0604df00661e1,0xdf00fa0df594dffa,0x5e0c80dff84dfc80,0x4b1623dfb84df0e1,0x1b1002e1c0082002,0xdf101e1592df101b,0xcd155dfcd7e0252,0x235dfcd00363df2b,0x424df00d93df30cd,0xe000f00b0e0f6f00,0xdfcd00cd694dfcd2,0xc84df0335e0cd094,0xdf0820024b0723df,0x52df00f2e000fa74,0x27e02201b1b11e04,0xec3e0a204e204b4b,0xdf1e2794df22e020,0x9e20023e00e2194,0x5c5c57e02200215e,0x2e0660dcdc800550,0xad005511464df0e1,0x294df8055894df50,0x4e80e50884e02e8,0x4e01e1c1101c116e,0x12e06204e204b4b2,0xdf1e2994df20ad4e,0xe09e26e10e022394,0x5505c5c54e03e26,0xf0052e0630dcdc80,0x174df00550e0564d,0xdf50c04df001e500,0x2e8494df8055a94,0x556e04e80e50884e,0x1b1b1e01e1c0101c,0xdf00e1b1ebb5e6c0,0xdf098f0235df0524,0xdc0764df02217c3,0xebb4e6c0704df0dc,0xe0210e1b211e01b6,0x2df0e9d100efebb1,0x9d71f9d9d12e055,0xe1b1ebb5e6c01b1b,0xc085f0e35df03c00,0xf00e70964df02213,0xb1b1ebb5e6c0804d,0xdf0194df0034df01,0x10e1b218b3df04a1,0xf0374df04d3df9d2,0xbb8f3df054f0394d,0x652df0e9d100efe,0x1ebbabab000e712e,0x93df6ca93df5e6c0,0x8f0155df0624df0e,0x4df04b4b18c3df05,0xc0904df05c05c0b6,0x873df4e6c0bb4e6,0xfe6c1e04b2e6d11e,0x2e0752df0e6d100e,0xcabab06d38f6d6d1,0xdf5e6c031f6c31f6,0xdf02c0f93df6cb93,0xdf04412c047f0065,0xbb4a04df00e40d64,0xdf6c973df5e6c0bb,0x794df0134df0a73,0xe6d419b3df05a1df,0x474df05d3df6d41,0xc9f3df082f0994df,0x852df0e6d100efe6,0xb3ebb3e1b01e42e0,0xdfbb0b3df6ebb0e1,0xfc84dffc024df1b3,0xc4c3df95fbaf475d,0xe8e64dff54df0e2f,0x4ebb8b04df104df1,0xf24df7a3df5ebb1b,0x3e91e1b0e23a1df2,0xe1ba84df2e1b3ebb,0xe1bbebb1b1bbbbb4,0x2df88b84df952df2,0xbbbb2e6c80e9885c,0xaf094df224df1b1b,0xf9d4d3df9d5c3dfa,0x4dfd3f294df064d,0xb52df2e9d0efebb2,0x2df55f494dff84df,0x31f6c9d46f1e9d6c,0xdf324dfc93df3e6c,0xf6d6c3df541df694,0x894df164df6d5d3d,0x6d0efe6c304dfd2f,0x94df594dfc52df2e,0x35f1e6d7c2df84fa,0xe4b12e510ead16d,0xb924df611e28821,0x10b139f2afc15df1,0xdf21ad10e510d122,0xa4df22a43df22aa4,0x4df12121b73df228,0xf221e12adad12127,0xf24b22823df2ca4d,0xe514b1ead12a2fa2,0x82122a121aa28280,0x52df2ead1a4dfad8,0xe1c16a4df11551d,0xb4b2ad22274dfad1,0x5a4dfa24dfa22a24,0xc1c264df2c3dfd8f,0xf22ba4df22404df1,0x3df229a4df22b43d,0xdf26a1df2234dfc7,0xf2da4df0e21c20a4,0xed4f24b24b22923d,0x1c2a4df1e1c2a2a0,0x500edd1e08c2df1c,0xb001b300edd00e4f,0xad1df00815df000,0xfbe00d331e00b0b0,0x20024b0a23df7b4d,0x3df00660e00d1e06,0x1e0bc2df2e011031,0xf30f6006b500e30f,0xd15df000b0066030,0x9f4df0e020050f00,0xf11ab4dfae10b0e0,0x600e6b0664e1dc1d,0x5e011cc2df2e104e,0xdf0042b004bb0df,0xc24df00730074d,0x1f3df3300b0e0a6f,0x4e0620024b099de0,0x66001a9f110dc2df,0x7204e200421e0200,0x3df0e0c5f0e00b00,0x420e02f3df3300c,0x2df3e07e29e0720e,0xe020e020e02110ec,0xf60055060f60f51,0x4e0d3e066060f6,0x6e13f3df10551002,0x2e600e50664e01e5,0xf4eb1f1e504e16e0,0x125df00b06679e32,0x1e204e0d00b050f0,0x1e12e07207204204,0x1100afe32f0e22e6,0x1e6cc2df0e6000d,0x1e12e074e20420e5,0x23fe2ef3df2df3df,0x3df0e201e52df110,0x45046b0e501e2a0,0xdf00b0e00b066076,0x4f3df0f3df55564,0x76045040e6bff3df,0x2006d3df552e0660,0x8e608e6b03e6200,0x2e6cc2df0f52df55,0x60e7bb1e703b4e70,0xf0e7eaf770d24df0,0x2efe701f0e7864d,0xd2df0e701062df11,0xbb1e703b4e701e70,0xe789f7703c060e7,0xf00fe71b0e7964df,0x19fe7374df777a1d,0x2df0e701162df110,0xb1e406b2e401e71d,0xe24df4393df1e403,0xe4c64df0e4c8f0e4,0x262df1102cfe45d0,0xe401e43d2df0e401,0x3df1e403b1e406b2,0xdf0e4a4f4402c449,0xd73dfde4ab0e4d64,0x4474df448a1df1e4,0xe401362df11017fe,0xe63b5e91e44d2df0,0xfc9fa3df946eb1f3,0xe9e64df0e9a8f0e9,0xf03fe94e615fe980,0xbf2e6462df887b4d,0x3b3b46b1e501e6b,0x2e603b276602e6b,0xb0181df0225df00b,0x45046b020ae0d00,0x7e603e0d2e066076,0xd1108e608e6b0,0xb1e501e67d2df0e6,0x276602e6b03b3b46,0x74df04e0b02e603b,0x6e6b1ce3df10e510,0x67601e6bcb4df6b4,0xe102e0b01e6bb4df,0x1108e608e6b07e62,0xa03b4ea00e104e0b,0xb02e603b1ea06b1e,0xb04e1b0ea99faa00,0xe1baa9a1dfdea6e6,0x1b11006fea7e6002,0xb3b46b1e500e12e0,0xe603b276602e6b03,0x2050f0125df00b02,0xbe3df10e51174df0,0x66076045046e6b1,0xe100aa1df0db4df0,0x1108e608e6b07e62,0x6ee20e11e01662df,0xe22e1b223c1df1e2,0xe26b2e23b222e6b1,0x7c1df0e20b3e23b2,0xe65e1bd94df1b1e2,0xe21e6ee2eb4df227,0xf3e205e61e1b2e63,0xb2e2975df5e2a75d,0xb5e207e6b4e202e0,0xe250e2e94df04e0,0x2e65e0b006fe2ae6,0x6e2be6b3ead03fe2,0xfad1e28c1df2210b,0x6fe2be64ead7a4d,0x21e5020607e61ead,0x2e12e07207204204,0xe260221e4b0e2002,0x1df0825df00b0881,0x291e204e0d00b09d,0x25522e5024b229,0xd11028823e8082,0xd08d2df00fb4df0,0x224c1df1e26ee22e,0xe26b2e23b6e22e1b,0x1e23b0e20b3e23b2,0x227e65e1b1c4df1b,0x1b6e21e6ee22c4df,0xc4df1e23eec7e61e,0x2bc4df22c43df22d,0x74dfec1e0be73df2,0x264f21b4df22eec5,0xbaa1e2aa221e4b0e,0x4df6c4df3c4df8e0,0xc3df9c3df518f59c,0x22b23df2fc4df22b,0x24b24b2eec220e0b,0x2aa22aa0b0b24b4b,0xec9d2dfae0b2a2a2,0xececf7f0eec8c4df,0xec4df0e2ec2574df,0x22cc4df22d43df22,0xf22b4df1e0bf73df,0xe0ba22a24b4b2293,0xb01dfac4df4c4df1,0x3df20d4df22ac3df,0x4b4b24b20e0b22c2,0x2df2e0b2a2a0b0b2,0xc0e25c1df01fe2ad,0xeec0e20b03fe23ee,0x4df0e251e20b0b21,0xf1eec0efe250e22d,0xf0af8d4df4d4df0a,0x6d4dfeccd2dfbd2d,0xe274f24b4df1eec,0xdf22e43df22cd4df,0xdf1e0b083df22ad4,0x4df4b22780df2774,0xd4df2a833df24bdd,0xc4df1e0b963dfa2b,0x4b3df780df780df5,0xb22d23df2ed4df22,0x4b780df780df20e0,0x1e0b2a2a0b0b24b,0x72042040e2050206,0x214b4df1e12e0720,0x3b3b44b0e2074f0,0x203b272606b2423b,0x16c4df04e0b0667a,0x9291e215b3df1505,0xb4b204b1120e0b22,0x11a0b0b24b4b0224,0xf08e0b020aa22a02,0xf125f1780df19d4d,0x226c1df01fe2780d,0x7e28b4df3e2d84df,0x203b1e206b1e203b,0x4df22062200b061e,0xe200b0b1e250e27c,0x1272df1100efe250,0xf183df8e3b0e11e0,0x974df4ba1df4334d,0xf44e3df4ab4e84df,0x3b44cf3df0e49b4d,0x1df4fd4df183df2e,0xf8e3b2e41e90f47e,0x4df372dfabab3e4d,0x445e4dfdd2df444e,0xf43dfaa355dfaaab,0xa5a0df6aa135dfaa,0x4ba7e61e1bada1df,0x5e61e1bde62e90fa,0xaa053dfaa455dfaa,0x1e1ba06faac0e63b,0xbde62e90fa4ba7e6,0xbaa555dfa55e61e1,0xdfa434df0e63b666,0xb9e6b7e61e1ba1b1,0x5e6de1]) stop_cfg (stop_l_7) stop_n_7 rfl (by decide +kernel)
def stop_d_8_2 : List (List Nat) := [[w109,w134,w155,0xfaaafaaafaaafaaa,w181,w211,w215],[w109,w134,w155,w167,w181,w211,w215],[w109,w134,w155,0xfafafafaaaaaaaaa,w181,w211,w215],[w109,w134,w155,0xff00000000000000,w181,w205,w211,w215],[w109,w134,w155,w176,w181,w211,w215,w221],[w109,w134,w155,w177,w181,w211,w215],[w109,w134,w155,w178,w181,w205,w211,w215],[w109,w134,w155,w178,w203,w211,w215],[w109,w134,w155,w179,w211,w215],[w109,w134,w155,w181,w183,w211,w215],[w109,w134,w155,w181,w184,w211,w215],[w109,w134,w155,w181,w185,w211,w215],[w109,w134,w155,w181,w186,w211,w215],[w109,w134,w155,w181,w188,w211,w215],[w109,w134,w155,w181,w191,w211,w215],[w109,w134,w155,w181,w193,w211,w215],[w109,w134,w155,w181,w194,w211,w215],[w109,w134,w155,w181,w195,w211,w215],[w109,w134,w155,w181,0xffa0ffa0ffa0ffa0,w211,w215],[w109,w134,w155,w181,w197,w203,w211,w215],[w109,w134,w155,w181,w197,w211,w215],[w109,w134,w155,w181,0xffaaaaaaffaaaaaa,w211,w215],[w109,w134,w155,w181,w199,w211,w215],[w109,w134,w155,w181,w201,w203,w211,w215],[w109,w134,w155,w181,w201,w211,w215],[w109,w134,w155,w181,0xffaaffaaaaaaaaaa,w211,w215],[w109,w134,w155,w181,w202,w211,w215],[w109,w134,w155,w181,w203,w205,w211,w215],[w109,w134,w155,w181,w203,w211,w215],[w109,w134,w155,w181,w203,w211,w215,w223],[w109,w134,w155,w181,w204,w211,w215],[w109,w134,w155,w181,0xfff0fff0ff00ff00,w211,w215],[w109,w134,w155,w181,w205,w211,w223],[w109,w134,w155,w181,w207,w211,w215],[w109,w134,w155,w181,w207,w215],[w109,w134,w155,w181,w208,w211,w215],[w109,w134,w155,w181,w208,w215],[w109,w134,w155,w181,w209,w211,w215],[w109,w134,w155,w181,w210,w211,w215],[w109,w134,w155,w181,w211,0xffffaaaaaaaaaaaa,w215],[w109,w134,w155,w181,w211,w213,w215],[w109,w134,w155,w181,w211,w218],[w109,w134,w155,w183,w211,w215],[w109,w134,w171,w176,w181,w211,w215],[w109,w134,w171,w178,w181,w211,w215],[w109,w134,w171,w181,w203,w211,w215],[w109,w134,w171,w181,w205,w211,w215],[w109,w134,w171,w181,w211,w215,w221],[w109,w134,w171,w181,w211,w215,w223],[w109,w148,w155,w176,w181,w211,w215],[w109,w148,w155,w178,w181,w211,w215],[w109,w148,w155,w181,w203,w211,w215],[w109,w148,w155,w181,w205,w211,w215],[w109,w148,w155,w181,w211,w215,w221],[w109,w148,w155,w181,w211,w215,w223],[w109,w152,w173,w181,w211,w215],[w109,w155,w173,w176,w181,w211,w215],[w109,w155,w173,w178,w181,w211,w215],[w109,w155,w173,w181,w203,w211,w215],[w109,w155,w173,w181,w205,w211,w215]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_2 : LevelN true stop_T 8 stop_d_8_2 := levelStep_fast (nl := 1168) (nx := stop_x_7) (decHints stop_P 2852 [0x2e1b02e0b01e6be2,0x26b0e23b1e208e60,0xe0b09e66e23b01fe,0x65e0b04e604e1b04,0x23e1b3e21e6be22e,0xb0e23b6e2575df5e,0xb201fe1b3b01fe26,0x3b3b1e29e1df0e20,0xe61e1b5e60e1b1e2,0xdc2e1b2e01e6be27,0x3b01fe26b0e23bee,0xae1df2200b007ee2,0x1b1104e604e1b0e2,0x4e5088be00e12e0,0x11692df10cc008e8,0xbe04e13e01e500cc,0x2e506e804e5088,0x713df002002000b,0xb03df1e00b2e011,0x5d5f655dfd5f12e5,0x5f435dfd5f1153df,0x121724df1483df3d,0x4df1fd33121bd1df,0xfd5f31e1cccc11b7,0x5d5fe23dfd5fd65d,0x6e9cd5fd5f213b15,0xe86e3236121630e5,0xc5f1df11e50ecc30,0x531472df8ecc0b1c,0x6de0cc0e15f4df11,0xe5000b00be64e506,0x92df1055100cc001,0xf11e01e50e0cc116,0xd0df04e12e0572d,0x77b076a0df042b04,0xe11e0b0d1df0e0b0,0xa0df92b96a0df2b5,0xd0df115e2b6a0df6,0x2b2b61e7b00e2b00,0x1e7b06a0df117b06,0x3f2df3e0b7d1df0b,0xb2be6f2b117f4df0,0x55df6b50e1005052,0xb0e6535df660e6b7,0x6ad3df55c74df1e0,0x1e57e0b9e69e6b7e,0xdf600e6b855df6b0,0x5df0634df00e6635,0xf0cb3df07b1df092,0xf3302050f020144d,0x6fe6b3e61e0bd3d,0xf31e50f4df009fe6,0xe52f4df04e60082d,0xf2ecb8e60002df31,0xdf8baa3a38b63ea0,0x61e1baa99f323b34,0x8fecb675dfcbcb3e,0xb6ecb5e60ecb2e60,0x6b19e65e1b3e66e1,0x735df610e6b955df,0x3dffd3a25df310e6,0x181df121c34df1db,0xe1cccc11e74df121,0xc07fe602fe6b3e61,0xbe64ecc12e613ec,0x5e90dfa55dfe90df,0xf835dfc0f0253df,0x154df2e0583df8c,0x4df2e1020f51df02,0x5dfc0f5af3df11bf,0xc0fc0ff23dfc0fe6,0xe53b0553b2b21e2b,0x61e7b00c0f55c0f2,0xf88c0f3e8208822b,0x2b1100e501b060c0,0x6e2df2b2bcf4df0e,0x6f1df00b10e510b0,0x7c0e9b222e42f0cc,0x22acac223228b63e,0x9b9b3e61e1b0e9b3,0x9b2e608fe9b775df,0x61e30e26e9b5e60e,0x5df0cf19e65e1b1e,0x53f1353df9c0cfb5,0x31683df353f935df,0x4df1ebd1210e81f3,0x5df53f31e11ebdf7,0x53f53f033df53ff6,0xf0cf213b129c9c33,0x62e319c0cf2e9c0c,0xbd1353f2e3236121,0x1772df0ebd33233e,0xf4df1bd49f1181f3,0x5df16e1df15151e,0xf22c55df21bd0e11,0x3df22a35df22453d,0xbd1210b122122178,0x221e11ebd084df1e,0xb3322133df2075df,0x1124b4b213b122b2,0x612162e30e2b9c9c,0x313ebd1e2322e322,0x1505df14ebd12b2b,0x1805df19d1df1515,0xfd55dfcb0df0bd0e,0x60df0553df2bcb0d,0x3df7b960dfb35df9,0xeb3df00b25df0088,0xdf1e10200b0200b0,0x960df2b128f115b4,0xf233df960df175df,0x2b21e2b960df960d,0xb0df112b3b022b3b,0xb22b61e7b00e2b0c,0x7b0960df117b2062,0x1102050d05df061e,0x2df2b2bb05df0e2b,0x1df15051ef4df07e,0x11b3f1150f68f106,0x53df22e55df20b3f,0x983df22c35df226,0x200b0200b020020,0x2065f006b4df0202,0x3322333df2275df2,0x9c3323b0223b3200,0x632261e300e2b9c,0xf00e302200322e32,0x5df0ce2df0e06f4d,0xa05df039f3505300,0xfe202b3050f05050,0x4e1b02e603e1b41,0x59e002fe2de08e6,0xdf24e02200222e02,0x35df22753df22f55,0x201b2e0a83df22d,0xdf221e0220220205,0x2003322433df2375,0xb9c9c3323b0223b3,0xa320632261e30024,0xe00f01b003202a32,0x972df0e00f30bd00,0xe2de2df0e07f4df0,0x31df05050215df00,0x200f34f00f00f306,0x1fe22e00f05e0bae,0x4e00f0ee2dfde0b2,0xf30205220715df0,0x2bcd065dfcd000f0,0x3cde35dfcd0853df,0x1df00734df0b83df,0xf330202e00f008b,0xdfcd475dfcd31e00,0x233b3200330cd533,0x61e300e2b2e9c3b0,0xfbd1e7b2e3206323,0xe08f4df02e00f0f6,0x5df04e00f0fe2df0,0xf00f306af0505091,0xe00b0000fe2de000,0x5000f2df3e0c5f1,0x20e01e21100e2b33,0x62e0720720420420,0xe20022e10205020,0x224b4b21e2b22929,0xb200e2b04b1123b0,0x20211a20aa2260e7,0xf050125df060e7b,0xb2be15df0e2b1105,0x5051215df09e2df2,0xbae20e102214cf1,0xe20e1ab4df1e105e,0x221315df0ce0b1ef,0x2050e2d15df2215,0xf042b04bb0df00e1,0x834df073074d0d,0xf330205020600dbf,0x2b9bb0df31e0cd3d,0x3b0233b320033039,0x32361e300e2b2e9c,0xa6f50f1e7b2e3206,0x2df0e09f4df00e30,0xf5f35053415df01f,0x2b30205050d15df0,0x24b0055c099ee0,0xf9e07b7b032006dc,0x200215df002f2d,0x1df00f0551002005,0xbbe2002e00f2e0f2,0x5e0b020b2bfe20b0,0x15df04e00f03f2df,0xf00f30205220d,0x2b03321e0db4dfbe,0x1e303f2dfde7b4e,0x25df0e050e0e15df,0x2e302005002001,0xb63e01f0ef80dfaa,0x1f323d54df8ba338,0x1e1b284df1b201f0,0x1f875df01f01f3e6,0x5e1b1e65e1b1dfe0,0xf2e064edc09a0be6,0xa3302dcdc020e54d,0xb02e603e1b23fedc,0xe5165df508e604e1,0xdf2e00e6f35df600,0x3e5fd3df4e500564,0x5000b01fe8de51e6,0x5dfee5cc5b72df4e,0xb0e6045df660e526,0xdf522e5074df51e0,0xe63e50e3df2e5384,0x4fe0b07fe806fe51,0xe6b365df6b03fe50,0xf1e0b0e6145df660,0x6b7e6cc3df55f64d,0xdf512e68e0b9e69e,0xe6245df610e5465,0x10d1ab3df1525df1,0xf1e51484df125512,0x806fe51e63e51e3d,0x5002df1e510b07fe,0x2e5c72df2e5fe4df,0x65df6b02fe5be2df,0xf0e6345df660e6b5,0xdf4b1df625df534d,0x61e3df55364dfbb3,0x55ee4df9e69e6b7e,0x1e6ae2df2e6ff1df,0x45df20522665df20,0x2550201b2e06224,0x2fe53e61e021021,0x202df1e500b05fe8,0xf5003fe5d72df2e5,0xe6545df600e5765d,0x255020174df2e00,0xe51e63e52e3df1e5,0xcc1e501b05fe802f,0xe205fe5e72df1e50,0x16fe28e80e23e5e,0x5a92df1e200b5511,0x800e5865df5006fe,0xdf1e52e00e8645df,0xfe53e81e022e5ea4,0x2209fe5cc09fe802,0x745df226b22965df,0x6252684df1e0b622,0x2e66e0b9e69e6b7e,0xdf660e6ba65df6b5,0x925df244df0e6845,0x5984dfcb3df271df,0x9e69e6b7e63e3df5,0x5e6102df553f4df,0xc01b1be4fe4f1edd,0xd2e0202e1df023c3,0xe3c01efedd1e02e9,0x13df07073c3c0eb1,0x2df4e3c0e1b3c1b4,0xdf0e30f700e9d09f,0x23c3c066b50dfb50,0xf0700700202d1df0,0xf1e15e3df0e1f84d,0x1b3c3c077020fe30,0xc0cb3c1792df11b0,0xe73c3c182df1e3,0xf4e203c8e20e103c,0x29b26fe72e2194d,0x382dfe70dfe70df,0xbe71b0e7d35df3e7,0x50dfa50df0e60f70,0xcf020964df2e066a,0x7e3df9d72e9d020a,0xdf03c01efe60f1e0,0x9d10af1df03c0645,0xf35df00482df0e,0xe71e1b0771af2df,0xe73e2394dfbe21b0,0xc1e01682df11028f,0xdf1e10d03df1e203,0x4dfde701b1e21445,0x782df88032fe749,0xe7f35df77cb3e73c,0xdf7701b2e7545df2,0xc83df1edd00eab0,0x2e0404e1df042c2c,0x2c01cfedd1e02e6d,0x3df04042c2c06d1e,0x203df3e2c3e6d51,0xe30f406b6b40e6d,0xd1df042c2c0d83df,0x1594df0400400404,0xefe30f1e18e3df0e,0x2c2c0ab2c2c04401,0x1e2c0cb2c2c892df,0x2c00e42c2c882df,0x94df4e402c8e40e1,0xcbfcbf049b29fe47,0xe4f55df3e40a82df,0xf0e60f4055ce4ab0,0xf040d64df2e0f83d,0xe3df6d42e6d0408c,0xf02c01efe60f1e0a,0xe6d10abf02c0865d,0xf00165df00b82df0,0xab043e6d0441303d,0x1102cfe4994dfbe4,0xf1e402c1e01d82df,0xb2e4665df2e4f03d,0x30fe4a94dfde40a,0x4cb3e42c0e82df55,0xe4765df2e4165df4,0xe6575df66440ab2,0xfa934dfaa3df2e3b,0x1e1ba84df1ba0c1d,0xb2e6875df663b3e6,0xe61e1b9e3b1e60e1,0xa3df2edd1b1edd37,0x3efc5e1df320efcb,0xbf3df887b4df1e1b,0x5e1b1efc3e1b8edd,0x1b02fedd1b1bdddd,0xdf30e80efc1bfc1e,0x3df3efc2e1b3613,0xf2e30f62e30f1e85,0x5d1df7b20efcca3d,0xb84df0efc9fcfc99,0x30f4e67e30f3e988,0xe30f662e30f5e60e,0x92df7b0e83efc04f,0xcf82df2efc6fc7b9,0xfcbe21e6fc1e6fcf,0xe260e23b4ea04fe2,0x91e329b0afe91ea0,0x5bbe980e9375df4e,0x34dfea3df2e5b62e,0x22e8e64df897bf9a,0x60f4e83e5b3e92e8,0x2e8fc0cfe5b9e60e,0x2e8092df2e8ef1df,0xae8603df]) stop_cfg (stop_l_7) stop_n_7 rfl (by decide +kernel)
def stop_d_8 : List (List Nat) := (stop_d_8_0 ++ (stop_d_8_1 ++ stop_d_8_2))
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append stop_l_8_0 (LevelN_append stop_l_8_1 stop_l_8_2))
def stop_x_8 := toC16 stop_d_8
set_option maxHeartbeats 0 in
theorem stop_n_8 : 360 = stop_d_8.length := by decide +kernel
def stop_d_9 : List (List Nat) := [[w1,w109,w134,w155,w181,w211,w215],[w3,w109,w134,w155,w181,w211,w215],[w4,w109,w134,w155,w181,w211,w215],[w5,w109,w134,w155,w181,w211,w215],[w14,w109,w134,w155,w181,w211,w215],[w17,w109,w134,w155,w181,w211,w215],[w22,w109,w134,w155,w181,w211,w215],[w25,w109,w134,w155,w181,w211,w215],[w30,w109,w155,w181,w211,w215],[w34,w109,w155,w181,w211,w215],[w41,w109,w134,w155,w181,w211,w215],[w41,w109,w134,w181,w211,w215],[w56,w109,w134,w155,w181,w211,w215],[w62,w109,w134,w155,w181,w211,w215],[w64,w109,w134,w155,w181,w211,w215],[w80,w109,w134,w155,w181,w211,w215],[w87,w109,w134,w155,w181,w211,w215],[w99,w109,w134,w155,w181,w211,w215],[w105,w109,w134,w155,w181,w211,w215],[w109,w134,0xf000f000f000f000,w155,w181,w211,w215],[w109,w134,w152,w155,w181,w211,w215],[w109,w134,w153,w155,w181,w211,w215],[w109,w134,w155,w176,w181,w211,w215],[w109,w134,w155,w178,w181,w211,w215],[w109,w134,w155,w181,w203,w211,w215],[w109,w134,w155,w181,w205,w211,w215],[w109,w134,w155,w181,w211,w215,w221],[w109,w134,w155,w181,w211,w215,w223],[w109,w134,w171,w181,w211,w215],[w109,w148,w155,w181,w211,w215],[w109,w155,w173,w181,w211,w215]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := levelStep_fast (nl := 360) (nx := stop_x_8) (decHints stop_P 2105 [0xe63b3b1e6cf1df66,0x2df2e63b2e62d2d1,0x6142df022df1e661,0xed1b1e6f12df0b1e,0xb50e6b7fa32df1e6,0xe652f660e6ba1f6,0x561ff4fc2f03fd2f,0xe6b4e6d3f2e6e2f5,0xf2e6f2f55e3f9e69,0x2df0e6802df4e6f1,0x2e61e2d2e3b1e660,0x3b7e1b0b0e6122df,0xbad1fa73f63e2d3e,0xe3b36f3b3b3e61e1,0x61e1b3e63e3b1e6e,0x6502df0e6902df8e,0xd1b2e0b4e65e6b0e,0xe6932df832df1e6e,0x2f660e6ba3f6b50,0x614f5515f1e0b0e6,0x5e67e0b9e69e6b7e,0xe6402df0e6a02df,0xb0e6222df5e65e6b,0xe6b65f6b51eed660,0xf74f64f0e628f660,0xe61eed93fed82f13,0xf2e61eed9e69e6b7,0x7c7c0e0b61b2e654,0xf7c9b9b3b9b6af9b,0xb4cf9b626f2d7cc6,0xdf68cfacf9b9b3b9,0x5f332dff5fd6f512,0x2dfa21df1ebd83f5,0x1f6f21df04f76f52,0xdf9b7c722df2bf65,0xf7c34f71f7c9b631,0x6f0b0b46f38f7c78,0xbd56f0b35f0bf5fd,0xc2f031df24ff7fbd,0xb94f9b43f9b9b25f,0xbbdbd7c0b7c9b0b9,0x8f9b0b9b7c9b7c9,0x9b86f9bbd9b48f9b,0xb05fbdbd0b9bd1f,0x13fbdbcfd7f0ba9f,0x1df0e6c02df0e6bd,0x1e61e2d2e3b1e61e,0xe2d2e3b2e68e1b3b,0x3e61e1ba08fa0b63,0x3b2e6ee3bf8f3b3b,0xf83f84f7e61e1b6e,0xf72fb01dff02dffc,0x22febeb0e1df541d,0x1b1eeb1b1bebeb1e,0x41dfb4f8af0e0b2e,0x322dfa41df6c1f6d,0x37feb22f98f22feb,0xbbaf1beb4afeb1b,0xeed3afed0b05f49f,0xb1baaff2ff6f88f1,0x22febeb27feb85fe,0xfeb22feb1eed0beb,0xeb2e1b0b1beb1b22,0xeded0e1b0b0beb1b,0xf1bf0bf41dfecf0b,0xd9f1eedc41dfed6b,0x2ff3f212df57f04f,0xfcb6b6bfd1df96f6,0x51df6bcbcb3bcb5a,0x3bcbe8fcb662d6bf,0x412df6061df6cbcb,0x29f1eccb4fb9f0e6,0x1dfcb6b0e0bc12df,0xb17fcb658f6bcbb6,0xf59f361df0b47f6c,0x5fcccc2af95f0bd7,0x607ff1f66d8f39fa,0xcb0bcbf9fcbdafcb,0x1e6bcbcccc6b0b6b,0x6cbcccc60b66cb66,0xbf1bfccccb5f0b1e,0x7f77f60b0e60b0b6,0x12df3b3bcc54f666,0x71df271df05fe3b3,0xb19fa6f94fb71df6,0x571df66eafc5f1b1,0xf27f1b1b89f8e3b6,0x1b66c71dff9f669c,0x1dfc8f05fe2d0e3b,0x1f99fa4f71f79f18,0xaf6b6bb6fa8f31f3,0x31f31f481df9e2df,0xf58f6b6b581df37f,0xe2d9e3b31f6b6b97,0x1b0b0e6422df2e61,0x62d2d0e3b222e68e,0xe1b238f2dcf3e3b6,0xf0e3b75f3b3b4e61,0x663b3b66ce3b271d,0x61e1b2e67e1b3b3b,0x3b991df3b60e3b5e,0x6ccf6b8f6d81df2d,0x3b5bf3b2d0e61e1b,0xdf46f69f7afc8f2d,0x81df1b1b091dfa81,0xb2d3b2d09f6612fb,0xf3b662d3b1b1b2d3,0x7f665cfbaf1b1b6c,0x2df0b21b66791df4,0x26b0b0b23b0e0b33,0x1b4e0b60b0b23b26,0x2dfd02df0e0b2ed,0xe0b2042df61e0be,0xa1df22012df112df,0xf225a1df22a4f226,0x3bf0b35f2e0ba81d,0xe2f4f23a1df2ec2,0x20e0b22a6f27a1df,0xb24b4b24b24becec,0xf6e0b2a2a2a2a0b0,0xb2ec82fec4a1df95,0x26b20eb2f26b21b1,0xb1df0b2620eb2f26,0xbda1df72f2622df2,0xdfba1df2ed06fed0,0xb02df0b1df6264b1,0xfab1dfb2f7b1df22,0x6b1df22a8f2b2fb2,0x1df2b2fb2fdbfb2f,0x6fed2f7f2ca1dfb8,0xe2e2f2fa1df2eed0,0xb24b22c5f28b1df0,0x4b4b24b24b1b1b24,0xdf1eed2a22e1b2a2,0xeda5f14f5b1df1b1,0xb21e6b21eed3b1df,0x23b23b2626b23b23,0xf2822df6c1df0b26,0xdba1df20beb1df62,0x1df1b2edad9c1dfa,0xf1df5f1df1c1df0c,0x22cf1df7bf3c1df6,0x2ac1df22faf22fbf,0xdf225f2db1df09f2,0x27bf3c1df2ad2fb1,0xdf2cc1df266d3f66,0xbadad24b24b22571,0x626262624b4b6624,0xdfaafadad4c1df1e,0xd667c1df07f665c1,0x891df661e2d9e3ba,0xe1b0b0e6922df0e6,0xf64e2d0e3b222e68,0x7e61e1b234f22d1d,0xb0b5e61e1b06fe3b,0x1e0b3b3b1e0be6f0,0x1e0b3b3b1e0b2d2d,0xdf0e0b1b3e0b0bf6,0xd1df0e0b60e0b0d1,0x40f4cdd1df4c40f1,0x1df40f2d1df181df,0x1df0b7afdcf40fcd,0xfe0f5d1df2e0bbd,0xad1df6d1dfca1dfe,0xd1df4c4cdb1dfd2f,0xf1e0b4c671df4ce,0xf4c40f4ce0fe0f4,0xfe0f7d1df1e0b4c4,0x4c73f4c8d1df4ce0,0xf64fe0f9d1df5e0b,0xf1df6cbbbb0e1be0,0x981dfbb6c6c3b6c0,0xbee1dfbb1b1b2dbb,0x1be91df1bbbbb3bb,0xe1df0b3d1dff91df,0xa1df83fe7fd22df9,0xf2e1dfed06fed0b9,0xdf6e1f6be1df5e1d,0xf1df6cbbfc1dfec1,0x9fbb6c6c4f1df6c1,0xb3f1dfbb9bfbb1b9,0xf5d1df091df1bbbb,0x2eed1b3bf56fae1d,0x61fce1df6e1df06f,0xbb2f1dfbb1bfb1df,0xeed6cbb6cbbbb19f,0xb1bbb1b6cbb6cbb1,0xeded1b1b7e1df1bb,0xf3af2eedbb1bbb1b,0xeed2af15f8bf8e1d,0x2dfb1f2e6bed93f1,0xf6bb1fb1f3bb1f10,0x1df32f662d6b881d,0xcf632f32f3b32fff,0xf1df0b4d1dfe9f67,0xa1df04f45f132df9,0xe0d5e1df3e1df0b8,0x3c1dfcb1dfbb1df1,0x2dfb1f6b8c1df7bf,0xdf32f6b6f6bb1f20,0xf6d1df12f632f002,0xe1df3a1df24faf1d,0xe6abf6fa1df0d0d6,0xc9fb1f67bf3c1df0,0xb1f6bb1f6b6eaf6b,0x2f61e6bb1f0d0d6b,0x1e632f0d0d632f63,0xf1df88f0d0d7f1df,0xdfd8f39f6ef1df68,0xe62d2e3b0d66bf1,0xe3b1e61af6712df,0x2e3b4e61e1b1e0b6,0xe1b1e0b1e605fe2d,0x66e0b7e62e0b4e65,0x812df0e62d2e3b2e,0xd1df60e3b1e650f6,0xe1b7e1df1ba48fa7,0x42df5e2d2e3b4e61,0xe6532df2e6ee2de,0x7e6ae1b8e63e1b0b,0xf6912df0e62d2e3b,0xa8d1df60e3b1e668,0xd2e3b4e61e1ba86f,0xe6632df2e605fe2,0x5e61e1bde67e1b0b,0xfe4fdd842dfdde4f,0xbdd242dfdd1b481d,0xf0bc22df0e0b6cf1,0xf1df1eed3e0b931d,0x1b4c1dfe3fb12df7,0xbdd89fddf42dfdd,0xed3e0be4fe4f3b0e,0xe0bdde4fdde4f1e,0xdd2e1b3e0b1b1b3b,0xb60e0bed2e0bdd1b,0xe1b0b0be61df0e0,0x30f6b1eedb5f4e0b,0x6581df6b30f942df,0xb5cf630f342df30f,0xb831df0b032df0e0,0xe1df0e0be12df1e0,0xf1df1b1df42f42f8,0x52df30f65c1df668,0x3b0e0b30f9cf30f0,0x42f42f6b3e0b6b6b,0x630f30f661e6b30f,0xf42f42f60b63e0b6,0xf0e0b1b0e0b4e630,0xecf2e0b87f0b0b3c,0xd12df0b0b0e60b0b,0x9f22a42df2242f66,0xf0b69f22442df227,0x2e0bf5fd6f0bbd1d,0x2af1df200f2ae1df,0x71df2152df0e203f,0x23b26b4b4b24b22b,0xb24b00f00f23b26b,0x623b2622a24b4b24,0x6fd6f2a2a2a2a3b2,0xb49f00f00f0bf5fe,0x1df0b432dfe12df0,0x2b22dfa22df59f36,0xdfe22df72f20e00f,0x2df62f2623f62f22,0xf60f500f74f00f23,0xf60f697f560fb42d,0x1df791df660f542d,0xf4a1dfbcf232df9d,0x5e32df55e1df4e1d,0xeedba1dfaa1df18f,0x1df55bf1df3b1df2,0xdf60f252df60f57c,0xb560f560f560fc71,0xf65e53b56b53b56,0x63b8663b56660f66,0xf50ba12df2e86556,0xeedb4f9af0b5f32d,0x32df5d12dfc41df2,0x62e1b66567f77f57,0x6b22c42df221b50e,0x2ad1df622642df22,0xf6252ce1df2031df,0xe6b4e68c1df3e6ab,0xf55b12df02fe602f,0x6d61df2e60b2e6f6,0x50e61b2e6c32df2e,0x2df660e6bd42df6b,0xba9f432df0b0e674,0xf1df65b1df558bf0,0xc1df2e6702df2e6e,0xb02fe602fe6b3e6d,0x7f3e60b6f41df550,0xd32df2e6732df668,0x2d2d2e3b0e61b2e6,0x42dfcd1df2d891df,0xf1df9bf5a1df78f4,0x2dfdbf6b1df9d9d3,0xbac1df52f642df00,0xaf9d9d242df0efe3,0x7f02f742df342df4,0xe2d9d28f9d542df1,0x2dfdd1df5bf2e3b0,0xf1df6a1df631dfa4,0xf7b1df6d6d4f1df1,0x1fc42df202dfab1d,0xd842df0cfe3bfbfa,0xd42df942df98f6d6,0xf6db42dfb61dfa3f,0xf2e3b75f2e3b6d65,0x3f152dfed1df1a1d,0xf1b1b2f1df7a1df4,0x3bcc1df66c9f8b1d,0x3be42df3b3bf8f4e,0x1bf42dfae3b36f5e,0xfdaf66052df85f1b,0x1b66252d]) stop_cfg (stop_l_8) stop_n_8 rfl (by decide +kernel)
def stop_x_9 := toC16 stop_d_9
theorem stop_n_9 : 31 = stop_d_9.length := rfl
def stop_d_10 : List (List Nat) := [[w109,w134,w155,w181,w211,w215]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 31) (nx := stop_x_9) (decHints stop_P 66 [0x1fd2f2d3b28f3b2d,0x3fe3f61f2d74f2dd,0xded36f03ff2f54f7,0xa1f51f64f14f52fe,0x2d3bd3f3b65f3b3b,0x2d3b2d3b2d3b2d3b,0x3bf1f3b15f3b2d3b,0x1f3ba3f3bed3b02f,0x13ff4feded23f3bc,0x2fed82fe2fe1f93f,0xedc]) stop_cfg (stop_l_9) stop_n_9 rfl (by decide +kernel)
def stop_x_10 := toC16 stop_d_10
theorem stop_n_10 : 1 = stop_d_10.length := rfl
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 6100967925453094654
def wit : Circuit := ⟨[⟨.or, [0, 1]⟩, ⟨.not, [3]⟩, ⟨.and, [2, 4]⟩, ⟨.or, [5, 8]⟩, ⟨.and, [0, 4]⟩, ⟨.and, [5, 10]⟩, ⟨.and, [7, 9]⟩, ⟨.or, [11, 12]⟩, ⟨.not, [13]⟩, ⟨.and, [10, 12]⟩, ⟨.or, [14, 15]⟩, ⟨.or, [2, 6]⟩, ⟨.and, [16, 17]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 1) (p1 := 33) (p2 := 41) (p3 := 57) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_127347__k13

theorem PEqualNP.Outside.V_meta_127347__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6100967925453094654 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6100967925453094654 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127347__k13.upper, PEqualNP.Outside.V_meta_127347__k13.lower⟩
