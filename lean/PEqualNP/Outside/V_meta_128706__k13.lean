import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_128706__k13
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
abbrev BitStream := Nat × Nat × List Nat
def bsRefill (s : BitStream) : BitStream :=
  if 28 ≤ s.2.1 then s else
    match s.2.2 with
    | [] => s
    | w :: ws => (s.1 + (w <<< s.2.1), s.2.1 + 63, ws)
def bsAdv (s : BitStream) (n : Nat) : BitStream := (s.1 >>> n, s.2.1 - n, s.2.2)
def rdSt1 (words : List (List Nat)) (width : Nat) : Nat → BitStream → List Nat → List Nat × BitStream
  | 0, st, acc => (acc.reverse, st)
  | n + 1, st, acc =>
    let s := bsRefill st
    let word := get16D words (s.1 &&& ((1 <<< width) - 1))
    rdSt1 words width n (bsAdv s width) (word :: acc)
def maskWords : List Nat → Nat → List Nat
  | [], _ => []
  | a :: as, mask => if mask % 2 = 1 then a :: maskWords as (mask >>> 1) else maskWords as (mask >>> 1)
def insertWord (v : Nat) : List Nat → List Nat
  | [] => [v]
  | w :: ws => if Nat.ble v w then v :: w :: ws else w :: insertWord v ws
def mergeWords : List Nat → List Nat → List Nat
  | [], tail => tail
  | v :: vs, tail => insertWord v (mergeWords vs tail)
def rdSts (roots : List Nat) (words : List (List Nat)) (width nw : Nat) : Nat → BitStream → List (List Nat)
  | 0, _ => []
  | n + 1, st =>
    let s := bsRefill st
    let used := maskWords roots s.1
    let p := rdSt1 words width ((s.1 >>> nw) &&& 15) (bsAdv s (nw + 4)) []
    mergeWords used p.1 :: rdSts roots words width nw n p.2
def decStates (roots : List Nat) (words : List (List Nat)) (width n : Nat) (data : List Nat) : List (List Nat) :=
  rdSts roots words width roots.length n (0, 0, data)


def wBank : List (List Nat) := [[0xfffff0f0fffff0f0,0xfcfcfcfcfcfcfcfc,0xfff0fff0fff0fff0,0x8888888888888888,0xffaaffaaffaaffaa,0xfafafafafafafafa,0xaa00aa00aa00aa,0xffaa0000ffaa0000,0xaaaa0000aaaa,0xffffccccffffcccc,0xffffff00ffffff00,0xff00f000ff00f0,0xffccffccffccffcc,0xaaaa0000aaaa0000,0xf000f000f000f0,0xfa00fa00fa00fa],[0xf0f00000f0f0000,0xa0a0a0a0a0a0a0a,0xffaaff00ffaaff00,0xfffafffafffafffa,0xaaa0aaa0aaa0aaa0,0xa0a0a0a0a0a0a0a0,0xffff8888ffff8888,0xff000000ff0000,0xf0a0f0a0f0a0f0a,0x3333303033333030,0xfcfc0000fcfc,0xffffa0a0ffffa0a0,0xff00fc00ff00fc,0xf0f00000f0f0,0x5550555055505550,0xf0f0c0c0f0f0c0c],[0xfffffcfcfffffcfc,0xf0a0f0a0f0a0f0a0,0x5050505050505050,0xa8a8a8a8a8a8a8a8,0xaaaaa0a0aaaaa0a0,0xeeeeeeeeeeeeeeee,0xfffa0000fffa0000,0x3232323232323232,0xcc00cc00cc00cc,0xff50ff50ff50ff50,0xfc00fc00fc00fc,0xfffaf0f0fffaf0f0,0x3030303030303030,0xf0fcf0fcf0fcf0fc,0xfffffff0fffffff0,0x50005000500050],[0xcccc4444cccc4444,0xaaaa8888aaaa8888,0xf0f00000f0f00000,0x5500550055005500,0xfafa0000fafa0000,0x5555000055550000,0xfffcff00fffcff00,0x3333000033330000,0xfff00000fff0,0xf0faf0faf0faf0fa,0xfff00000fff00000,0xffffffffffaa0000,0xff000000ff000000,0xf0f0c0c0f0f0c0c0,0xf0f0f000f0f0f00,0xff0fff00ff0fff00],[0xcfcfcccccfcfcccc,0xcccc0000cccc,0xfafaf0f0fafaf0f0,0xffffffffff00ff00,0xc8c8c8c8c8c8c8c8,0xaafaaafaaafaaafa,0xf000f000f000f00,0xffa0ffa0ffa0ffa0,0xfffcfffcfffcfffc,0xc0c0c0c0c0c0c0c,0xccccfcfcccccfcfc,0xfcfc0000fcfc0000,0xff00f000ff00f000,0xf3f3f0f0f3f3f0f0,0xa000a000a000a,0xafafaaaaafafaaaa],[0xaa00aa00aa00aa00,0xffff00f0ffff00f0,0xffff3030ffff3030,0xff00cc00ff00cc,0xffaa0000ffaa,0xf300f000f300f0,0x4444444444444444,0xccccc0c0ccccc0c0,0xfcfcccccfcfccccc,0x5a5a5a5a5a5a5a5a,0xfffaff00fffaff00,0xfa00fa00fa00fa00,0x5500ff005500ff00,0xee00ee00ee00ee,0xf8f8f8f8f8f8f8f8,0x303000003030000],[0x303000003030,0x888800008888,0xaaaaa8a8aaaaa8a8,0xff0cff0cff0cff0c,0xffffffccffffffcc,0xf0fff0f0f0fff0f0,0xfff0ff00fff0ff00,0xa0a0aaaaa0a0aaaa,0xaa00a000aa00a0,0xaaaaaa00aaaaaa00,0x55aa55aa55aa55aa,0xafaf0000afaf0000,0xfa50fa50fa50fa50,0xffaaaaaaffaaaaaa,0xf0c0f0c0f0c0f0c,0xfc00fc00fc00fc00],[0xffff4444ffff4444,0xfffff0fcfffff0fc,0xffffa8a8ffffa8a8,0x33003000330030,0x8f8f88888f8f8888,0xaa88aa88aa88aa88,0xaaaaaaa0aaaaaaa0,0xaa000000aa,0x3332333233323332,0x555a555a555a555a,0xf0000000f0000,0xfafaaaaafafaaaaa,0xafaaafaaafaaafaa,0xff0aff0aff0aff0a,0xfff0f0f0fff0f0f0,0xc0f0c0c0c0f0c0c],[0x88888a8a88888a8a,0xff33f030ff33f030,0xfcfc5454fcfc5454,0xc0c00000c0c,0xf0f0fcfcf0f0fcfc,0xccffccccccffcccc,0xffff0c0cffff0c0c,0x7070707070707070,0xccfcccfcccfcccfc,0xa0aaaaa0a0aaaaa,0xffffffa0ffffffa0,0xff00a000ff00a0,0xffff00aaffff00aa,0xffaaffa0ffaaffa0,0x5550fff05550fff0,0xff505050ff505050],[0xfa000000fa0000,0xfffaaaaafffaaaaa,0xfafafafa00000000,0x500050005000500,0x505000005050000,0xf5a0f5a0f5a0f5a0,0xf5f0f5f0f5f0f5f0,0x5050f0f05050f0f0,0x2222222222222222,0xfef0fef0fef0fef0,0x1100110011001100,0xf0e0f0e0f0e0f0e,0x3322332233223322,0xddccddccddccddcc,0xee00ee00ee00ee00,0xffeeffeeffeeffee],[0x3300330033003300,0x300030003000300,0xf0f3c3c0f0f3c3c,0xb8b80000b8b8,0xccfc0000ccfc,0xf8f80000f8f8,0xcc00c000cc00c0,0x88ff888888ff8888,0xff008800ff0088,0xcfcfc0c0cfcfc0c0,0xff00f800ff00f8,0x3033303030333030,0x3333003033330030,0x3333333033333330,0xff33ff30ff33ff30,0xf0fc0000f0fc0000],[0xffff7070ffff7070,0xf0fc0000f0fc,0xccffccfcccffccfc,0xf0f08080f0f0808,0xf8f88888f8f88888,0xfffff8f8fffff8f8,0xa8a88888a8a88888,0xff33ff00ff33ff00,0xffff00ccffff00cc,0xfcfcf0f0fcfcf0f0,0xc0c0c0c0c0c0c0c0,0xff55a000ff55a000,0xa0aaa0a0a0aaa0a0,0xf0000000f0,0xf0f0f000f0f0f000,0xff00fff0ff00fff0],[0x5f5f00005f5f0000,0xf5a0f5a0f5a0f5a,0xaaaaa000aaaaa,0x50fffa0050fffa,0xaf000000af0000,0xfffa0050fffa0050,0xfffa5050fffa5050,0xfffafffa00000000,0xf050f050f050f050,0xaaaaaa00aaaaaa,0xaf00aa00af00aa,0xfa00aa00fa00aa,0x5550505055505050,0xa0aaa0aaa0aaa0aa,0xaa0aaa0aaa0aaa0a,0xaaafaaaaaaafaaaa],[0xafaa0000afaa0000,0xf0a0ffaaf0a0ffaa,0xfffafff0fffafff0,0xf5f5f0f0f5f5f0f0,0x55000000550000,0xaaa0aaa0aaa0aaa,0xfaaafaaafaaafaaa,0x2a2a2a2a2a2a2a2a,0xb0b0b0b0b0b0b0b0,0xf2f2f2f2f2f2f2f2,0xecececececececec,0xd0c0d0c0d0c0d0c,0x5544554455445544,0xbbaabbaabbaabbaa,0x2aa02aa02aa02aa,0xaaa8aaa8aaa8aaa8],[0x88aa88aa88aa88aa,0xf3f0f3f0f3f0f3f0,0x3333b8b83333b8b8,0xb8b8b8b8b8b8b8b8,0xf700f000f700f0,0x88aa88a888aa88a8,0xaa88aa8aaa88aa8a,0x5454545454545454,0x5555444455554444,0x5555545455555454,0xffffaaaaffffaaaa,0xff0cfc00ff0cfc,0x303fcfc0303fcfc,0xcff0cfc0cff0cfc,0x3030b8b83030b8b8,0xbbbbb8b8bbbbb8b8],[0x33333c3c33333c3c,0xaf8faa88af8faa88,0xfc000000fc,0x707000007070,0x8a8a00008a8a,0xa8a80000a8a8,0xfffc0000fffc,0xf000c000f000c,0xcf00cc00cf00cc,0xcc00cc0ccc00cc0c,0xf0300000f030000,0xf0f000c0f0f000c,0xf0f0f0c0f0f0f0c,0xfcf00cc0fcf00cc,0x3030baba3030baba,0x33f300f033f300f0],[0x7777444477774444,0x7777707077777070,0x8888f8f88888f8f8,0xf7f7f0f0f7f7f0f0,0x8888a8a88888a8a8,0x8a8a88888a8a8888,0xcfcfcfcccfcfcfcc,0xf0fff0fcf0fff0fc,0xf300f000f300f000,0xf3f3f3f0f3f3f3f0,0xfc00fcfcfc00fcfc,0xfcfffcfcfcfffcfc,0xff00fc00ff00fc00,0xff00fffcff00fffc,0xff0fcc0cff0fcc0c,0xff0fff0cff0fff0c],[0xffcfffccffcfffcc,0xfff3fff0fff3fff0,0xffff00fcffff00fc,0xffffccfcffffccfc,0xfffffffcfffffffc,0xff00ff0cff00ff0c,0xfcfc0c0cfcfc0c0c,0xf3f3c0c0f3f3c0c0,0xfcfc3030fcfc3030,0xf0f08080f0f08080,0xffffff88ffffff88,0xffffaa88ffffaa88,0xf0f05050f0f05050,0xf0f0fafaf0f0fafa,0xc0ccccc0c0ccccc,0x2222aaaa2222aaaa],[0x3030f0f03030f0f0,0x3333330033333300,0x7777000077770000,0x8888aaaa8888aaaa,0x8a8a8a8a8a8a8a8a,0xaa00aaaaaa00aaaa,0xf030f030f030f030,0xffffc0c0ffffc0c0,0xffccff00ffccff00,0xcccc0000cccc0000,0x2a2a20202a2a2020,0xffc0ffc0ffc0ffc0,0xf0f0ff00f0f0ff0,0xaaa00000aaa0,0xf0fa0000f0fa,0xffa00000ffa0],[0x5f5f5f005f5f5f00,0xa0a0a0aaa0a0a0aa,0xaaaa000aaaaa000a,0xffff000affff000a,0xffffaaa0ffffaaa0,0xa0a00000a0a,0x5555505055555050,0xfa00fa,0xaaaa00aaaaaa00aa,0xfffafffa,0xff000000ff00,0x50fafa0050fafa,0x5a005a005a005a,0x50a050a050a050a,0x5fa05fa05fa05fa,0x3732373237323732],[0xffafff00ffafff00,0xf5faf5faf5faf5fa,0x5a005a005a005a00,0xfffa0000fffa,0x5000f0005000f0,0x50f0f00050f0f0,0x5f0000005f0000,0xfaf00000faf0000,0xf500f000f500f0,0xfa00f000fa00f0,0xfafafa00fafafa,0xf0a0a0a0f0a0a0a,0xf0affaa0f0affaa,0xfaf00aa0faf00aa,0x5050fafa5050fafa,0x50fa50fa50fa50fa],[0xaaaf0000aaaf0000,0x5f0a5f0a5f0a5f0a,0x88c888c888c888c8,0xaaa0a0a0aaa0a0a0,0xaaa0aaaaaaa0aaaa,0xaaa0fff0aaa0fff0,0xaafa0000aafa0000,0xaafa00f0aafa00f0,0xccc8ccc8ccc8ccc8,0xf0f5f0f0f0f5f0f0,0xf0fa0000f0fa0000,0xf0fa00aaf0fa00aa,0xf0faf0f0f0faf0f0,0xf0fafafaf0fafafa,0xff0a0a0aff0a0a0a,0xff0affaaff0affaa],[0xff500000ff500000,0xffa00000ffa00000,0xffa0a0a0ffa0a0a0,0xffa0ffaaffa0ffaa,0xffaf0000ffaf0000,0xffafaaaaffafaaaa,0xffafffaaffafffaa,0xfffafafafffafafa,0xfffaffaafffaffaa,0xff0aff00ff0aff00,0xaa000000aa0000,0xa0a00000a0a0000,0xf500f500f500f500,0xfff00000fff0000,0xf5f50000f5f50000,0xfaf0faf0faf0faf0],[0xff0f0000ff0f0000,0xff550000ff550000,0xff55ff00ff55ff00,0xf000f000f000f000]]
def xRoots6 : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffff00000000]

def n0_T : Nat := 0x6666666666666666
def n0_R : List Nat := [0,1]
def n0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2)]
theorem n0_B : baseOK n0_T n0_R n0_E = true := by decide +kernel
def n0_Z : List SliceD := []
theorem n0_Z_ok : ∀ s ∈ n0_Z, SliceProp true n0_R n0_T s := by simp [n0_Z]
def n0_C : List (Nat × List (Nat × Nat × Nat)) := []
def n0_t : Tabs := (n0_C.map (mkCut true n0_Z),[],[[],[0]],[1,2],[0,3])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_tp : TabsP true n0_R n0_T n0_t := mkTabsP (cutsGood n0_Z_ok (by decide +kernel)) (by decide +kernel)
def n0_PM : List Nat := [2,4]
def n0_QM : List Nat := [1,8]
def n0_C16 := toC16 n0_t.cuts
def n0_K16 := toC16 (n0_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_cfg : DagCfg true n0_R n0_T n0_E n0_t 0 0 3 2 2 4 5 0xf n0_PM n0_QM n0_C16 n0_K16 := mkDagCfg n0_B n0_tp (by decide +kernel)
def n0_P : List (List Nat) := [[0]]
def n0_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc]
def n0_d2_0 := decStates n0_I wBank 9 1 [3]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_l2_0 : LevelN true n0_T 2 n0_d2_0 := levelStep_fast (nl := 0) (nx := []) (decHints n0_P 0 []) n0_cfg (LevelN_nil true n0_T 1) rfl rfl (by decide +kernel)
def n0_d2 : List (List Nat) := n0_d2_0
theorem n0_l2 : LevelN true n0_T 2 n0_d2 := n0_l2_0
set_option maxHeartbeats 0 in
theorem n0_L : LowN true n0_R n0_T 3 := lowSearch n0_B n0_l2 (by decide +kernel)

def n1_T : Nat := 0x606060606060606
def n1_R : List Nat := [0,1,2]
def n1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
theorem n1_B : baseOK n1_T n1_R n1_E = true := by decide +kernel
def n1_Z : List SliceD := [(0xf0f0f0f0f0f0f0f,3,[0,1],false)]
set_option maxHeartbeats 0 in
theorem n1_Z_ok : ∀ s ∈ n1_Z, SliceProp true n1_R n1_T s := by
  simp only [n1_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 0) n1_B n0_B n0_L (by decide +kernel)
def n1_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n1_t : Tabs := (n1_C.map (mkCut true n1_Z),[],[[],[0]],[1,2],[0,3,4,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_tp : TabsP true n1_R n1_T n1_t := mkTabsP (cutsGood n1_Z_ok (by decide +kernel)) (by decide +kernel)
def n1_PM : List Nat := [2,4]
def n1_QM : List Nat := [1,8,0x10,0x20,0x40,0x80]
def n1_C16 := toC16 n1_t.cuts
def n1_K16 := toC16 (n1_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_cfg : DagCfg true n1_R n1_T n1_E n1_t 1 1 63 2 6 64 0x41 0xfff n1_PM n1_QM n1_C16 n1_K16 := mkDagCfg n1_B n1_tp (by decide +kernel)
def n1_P : List (List Nat) := [[0]]
def n1_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]
def n1_d3_0 := decStates n1_I wBank 9 1 [7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_l3_0 : LevelN true n1_T 3 n1_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n1_P 2 [0x1e0]) n1_cfg (LevelN_nil true n1_T 2) rfl rfl (by decide +kernel)
def n1_d3 : List (List Nat) := n1_d3_0
theorem n1_l3 : LevelN true n1_T 3 n1_d3 := n1_l3_0
set_option maxHeartbeats 0 in
theorem n1_L : LowN true n1_R n1_T 4 := lowSearch n1_B n1_l3 (by decide +kernel)

def n2_T : Nat := 0x1818181818181818
def n2_R : List Nat := [0,1,2]
def n2_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
theorem n2_B : baseOK n2_T n2_R n2_E = true := by decide +kernel
def n2_Z : List SliceD := []
theorem n2_Z_ok : ∀ s ∈ n2_Z, SliceProp true n2_R n2_T s := by simp [n2_Z]
def n2_C : List (Nat × List (Nat × Nat × Nat)) := []
def n2_t : Tabs := (n2_C.map (mkCut true n2_Z),[],[[],[0]],[3,4],[0,1,2,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_tp : TabsP true n2_R n2_T n2_t := mkTabsP (cutsGood n2_Z_ok (by decide +kernel)) (by decide +kernel)
def n2_PM : List Nat := [8,0x10]
def n2_QM : List Nat := [1,2,4,0x20,0x40,0x80]
def n2_C16 := toC16 n2_t.cuts
def n2_K16 := toC16 (n2_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_cfg : DagCfg true n2_R n2_T n2_E n2_t 0 0 63 2 6 64 0x41 0xfff n2_PM n2_QM n2_C16 n2_K16 := mkDagCfg n2_B n2_tp (by decide +kernel)
def n2_P : List (List Nat) := [[3,0,6,13,8,7,9,2,12,5,1,4,11]]
def n2_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]
def n2_d2_0 := decStates n2_I wBank 9 8 [0x28271ad71c220892,0x645b60588c709406,0x6d0d6]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_l2_0 : LevelN true n2_T 2 n2_d2_0 := levelStep_fast (nl := 0) (nx := []) (decHints n2_P 0 []) n2_cfg (LevelN_nil true n2_T 1) rfl rfl (by decide +kernel)
def n2_d2 : List (List Nat) := n2_d2_0
theorem n2_l2 : LevelN true n2_T 2 n2_d2 := n2_l2_0
def n2_x2 := toC16 n2_d2
set_option maxHeartbeats 0 in
theorem n2_len2 : 8 = n2_d2.length := by decide +kernel
def n2_d3_0 := decStates n2_I wBank 9 7 [0x18f160f4c0f088f,0x51e251e151e]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_l3_0 : LevelN true n2_T 3 n2_d3_0 := levelStep_fast (nl := 8) (nx := n2_x2) (decHints n2_P 10 [0x7806504321]) n2_cfg n2_l2 n2_len2 rfl (by decide +kernel)
def n2_d3 : List (List Nat) := n2_d3_0
theorem n2_l3 : LevelN true n2_T 3 n2_d3 := n2_l3_0
def n2_x3 := toC16 n2_d3
set_option maxHeartbeats 0 in
theorem n2_len3 : 7 = n2_d3.length := by decide +kernel
def n2_d4_0 := decStates n2_I wBank 9 1 [7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_l4_0 : LevelN true n2_T 4 n2_d4_0 := levelStep_fast (nl := 7) (nx := n2_x3) (decHints n2_P 12 [0x7531b6120b4a90]) n2_cfg n2_l3 n2_len3 rfl (by decide +kernel)
def n2_d4 : List (List Nat) := n2_d4_0
theorem n2_l4 : LevelN true n2_T 4 n2_d4 := n2_l4_0
set_option maxHeartbeats 0 in
theorem n2_L : LowN true n2_R n2_T 5 := lowSearch n2_B n2_l4 (by decide +kernel)

def n3_T : Nat := 0x1a1a1a1a1a1a1a1a
def n3_R : List Nat := [0,1,2]
def n3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
theorem n3_B : baseOK n3_T n3_R n3_E = true := by decide +kernel
def n3_Z : List SliceD := [(0x3333333333333333,3,[0,2],false)]
set_option maxHeartbeats 0 in
theorem n3_Z_ok : ∀ s ∈ n3_Z, SliceProp true n3_R n3_T s := by
  simp only [n3_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 0) n3_B n0_B n0_L (by decide +kernel)
def n3_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n3_t : Tabs := (n3_C.map (mkCut true n3_Z),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_tp : TabsP true n3_R n3_T n3_t := mkTabsP (cutsGood n3_Z_ok (by decide +kernel)) (by decide +kernel)
def n3_PM : List Nat := [2,8,0x10]
def n3_QM : List Nat := [1,4,0x20,0x40,0x80]
def n3_C16 := toC16 n3_t.cuts
def n3_K16 := toC16 (n3_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_cfg : DagCfg true n3_R n3_T n3_E n3_t 1 1 31 3 5 32 0x421 0x7fff n3_PM n3_QM n3_C16 n3_K16 := mkDagCfg n3_B n3_tp (by decide +kernel)
def n3_P : List (List Nat) := [[0]]
def n3_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]
def n3_d3_0 := decStates n3_I wBank 9 1 [7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_l3_0 : LevelN true n3_T 3 n3_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n3_P 2 [0x1e0]) n3_cfg (LevelN_nil true n3_T 2) rfl rfl (by decide +kernel)
def n3_d3 : List (List Nat) := n3_d3_0
theorem n3_l3 : LevelN true n3_T 3 n3_d3 := n3_l3_0
set_option maxHeartbeats 0 in
theorem n3_L : LowN true n3_R n3_T 4 := lowSearch n3_B n3_l3 (by decide +kernel)

def n4_T : Nat := 0x1e1e1e1e1e1e1e1e
def n4_R : List Nat := [0,1,2]
def n4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
theorem n4_B : baseOK n4_T n4_R n4_E = true := by decide +kernel
def n4_Z : List SliceD := [(0x3333333333333333,3,[0,2],false)]
set_option maxHeartbeats 0 in
theorem n4_Z_ok : ∀ s ∈ n4_Z, SliceProp true n4_R n4_T s := by
  simp only [n4_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 0) n4_B n0_B n0_L (by decide +kernel)
def n4_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n4_t : Tabs := (n4_C.map (mkCut true n4_Z),[],[[],[0]],[1,2,3,4],[0,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_tp : TabsP true n4_R n4_T n4_t := mkTabsP (cutsGood n4_Z_ok (by decide +kernel)) (by decide +kernel)
def n4_PM : List Nat := [2,4,8,0x10]
def n4_QM : List Nat := [1,0x20,0x40,0x80]
def n4_C16 := toC16 n4_t.cuts
def n4_K16 := toC16 (n4_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_cfg : DagCfg true n4_R n4_T n4_E n4_t 1 1 15 4 4 16 0x1111 0xffff n4_PM n4_QM n4_C16 n4_K16 := mkDagCfg n4_B n4_tp (by decide +kernel)
def n4_P : List (List Nat) := [[0]]
def n4_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]
def n4_d3_0 := decStates n4_I wBank 9 1 [7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_l3_0 : LevelN true n4_T 3 n4_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n4_P 2 [0x2e0]) n4_cfg (LevelN_nil true n4_T 2) rfl rfl (by decide +kernel)
def n4_d3 : List (List Nat) := n4_d3_0
theorem n4_l3 : LevelN true n4_T 3 n4_d3 := n4_l3_0
set_option maxHeartbeats 0 in
theorem n4_L : LowN true n4_R n4_T 4 := lowSearch n4_B n4_l3 (by decide +kernel)

def n5_T : Nat := 0x2c2c2c2c2c2c2c2c
def n5_R : List Nat := [0,1,2]
def n5_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
theorem n5_B : baseOK n5_T n5_R n5_E = true := by decide +kernel
def n5_Z : List SliceD := [(0xaaaaaaaaaaaaaaaa,3,[1,2],false)]
set_option maxHeartbeats 0 in
theorem n5_Z_ok : ∀ s ∈ n5_Z, SliceProp true n5_R n5_T s := by
  simp only [n5_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 1) n5_B n0_B n0_L (by decide +kernel)
def n5_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n5_t : Tabs := (n5_C.map (mkCut true n5_Z),[],[[]],[2,3,5],[0,1,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_tp : TabsP true n5_R n5_T n5_t := mkTabsP (cutsGood n5_Z_ok (by decide +kernel)) (by decide +kernel)
def n5_PM : List Nat := [4,8,0x20]
def n5_QM : List Nat := [1,2,0x10,0x40,0x80]
def n5_C16 := toC16 n5_t.cuts
def n5_K16 := toC16 (n5_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_cfg : DagCfg true n5_R n5_T n5_E n5_t 1 1 31 3 5 32 0x421 0x7fff n5_PM n5_QM n5_C16 n5_K16 := mkDagCfg n5_B n5_tp (by decide +kernel)
def n5_P : List (List Nat) := [[0]]
def n5_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]
def n5_d3_0 := decStates n5_I wBank 9 1 [7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_l3_0 : LevelN true n5_T 3 n5_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n5_P 2 [0x1e0]) n5_cfg (LevelN_nil true n5_T 2) rfl rfl (by decide +kernel)
def n5_d3 : List (List Nat) := n5_d3_0
theorem n5_l3 : LevelN true n5_T 3 n5_d3 := n5_l3_0
set_option maxHeartbeats 0 in
theorem n5_L : LowN true n5_R n5_T 4 := lowSearch n5_B n5_l3 (by decide +kernel)

def n6_T : Nat := 0x2e2e2e2e2e2e2e2e
def n6_R : List Nat := [0,1,2]
def n6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
theorem n6_B : baseOK n6_T n6_R n6_E = true := by decide +kernel
def n6_Z : List SliceD := []
theorem n6_Z_ok : ∀ s ∈ n6_Z, SliceProp true n6_R n6_T s := by simp [n6_Z]
def n6_C : List (Nat × List (Nat × Nat × Nat)) := []
def n6_t : Tabs := (n6_C.map (mkCut true n6_Z),[],[[]],[1,2,3,5],[0,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_tp : TabsP true n6_R n6_T n6_t := mkTabsP (cutsGood n6_Z_ok (by decide +kernel)) (by decide +kernel)
def n6_PM : List Nat := [2,4,8,0x20]
def n6_QM : List Nat := [1,0x10,0x40,0x80]
def n6_C16 := toC16 n6_t.cuts
def n6_K16 := toC16 (n6_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_cfg : DagCfg true n6_R n6_T n6_E n6_t 0 0 15 4 4 16 0x1111 0xffff n6_PM n6_QM n6_C16 n6_K16 := mkDagCfg n6_B n6_tp (by decide +kernel)
def n6_P : List (List Nat) := [[0]]
def n6_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]
def n6_d2_0 := decStates n6_I wBank 9 1 [7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_l2_0 : LevelN true n6_T 2 n6_d2_0 := levelStep_fast (nl := 0) (nx := []) (decHints n6_P 0 []) n6_cfg (LevelN_nil true n6_T 1) rfl rfl (by decide +kernel)
def n6_d2 : List (List Nat) := n6_d2_0
theorem n6_l2 : LevelN true n6_T 2 n6_d2 := n6_l2_0
set_option maxHeartbeats 0 in
theorem n6_L : LowN true n6_R n6_T 3 := lowSearch n6_B n6_l2 (by decide +kernel)

def n7_T : Nat := 0x6e6e6e6e6e6e6e6e
def n7_R : List Nat := [0,1,2]
def n7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
theorem n7_B : baseOK n7_T n7_R n7_E = true := by decide +kernel
def n7_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0,3,[0,1],false)]
set_option maxHeartbeats 0 in
theorem n7_Z_ok : ∀ s ∈ n7_Z, SliceProp true n7_R n7_T s := by
  simp only [n7_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 4) n7_B n0_B n0_L (by decide +kernel)
def n7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n7_t : Tabs := (n7_C.map (mkCut true n7_Z),[],[[],[0]],[1,2,3,5,6],[0,4,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_tp : TabsP true n7_R n7_T n7_t := mkTabsP (cutsGood n7_Z_ok (by decide +kernel)) (by decide +kernel)
def n7_PM : List Nat := [2,4,8,0x20,0x40]
def n7_QM : List Nat := [1,0x10,0x80]
def n7_C16 := toC16 n7_t.cuts
def n7_K16 := toC16 (n7_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_cfg : DagCfg true n7_R n7_T n7_E n7_t 1 1 7 5 3 8 0x1249 0x7fff n7_PM n7_QM n7_C16 n7_K16 := mkDagCfg n7_B n7_tp (by decide +kernel)
def n7_P : List (List Nat) := [[0]]
def n7_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]
def n7_d3_0 := decStates n7_I wBank 9 1 [7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_l3_0 : LevelN true n7_T 3 n7_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n7_P 2 [0x1e0]) n7_cfg (LevelN_nil true n7_T 2) rfl rfl (by decide +kernel)
def n7_d3 : List (List Nat) := n7_d3_0
theorem n7_l3 : LevelN true n7_T 3 n7_d3 := n7_l3_0
set_option maxHeartbeats 0 in
theorem n7_L : LowN true n7_R n7_T 4 := lowSearch n7_B n7_l3 (by decide +kernel)

def n8_T : Nat := 0xacacacacacacacac
def n8_R : List Nat := [0,1,2]
def n8_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
theorem n8_B : baseOK n8_T n8_R n8_E = true := by decide +kernel
def n8_Z : List SliceD := []
theorem n8_Z_ok : ∀ s ∈ n8_Z, SliceProp true n8_R n8_T s := by simp [n8_Z]
def n8_C : List (Nat × List (Nat × Nat × Nat)) := []
def n8_t : Tabs := (n8_C.map (mkCut true n8_Z),[],[[]],[2,3,5,7],[0,1,4,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_tp : TabsP true n8_R n8_T n8_t := mkTabsP (cutsGood n8_Z_ok (by decide +kernel)) (by decide +kernel)
def n8_PM : List Nat := [4,8,0x20,0x80]
def n8_QM : List Nat := [1,2,0x10,0x40]
def n8_C16 := toC16 n8_t.cuts
def n8_K16 := toC16 (n8_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_cfg : DagCfg true n8_R n8_T n8_E n8_t 0 0 15 4 4 16 0x1111 0xffff n8_PM n8_QM n8_C16 n8_K16 := mkDagCfg n8_B n8_tp (by decide +kernel)
def n8_P : List (List Nat) := [[0]]
def n8_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]
def n8_d2_0 := decStates n8_I wBank 9 1 [7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_l2_0 : LevelN true n8_T 2 n8_d2_0 := levelStep_fast (nl := 0) (nx := []) (decHints n8_P 0 []) n8_cfg (LevelN_nil true n8_T 1) rfl rfl (by decide +kernel)
def n8_d2 : List (List Nat) := n8_d2_0
theorem n8_l2 : LevelN true n8_T 2 n8_d2 := n8_l2_0
set_option maxHeartbeats 0 in
theorem n8_L : LowN true n8_R n8_T 3 := lowSearch n8_B n8_l2 (by decide +kernel)

def n9_T : Nat := 0x6000600060006
def n9_R : List Nat := [0,1,2,3]
def n9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,1,9)]
theorem n9_B : baseOK n9_T n9_R n9_E = true := by decide +kernel
def n9_Z : List SliceD := [(0xff00ff00ff00ff,4,[0,1,2],false)]
set_option maxHeartbeats 0 in
theorem n9_Z_ok : ∀ s ∈ n9_Z, SliceProp true n9_R n9_T s := by
  simp only [n9_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 0) n9_B n1_B n1_L (by decide +kernel)
def n9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n9_t : Tabs := (n9_C.map (mkCut true n9_Z),[],[[],[0],[0,2],[2]],[1,2],[0,3,4,5,6,7,8,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_tp : TabsP true n9_R n9_T n9_t := mkTabsP (cutsGood n9_Z_ok (by decide +kernel)) (by decide +kernel)
def n9_PM : List Nat := [2,4]
def n9_QM : List Nat := [1,8,0x10,0x20,0x40,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n9_C16 := toC16 n9_t.cuts
def n9_K16 := toC16 (n9_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_cfg : DagCfg true n9_R n9_T n9_E n9_t 1 1 16383 2 14 16384 0x4001 0xfffffff n9_PM n9_QM n9_C16 n9_K16 := mkDagCfg n9_B n9_tp (by decide +kernel)
def n9_P : List (List Nat) := [[0]]
def n9_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n9_d4_0 := decStates n9_I wBank 9 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_l4_0 : LevelN true n9_T 4 n9_d4_0 := levelStep_fast (nl := 0) (nx := []) (decHints n9_P 2 [0xae0]) n9_cfg (LevelN_nil true n9_T 3) rfl rfl (by decide +kernel)
def n9_d4 : List (List Nat) := n9_d4_0
theorem n9_l4 : LevelN true n9_T 4 n9_d4 := n9_l4_0
set_option maxHeartbeats 0 in
theorem n9_L : LowN true n9_R n9_T 5 := lowSearch n9_B n9_l4 (by decide +kernel)

def n12_T : Nat := 0x6e006e006e006e
def n12_R : List Nat := [0,1,2,3]
def n12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7),(3,1,9)]
theorem n12_B : baseOK n12_T n12_R n12_E = true := by decide +kernel
def n12_Z : List SliceD := [(0xff00ff00ff00ff,4,[0,1,2],false)]
set_option maxHeartbeats 0 in
theorem n12_Z_ok : ∀ s ∈ n12_Z, SliceProp true n12_R n12_T s := by
  simp only [n12_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 0) n12_B n7_B n7_L (by decide +kernel)
def n12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n12_t : Tabs := (n12_C.map (mkCut true n12_Z),[],[[],[0]],[1,2,3,5,6],[0,4,7,8,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_tp : TabsP true n12_R n12_T n12_t := mkTabsP (cutsGood n12_Z_ok (by decide +kernel)) (by decide +kernel)
def n12_PM : List Nat := [2,4,8,0x20,0x40]
def n12_QM : List Nat := [1,0x10,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n12_C16 := toC16 n12_t.cuts
def n12_K16 := toC16 (n12_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_cfg : DagCfg true n12_R n12_T n12_E n12_t 1 1 2047 5 11 2048 0x100200400801 0x7fffffffffffff n12_PM n12_QM n12_C16 n12_K16 := mkDagCfg n12_B n12_tp (by decide +kernel)
def n12_P : List (List Nat) := [[0]]
def n12_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n12_d4_0 := decStates n12_I wBank 9 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_l4_0 : LevelN true n12_T 4 n12_d4_0 := levelStep_fast (nl := 0) (nx := []) (decHints n12_P 2 [0x7e0]) n12_cfg (LevelN_nil true n12_T 3) rfl rfl (by decide +kernel)
def n12_d4 : List (List Nat) := n12_d4_0
theorem n12_l4 : LevelN true n12_T 4 n12_d4 := n12_l4_0
set_option maxHeartbeats 0 in
theorem n12_L : LowN true n12_R n12_T 5 := lowSearch n12_B n12_l4 (by decide +kernel)

def n13_T : Nat := 0x12e012e012e012e
def n13_R : List Nat := [0,1,2,3]
def n13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,0,8)]
theorem n13_B : baseOK n13_T n13_R n13_E = true := by decide +kernel
def n13_Z : List SliceD := [(0x3333333333333333,4,[0,2,3],false),(0x5555555555555555,4,[3,1,2],false),(0x505050505050505,3,[1,3],false),(0x303030303030303,3,[0,3],false),(0xff00ff00ff00ff,3,[0,1,2],false)]
set_option maxHeartbeats 0 in
theorem n13_Z_ok : ∀ s ∈ n13_Z, SliceProp true n13_R n13_T s := by
  simp only [n13_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact mkSlice (w := 0) n13_B n3_B n3_L (by decide +kernel)
  · exact mkSlice (w := 0) n13_B n1_B n1_L (by decide +kernel)
  · exact mkSlice (w := 0) n13_B n0_B n0_L (by decide +kernel)
  · exact mkSlice (w := 0) n13_B n0_B n0_L (by decide +kernel)
  · exact mkSlice (w := 0) n13_B n6_B n6_L (by decide +kernel)
def n13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[])]
def n13_t : Tabs := (n13_C.map (mkCut true n13_Z),[],[[]],[1,2,3,5,8],[0,4,6,7,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_tp : TabsP true n13_R n13_T n13_t := mkTabsP (cutsGood n13_Z_ok (by decide +kernel)) (by decide +kernel)
def n13_PM : List Nat := [2,4,8,0x20,0x100]
def n13_QM : List Nat := [1,0x10,0x40,0x80,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n13_C16 := toC16 n13_t.cuts
def n13_K16 := toC16 (n13_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_cfg : DagCfg true n13_R n13_T n13_E n13_t 5 5 2047 5 11 2048 0x100200400801 0x7fffffffffffff n13_PM n13_QM n13_C16 n13_K16 := mkDagCfg n13_B n13_tp (by decide +kernel)
def n13_P : List (List Nat) := [[0,2,1,3,4,5,12,15,6,7,9,14,11,8,10,13],[18,16,20,17,19]]
def n13_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n13_d2_0 := decStates n13_I wBank 9 1 [0x31322530]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_l2_0 : LevelN true n13_T 2 n13_d2_0 := levelStep_fast (nl := 0) (nx := []) (decHints n13_P 0 []) n13_cfg (LevelN_nil true n13_T 1) rfl rfl (by decide +kernel)
def n13_d2 : List (List Nat) := n13_d2_0
theorem n13_l2 : LevelN true n13_T 2 n13_d2 := n13_l2_0
def n13_x2 := toC16 n13_d2
set_option maxHeartbeats 0 in
theorem n13_len2 : 1 = n13_d2.length := by decide +kernel
def n13_d3_0 := decStates n13_I wBank 9 11 [0x5341997499345d26,0x14dc70db1b06094b,0x2c12a6ca936360c1,0x53a5899129509538,0x304a9e3412]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_l3_0 : LevelN true n13_T 3 n13_d3_0 := levelStep_fast (nl := 1) (nx := n13_x2) (decHints n13_P 4 [0x5151]) n13_cfg n13_l2 n13_len2 rfl (by decide +kernel)
def n13_d3 : List (List Nat) := n13_d3_0
theorem n13_l3 : LevelN true n13_T 3 n13_d3 := n13_l3_0
def n13_x3 := toC16 n13_d3
set_option maxHeartbeats 0 in
theorem n13_len3 : 11 = n13_d3.length := by decide +kernel
def n13_d4_0 := decStates n13_I wBank 9 16 [0x3370d894ba5c5d1f,0x383e254d17030dc5,0x3747db83e2519972,0x606094b53e3e9d1f,0x4a5c0412970953c5,0x18252c4f8]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_l4_0 : LevelN true n13_T 4 n13_d4_0 := levelStep_fast (nl := 11) (nx := n13_x3) (decHints n13_P 51 [0xb6050ba133592080,0x2423b12b100b8000,0x2971b160614b7021,0xa1131332]) n13_cfg n13_l3 n13_len3 rfl (by decide +kernel)
def n13_d4 : List (List Nat) := n13_d4_0
theorem n13_l4 : LevelN true n13_T 4 n13_d4 := n13_l4_0
def n13_x4 := toC16 n13_d4
set_option maxHeartbeats 0 in
theorem n13_len4 : 16 = n13_d4.length := by decide +kernel
def n13_d5_0 := decStates n13_I wBank 9 9 [0x18fa807d303c461f,0x1f060f8107c4a3e3,0x947804]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_l5_0 : LevelN true n13_T 5 n13_d5_0 := levelStep_fast (nl := 16) (nx := n13_x4) (decHints n13_P 185 [0x1e13111403302112,0x1007e20201141333,0x33104244b21e14e0,0x40b024330042e01,0x200224221b221e1,0x201b25b212120002,0x125b45741e106b10,0x221e13b0704241e2,0x41e036272007b06b,0x30092b3131313340,0x13030331312122e1,0x12e02001141411,0x1a89b8b13310007b,0x313]) n13_cfg n13_l4 n13_len4 rfl (by decide +kernel)
def n13_d5 : List (List Nat) := n13_d5_0
theorem n13_l5 : LevelN true n13_T 5 n13_d5 := n13_l5_0
def n13_x5 := toC16 n13_d5
set_option maxHeartbeats 0 in
theorem n13_len5 : 9 = n13_d5.length := by decide +kernel
def n13_d6_0 := decStates n13_I wBank 9 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_l6_0 : LevelN true n13_T 6 n13_d6_0 := levelStep_fast (nl := 9) (nx := n13_x5) (decHints n13_P 26 [0xb23b212120824ba0,0x5161901b010302]) n13_cfg n13_l5 n13_len5 rfl (by decide +kernel)
def n13_d6 : List (List Nat) := n13_d6_0
theorem n13_l6 : LevelN true n13_T 6 n13_d6 := n13_l6_0
set_option maxHeartbeats 0 in
theorem n13_L : LowN true n13_R n13_T 7 := lowSearch n13_B n13_l6 (by decide +kernel)

def n14_T : Nat := 0x188018801880188
def n14_R : List Nat := [0,1,2,3]
def n14_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,8,12),(3,0,8)]
theorem n14_B : baseOK n14_T n14_R n14_E = true := by decide +kernel
def n14_Z : List SliceD := [(0xf0f0f0f0f0f0f0f,5,[0,1,3],false)]
set_option maxHeartbeats 0 in
theorem n14_Z_ok : ∀ s ∈ n14_Z, SliceProp true n14_R n14_T s := by
  simp only [n14_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 0) n14_B n2_B n2_L (by decide +kernel)
def n14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n14_t : Tabs := (n14_C.map (mkCut true n14_Z),[],[[],[0]],[3,7,8],[0,1,2,4,5,6,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_tp : TabsP true n14_R n14_T n14_t := mkTabsP (cutsGood n14_Z_ok (by decide +kernel)) (by decide +kernel)
def n14_PM : List Nat := [8,0x80,0x100]
def n14_QM : List Nat := [1,2,4,0x10,0x20,0x40,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n14_C16 := toC16 n14_t.cuts
def n14_K16 := toC16 (n14_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_cfg : DagCfg true n14_R n14_T n14_E n14_t 1 1 8191 3 13 8192 0x4002001 0x7fffffffff n14_PM n14_QM n14_C16 n14_K16 := mkDagCfg n14_B n14_tp (by decide +kernel)
def n14_P : List (List Nat) := [[0]]
def n14_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n14_d5_0 := decStates n14_I wBank 9 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_l5_0 : LevelN true n14_T 5 n14_d5_0 := levelStep_fast (nl := 0) (nx := []) (decHints n14_P 2 [0xcfe0]) n14_cfg (LevelN_nil true n14_T 4) rfl rfl (by decide +kernel)
def n14_d5 : List (List Nat) := n14_d5_0
theorem n14_l5 : LevelN true n14_T 5 n14_d5 := n14_l5_0
set_option maxHeartbeats 0 in
theorem n14_L : LowN true n14_R n14_T 6 := lowSearch n14_B n14_l5 (by decide +kernel)

def n15_T : Nat := 0x25a025a025a025a
def n15_R : List Nat := [0,1,2,3]
def n15_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,3,11)]
theorem n15_B : baseOK n15_T n15_R n15_E = true := by decide +kernel
def n15_Z : List SliceD := [(0x3333333333333333,4,[0,3,2],false),(0xcccccccccccccccc,4,[0,2,3],false),(0x33003300330033,3,[0,2],false)]
set_option maxHeartbeats 0 in
theorem n15_Z_ok : ∀ s ∈ n15_Z, SliceProp true n15_R n15_T s := by
  simp only [n15_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl | rfl
  · exact mkSlice (w := 0) n15_B n3_B n3_L (by decide +kernel)
  · exact mkSlice (w := 2) n15_B n1_B n1_L (by decide +kernel)
  · exact mkSlice (w := 0) n15_B n0_B n0_L (by decide +kernel)
def n15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def n15_t : Tabs := (n15_C.map (mkCut true n15_Z),[],[[]],[1,3,4,6,9],[0,2,5,7,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_tp : TabsP true n15_R n15_T n15_t := mkTabsP (cutsGood n15_Z_ok (by decide +kernel)) (by decide +kernel)
def n15_PM : List Nat := [2,8,0x10,0x40,0x200]
def n15_QM : List Nat := [1,4,0x20,0x80,0x100,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n15_C16 := toC16 n15_t.cuts
def n15_K16 := toC16 (n15_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_cfg : DagCfg true n15_R n15_T n15_E n15_t 3 3 2047 5 11 2048 0x100200400801 0x7fffffffffffff n15_PM n15_QM n15_C16 n15_K16 := mkDagCfg n15_B n15_tp (by decide +kernel)
def n15_P : List (List Nat) := [[0,2,1,4,5,3,6]]
def n15_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n15_d3_0 := decStates n15_I wBank 9 3 [0x238b88822540f17]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_l3_0 : LevelN true n15_T 3 n15_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n15_P 0 []) n15_cfg (LevelN_nil true n15_T 2) rfl rfl (by decide +kernel)
def n15_d3 : List (List Nat) := n15_d3_0
theorem n15_l3 : LevelN true n15_T 3 n15_d3 := n15_l3_0
def n15_x3 := toC16 n15_d3
set_option maxHeartbeats 0 in
theorem n15_len3 : 3 = n15_d3.length := by decide +kernel
def n15_d4_0 := decStates n15_I wBank 9 4 [0x28f8547c443e111f,0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_l4_0 : LevelN true n15_T 4 n15_d4_0 := levelStep_fast (nl := 3) (nx := n15_x3) (decHints n15_P 14 [0x51201402302320]) n15_cfg n15_l3 n15_len3 rfl (by decide +kernel)
def n15_d4 : List (List Nat) := n15_d4_0
theorem n15_l4 : LevelN true n15_T 4 n15_d4 := n15_l4_0
def n15_x4 := toC16 n15_d4
set_option maxHeartbeats 0 in
theorem n15_len4 : 4 = n15_d4.length := by decide +kernel
def n15_d5_0 := decStates n15_I wBank 9 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_l5_0 : LevelN true n15_T 5 n15_d5_0 := levelStep_fast (nl := 4) (nx := n15_x4) (decHints n15_P 18 [0x2001e13564021e0,0x1e125e]) n15_cfg n15_l4 n15_len4 rfl (by decide +kernel)
def n15_d5 : List (List Nat) := n15_d5_0
theorem n15_l5 : LevelN true n15_T 5 n15_d5 := n15_l5_0
set_option maxHeartbeats 0 in
theorem n15_L : LowN true n15_R n15_T 6 := lowSearch n15_B n15_l5 (by decide +kernel)

def n16_T : Nat := 0x25c025c025c025c
def n16_R : List Nat := [0,1,2,3]
def n16_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,0,4),(3,1,9)]
theorem n16_B : baseOK n16_T n16_R n16_E = true := by decide +kernel
def n16_Z : List SliceD := [(0x3333333333333333,5,[3,0,2],false),(0xf0f0f0f0f0f0f0f,4,[0,1,3],false),(0xaaaaaaaaaaaaaaaa,4,[3,1,2],false),(0xa0a0a0a0a0a0a0a,3,[1,3],false),(0xff00ff00ff00ff,3,[1,2,0],false)]
set_option maxHeartbeats 0 in
theorem n16_Z_ok : ∀ s ∈ n16_Z, SliceProp true n16_R n16_T s := by
  simp only [n16_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact mkSlice (w := 0) n16_B n2_B n2_L (by decide +kernel)
  · exact mkSlice (w := 0) n16_B n5_B n5_L (by decide +kernel)
  · exact mkSlice (w := 1) n16_B n1_B n1_L (by decide +kernel)
  · exact mkSlice (w := 1) n16_B n0_B n0_L (by decide +kernel)
  · exact mkSlice (w := 0) n16_B n6_B n6_L (by decide +kernel)
def n16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(0,[(2,0,2)]),(4,[]),(0,[(1,0,2)]),(0,[(1,0,2),(0,1,3)]),(0,[(3,0,1)]),(0,[(0,0,1)])]
def n16_t : Tabs := (n16_C.map (mkCut true n16_Z),[],[[]],[2,3,4,6,9],[0,1,5,7,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_tp : TabsP true n16_R n16_T n16_t := mkTabsP (cutsGood n16_Z_ok (by decide +kernel)) (by decide +kernel)
def n16_PM : List Nat := [4,8,0x10,0x40,0x200]
def n16_QM : List Nat := [1,2,0x20,0x80,0x100,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n16_C16 := toC16 n16_t.cuts
def n16_K16 := toC16 (n16_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_cfg : DagCfg true n16_R n16_T n16_E n16_t 10 10 2047 5 11 2048 0x100200400801 0x7fffffffffffff n16_PM n16_QM n16_C16 n16_K16 := mkDagCfg n16_B n16_tp (by decide +kernel)
def n16_P : List (List Nat) := [[3,1,0,2,5,10,11,6,13,14,16,12,4,8,15,7],[9]]
def n16_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n16_d2_0 := decStates n16_I wBank 9 2 [0x26f0a18004282a30,0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_l2_0 : LevelN true n16_T 2 n16_d2_0 := levelStep_fast (nl := 0) (nx := []) (decHints n16_P 1 [0]) n16_cfg (LevelN_nil true n16_T 1) rfl rfl (by decide +kernel)
def n16_d2 : List (List Nat) := n16_d2_0
theorem n16_l2 : LevelN true n16_T 2 n16_d2 := n16_l2_0
def n16_x2 := toC16 n16_d2
set_option maxHeartbeats 0 in
theorem n16_len2 : 2 = n16_d2.length := by decide +kernel
def n16_d3_0 := decStates n16_I wBank 9 7 [0x2008a8c5422a25,0x50e002142800b78b,0x6f3100b7cb004010,0x1004]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_l3_0 : LevelN true n16_T 3 n16_d3_0 := levelStep_fast (nl := 2) (nx := n16_x2) (decHints n16_P 7 [0x6056005]) n16_cfg n16_l2 n16_len2 rfl (by decide +kernel)
def n16_d3 : List (List Nat) := n16_d3_0
theorem n16_l3 : LevelN true n16_T 3 n16_d3 := n16_l3_0
def n16_x3 := toC16 n16_d3
set_option maxHeartbeats 0 in
theorem n16_len3 : 7 = n16_d3.length := by decide +kernel
def n16_d4_0 := decStates n16_I wBank 9 7 [0x41e00a84b4022a2d,0x34026f2d01050b82,0x8025248009]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_l4_0 : LevelN true n16_T 4 n16_d4_0 := levelStep_fast (nl := 7) (nx := n16_x3) (decHints n16_P 36 [0x9300804b00575621,0x890001b03ba120b0,0x11226a00]) n16_cfg n16_l3 n16_len3 rfl (by decide +kernel)
def n16_d4 : List (List Nat) := n16_d4_0
theorem n16_l4 : LevelN true n16_T 4 n16_d4 := n16_l4_0
def n16_x4 := toC16 n16_d4
set_option maxHeartbeats 0 in
theorem n16_len4 : 7 = n16_d4.length := by decide +kernel
def n16_d5_0 := decStates n16_I wBank 9 5 [0x10f9407c8c3e061f,0x23a0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_l5_0 : LevelN true n16_T 5 n16_d5_0 := levelStep_fast (nl := 7) (nx := n16_x4) (decHints n16_P 106 [0xb333100122b2b234,0x1b20330003334032,0x411411100111421b,0x3330331001245b23,0x303030b81e010034,0x1414111727211a17,0x111a112225e0103e,0x653b9]) n16_cfg n16_l4 n16_len4 rfl (by decide +kernel)
def n16_d5 : List (List Nat) := n16_d5_0
theorem n16_l5 : LevelN true n16_T 5 n16_d5 := n16_l5_0
def n16_x5 := toC16 n16_d5
set_option maxHeartbeats 0 in
theorem n16_len5 : 5 = n16_d5.length := by decide +kernel
def n16_d6_0 := decStates n16_I wBank 9 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_l6_0 : LevelN true n16_T 6 n16_d6_0 := levelStep_fast (nl := 5) (nx := n16_x5) (decHints n16_P 19 [0x29223530b10311e2,0x61814e]) n16_cfg n16_l5 n16_len5 rfl (by decide +kernel)
def n16_d6 : List (List Nat) := n16_d6_0
theorem n16_l6 : LevelN true n16_T 6 n16_d6 := n16_l6_0
set_option maxHeartbeats 0 in
theorem n16_L : LowN true n16_R n16_T 7 := lowSearch n16_B n16_l6 (by decide +kernel)

def n17_T : Nat := 0x35a035a035a035a
def n17_R : List Nat := [0,1,2,3]
def n17_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,0,8)]
theorem n17_B : baseOK n17_T n17_R n17_E = true := by decide +kernel
def n17_Z : List SliceD := [(0x3333333333333333,4,[3,0,2],false),(0x5555555555555555,4,[2,1,3],false),(0x33003300330033,3,[0,2],false),(0xcccccccccccccccc,4,[0,2,3],false)]
set_option maxHeartbeats 0 in
theorem n17_Z_ok : ∀ s ∈ n17_Z, SliceProp true n17_R n17_T s := by
  simp only [n17_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact mkSlice (w := 0) n17_B n4_B n4_L (by decide +kernel)
  · exact mkSlice (w := 0) n17_B n3_B n3_L (by decide +kernel)
  · exact mkSlice (w := 0) n17_B n0_B n0_L (by decide +kernel)
  · exact mkSlice (w := 2) n17_B n1_B n1_L (by decide +kernel)
def n17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[])]
def n17_t : Tabs := (n17_C.map (mkCut true n17_Z),[],[[]],[1,3,4,6,8,9],[0,2,5,7,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_tp : TabsP true n17_R n17_T n17_t := mkTabsP (cutsGood n17_Z_ok (by decide +kernel)) (by decide +kernel)
def n17_PM : List Nat := [2,8,0x10,0x40,0x100,0x200]
def n17_QM : List Nat := [1,4,0x20,0x80,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n17_C16 := toC16 n17_t.cuts
def n17_K16 := toC16 (n17_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_cfg : DagCfg true n17_R n17_T n17_E n17_t 4 4 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n17_PM n17_QM n17_C16 n17_K16 := mkDagCfg n17_B n17_tp (by decide +kernel)
def n17_P : List (List Nat) := [[0,1,2,3]]
def n17_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n17_d5_0 := decStates n17_I wBank 9 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_l5_0 : LevelN true n17_T 5 n17_d5_0 := levelStep_fast (nl := 0) (nx := []) (decHints n17_P 15 [0x5e030011123e11e0,0x2e2]) n17_cfg (LevelN_nil true n17_T 4) rfl rfl (by decide +kernel)
def n17_d5 : List (List Nat) := n17_d5_0
theorem n17_l5 : LevelN true n17_T 5 n17_d5 := n17_l5_0
set_option maxHeartbeats 0 in
theorem n17_L : LowN true n17_R n17_T 6 := lowSearch n17_B n17_l5 (by decide +kernel)

def n18_T : Nat := 0x388038803880388
def n18_R : List Nat := [0,1,2,3]
def n18_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,8,12),(3,0,8)]
theorem n18_B : baseOK n18_T n18_R n18_E = true := by decide +kernel
def n18_Z : List SliceD := [(0xf0f0f0f0f0f0f0f,4,[0,3,1],false)]
set_option maxHeartbeats 0 in
theorem n18_Z_ok : ∀ s ∈ n18_Z, SliceProp true n18_R n18_T s := by
  simp only [n18_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 0) n18_B n5_B n5_L (by decide +kernel)
def n18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n18_t : Tabs := (n18_C.map (mkCut true n18_Z),[],[[]],[3,7,8,9],[0,1,2,4,5,6,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_tp : TabsP true n18_R n18_T n18_t := mkTabsP (cutsGood n18_Z_ok (by decide +kernel)) (by decide +kernel)
def n18_PM : List Nat := [8,0x80,0x100,0x200]
def n18_QM : List Nat := [1,2,4,0x10,0x20,0x40,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n18_C16 := toC16 n18_t.cuts
def n18_K16 := toC16 (n18_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_cfg : DagCfg true n18_R n18_T n18_E n18_t 1 1 4095 4 12 4096 0x1001001001 0xffffffffffff n18_PM n18_QM n18_C16 n18_K16 := mkDagCfg n18_B n18_tp (by decide +kernel)
def n18_P : List (List Nat) := [[0]]
def n18_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n18_d4_0 := decStates n18_I wBank 9 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_l4_0 : LevelN true n18_T 4 n18_d4_0 := levelStep_fast (nl := 0) (nx := []) (decHints n18_P 2 [0x5e0]) n18_cfg (LevelN_nil true n18_T 3) rfl rfl (by decide +kernel)
def n18_d4 : List (List Nat) := n18_d4_0
theorem n18_l4 : LevelN true n18_T 4 n18_d4 := n18_l4_0
set_option maxHeartbeats 0 in
theorem n18_L : LowN true n18_R n18_T 5 := lowSearch n18_B n18_l4 (by decide +kernel)

def n19_T : Nat := 0x3ac03ac03ac03ac
def n19_R : List Nat := [0,1,2,3]
def n19_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,0,8)]
theorem n19_B : baseOK n19_T n19_R n19_E = true := by decide +kernel
def n19_Z : List SliceD := [(0x3333333333333333,4,[0,3,2],false),(0x5555555555555555,4,[3,1,2],false),(0xaaaaaaaaaaaaaaaa,4,[1,2,3],false),(0x505050505050505,3,[1,3],false)]
set_option maxHeartbeats 0 in
theorem n19_Z_ok : ∀ s ∈ n19_Z, SliceProp true n19_R n19_T s := by
  simp only [n19_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact mkSlice (w := 0) n19_B n5_B n5_L (by decide +kernel)
  · exact mkSlice (w := 0) n19_B n1_B n1_L (by decide +kernel)
  · exact mkSlice (w := 1) n19_B n4_B n4_L (by decide +kernel)
  · exact mkSlice (w := 0) n19_B n0_B n0_L (by decide +kernel)
def n19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[])]
def n19_t : Tabs := (n19_C.map (mkCut true n19_Z),[],[[]],[2,3,5,7,8,9],[0,1,4,6,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_tp : TabsP true n19_R n19_T n19_t := mkTabsP (cutsGood n19_Z_ok (by decide +kernel)) (by decide +kernel)
def n19_PM : List Nat := [4,8,0x20,0x80,0x100,0x200]
def n19_QM : List Nat := [1,2,0x10,0x40,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n19_C16 := toC16 n19_t.cuts
def n19_K16 := toC16 (n19_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_cfg : DagCfg true n19_R n19_T n19_E n19_t 4 4 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n19_PM n19_QM n19_C16 n19_K16 := mkDagCfg n19_B n19_tp (by decide +kernel)
def n19_P : List (List Nat) := [[0,1,3,2]]
def n19_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n19_d5_0 := decStates n19_I wBank 9 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_l5_0 : LevelN true n19_T 5 n19_d5_0 := levelStep_fast (nl := 0) (nx := []) (decHints n19_P 18 [0x20011131132e11e0,0x1e24e0]) n19_cfg (LevelN_nil true n19_T 4) rfl rfl (by decide +kernel)
def n19_d5 : List (List Nat) := n19_d5_0
theorem n19_l5 : LevelN true n19_T 5 n19_d5 := n19_l5_0
set_option maxHeartbeats 0 in
theorem n19_L : LowN true n19_R n19_T 6 := lowSearch n19_B n19_l5 (by decide +kernel)

def n20_T : Nat := 0x6ee06ee06ee06ee
def n20_R : List Nat := [0,1,2,3]
def n20_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,9,13),(3,3,11)]
theorem n20_B : baseOK n20_T n20_R n20_E = true := by decide +kernel
def n20_Z : List SliceD := [(0xff00ff00ff00ff00,4,[0,1,2],false)]
set_option maxHeartbeats 0 in
theorem n20_Z_ok : ∀ s ∈ n20_Z, SliceProp true n20_R n20_T s := by
  simp only [n20_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 8) n20_B n1_B n1_L (by decide +kernel)
def n20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n20_t : Tabs := (n20_C.map (mkCut true n20_Z),[],[[],[0]],[1,2,3,5,6,7,9,10],[0,4,8,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_tp : TabsP true n20_R n20_T n20_t := mkTabsP (cutsGood n20_Z_ok (by decide +kernel)) (by decide +kernel)
def n20_PM : List Nat := [2,4,8,0x20,0x40,0x80,0x200,0x400]
def n20_QM : List Nat := [1,0x10,0x100,0x800,0x1000,0x2000,0x4000,0x8000]
def n20_C16 := toC16 n20_t.cuts
def n20_K16 := toC16 (n20_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_cfg : DagCfg true n20_R n20_T n20_E n20_t 1 1 255 8 8 256 0x101010101010101 0xffffffffffffffff n20_PM n20_QM n20_C16 n20_K16 := mkDagCfg n20_B n20_tp (by decide +kernel)
def n20_P : List (List Nat) := [[0]]
def n20_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n20_d4_0 := decStates n20_I wBank 9 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_l4_0 : LevelN true n20_T 4 n20_d4_0 := levelStep_fast (nl := 0) (nx := []) (decHints n20_P 2 [0]) n20_cfg (LevelN_nil true n20_T 3) rfl rfl (by decide +kernel)
def n20_d4 : List (List Nat) := n20_d4_0
theorem n20_l4 : LevelN true n20_T 4 n20_d4 := n20_l4_0
set_option maxHeartbeats 0 in
theorem n20_L : LowN true n20_R n20_T 5 := lowSearch n20_B n20_l4 (by decide +kernel)

def n21_T : Nat := 0x7ac07ac07ac07ac
def n21_R : List Nat := [0,1,2,3]
def n21_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,0,8)]
theorem n21_B : baseOK n21_T n21_R n21_E = true := by decide +kernel
def n21_Z : List SliceD := [(0x3333333333333333,4,[0,3,2],false),(0xaaaaaaaaaaaaaaaa,4,[1,2,3],false),(0x2222222222222222,3,[2,3],false),(0xf0f0f0f0f0f0f0f,4,[1,3,0],false),(0xa0a0a0a0a0a0a0a,3,[1,3],false),(0xcccccccccccccccc,3,[3,2,0],true),(0xff00ff00ff00ff,3,[0,1,2],false)]
set_option maxHeartbeats 0 in
theorem n21_Z_ok : ∀ s ∈ n21_Z, SliceProp true n21_R n21_T s := by
  simp only [n21_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact mkSlice (w := 0) n21_B n5_B n5_L (by decide +kernel)
  · exact mkSlice (w := 1) n21_B n4_B n4_L (by decide +kernel)
  · exact mkSlice (w := 1) n21_B n0_B n0_L (by decide +kernel)
  · exact mkSlice (w := 0) n21_B n7_B n7_L (by decide +kernel)
  · exact mkSlice (w := 1) n21_B n0_B n0_L (by decide +kernel)
  · exact mkSlice (w := 2) n21_B n8_B n8_L (by decide +kernel)
  · exact mkSlice (w := 0) n21_B n8_B n8_L (by decide +kernel)
def n21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[])]
def n21_t : Tabs := (n21_C.map (mkCut true n21_Z),[],[[]],[2,3,5,7,8,9,10],[0,1,4,6,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_tp : TabsP true n21_R n21_T n21_t := mkTabsP (cutsGood n21_Z_ok (by decide +kernel)) (by decide +kernel)
def n21_PM : List Nat := [4,8,0x20,0x80,0x100,0x200,0x400]
def n21_QM : List Nat := [1,2,0x10,0x40,0x800,0x1000,0x2000,0x4000,0x8000]
def n21_C16 := toC16 n21_t.cuts
def n21_K16 := toC16 (n21_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_cfg : DagCfg true n21_R n21_T n21_E n21_t 7 7 511 7 9 512 0x40201008040201 0x7fffffffffffffff n21_PM n21_QM n21_C16 n21_K16 := mkDagCfg n21_B n21_tp (by decide +kernel)
def n21_P : List (List Nat) := [[2,0,3,1,4,5,6,7,8,10,15,11,9,14,13,12],[16]]
def n21_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n21_d3_0 := decStates n21_I wBank 9 2 [0x12f08ce0462a2c]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_l3_0 : LevelN true n21_T 3 n21_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n21_P 1 [0]) n21_cfg (LevelN_nil true n21_T 2) rfl rfl (by decide +kernel)
def n21_d3 : List (List Nat) := n21_d3_0
theorem n21_l3 : LevelN true n21_T 3 n21_d3 := n21_l3_0
def n21_x3 := toC16 n21_d3
set_option maxHeartbeats 0 in
theorem n21_len3 : 2 = n21_d3.length := by decide +kernel
def n21_d4_0 := decStates n21_I wBank 9 10 [0x6370f804545a2a1f,0x3c01119608c79c03,0x4b5c23e020a17050,0x137]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_l4_0 : LevelN true n21_T 4 n21_d4_0 := levelStep_fast (nl := 2) (nx := n21_x3) (decHints n21_P 27 [0x504000405055172,0x515344752e08]) n21_cfg n21_l3 n21_len3 rfl (by decide +kernel)
def n21_d4 : List (List Nat) := n21_d4_0
theorem n21_l4 : LevelN true n21_T 4 n21_d4 := n21_l4_0
def n21_x4 := toC16 n21_d4
set_option maxHeartbeats 0 in
theorem n21_len4 : 10 = n21_d4.length := by decide +kernel
def n21_d5_0 := decStates n21_I wBank 9 9 [0xf9187c923a061f,0x1f060f8047ca03ea,0x47404]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_l5_0 : LevelN true n21_T 5 n21_d5_0 := levelStep_fast (nl := 10) (nx := n21_x4) (decHints n21_P 199 [0x4330332442100136,0xe123e14400043336,0x6155143341e25e01,0x3330022622244222,0x115001125a215905,0x4332442100136115,0x100144000436333,0x2122e1303030b500,0x31e015756115151,0x4111b2525151e153,0x15122343433b2b44,0x4002002226262225,0x1e2111040440404b,0x5855b]) n21_cfg n21_l4 n21_len4 rfl (by decide +kernel)
def n21_d5 : List (List Nat) := n21_d5_0
theorem n21_l5 : LevelN true n21_T 5 n21_d5 := n21_l5_0
def n21_x5 := toC16 n21_d5
set_option maxHeartbeats 0 in
theorem n21_len5 : 9 = n21_d5.length := by decide +kernel
def n21_d6_0 := decStates n21_I wBank 9 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_l6_0 : LevelN true n21_T 6 n21_d6_0 := levelStep_fast (nl := 9) (nx := n21_x5) (decHints n21_P 26 [0x4b13730b34321031,0x1b22b2913b1281a]) n21_cfg n21_l5 n21_len5 rfl (by decide +kernel)
def n21_d6 : List (List Nat) := n21_d6_0
theorem n21_l6 : LevelN true n21_T 6 n21_d6 := n21_l6_0
set_option maxHeartbeats 0 in
theorem n21_L : LowN true n21_R n21_T 7 := lowSearch n21_B n21_l6 (by decide +kernel)

def n22_T : Nat := 0x7f007f007f007f0
def n22_R : List Nat := [0,1,2,3]
def n22_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,0,4),(3,0,8)]
theorem n22_B : baseOK n22_T n22_R n22_E = true := by decide +kernel
def n22_Z : List SliceD := [(0xcccccccccccccccc,4,[2,0,3],false)]
set_option maxHeartbeats 0 in
theorem n22_Z_ok : ∀ s ∈ n22_Z, SliceProp true n22_R n22_T s := by
  simp only [n22_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 2) n22_B n3_B n3_L (by decide +kernel)
def n22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n22_t : Tabs := (n22_C.map (mkCut true n22_Z),[],[[],[0]],[4,5,6,7,8,9,10],[0,1,2,3,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_tp : TabsP true n22_R n22_T n22_t := mkTabsP (cutsGood n22_Z_ok (by decide +kernel)) (by decide +kernel)
def n22_PM : List Nat := [0x10,0x20,0x40,0x80,0x100,0x200,0x400]
def n22_QM : List Nat := [1,2,4,8,0x800,0x1000,0x2000,0x4000,0x8000]
def n22_C16 := toC16 n22_t.cuts
def n22_K16 := toC16 (n22_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_cfg : DagCfg true n22_R n22_T n22_E n22_t 1 1 511 7 9 512 0x40201008040201 0x7fffffffffffffff n22_PM n22_QM n22_C16 n22_K16 := mkDagCfg n22_B n22_tp (by decide +kernel)
def n22_P : List (List Nat) := [[0]]
def n22_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n22_d4_0 := decStates n22_I wBank 9 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_l4_0 : LevelN true n22_T 4 n22_d4_0 := levelStep_fast (nl := 0) (nx := []) (decHints n22_P 2 [0xae0]) n22_cfg (LevelN_nil true n22_T 3) rfl rfl (by decide +kernel)
def n22_d4 : List (List Nat) := n22_d4_0
theorem n22_l4 : LevelN true n22_T 4 n22_d4 := n22_l4_0
set_option maxHeartbeats 0 in
theorem n22_L : LowN true n22_R n22_T 5 := lowSearch n22_B n22_l4 (by decide +kernel)

def n23_T : Nat := 0x8b808b808b808b8
def n23_R : List Nat := [0,1,2,3]
def n23_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
theorem n23_B : baseOK n23_T n23_R n23_E = true := by decide +kernel
def n23_Z : List SliceD := [(0xaaaaaaaaaaaaaaaa,3,[1,2,3],false),(0xff00ff00ff00ff,3,[0,2,1],false)]
set_option maxHeartbeats 0 in
theorem n23_Z_ok : ∀ s ∈ n23_Z, SliceProp true n23_R n23_T s := by
  simp only [n23_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl
  · exact mkSlice (w := 1) n23_B n6_B n6_L (by decide +kernel)
  · exact mkSlice (w := 0) n23_B n8_B n8_L (by decide +kernel)
def n23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def n23_t : Tabs := (n23_C.map (mkCut true n23_Z),[],[[]],[3,4,5,7,11],[0,1,2,6,8,9,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_tp : TabsP true n23_R n23_T n23_t := mkTabsP (cutsGood n23_Z_ok (by decide +kernel)) (by decide +kernel)
def n23_PM : List Nat := [8,0x10,0x20,0x80,0x800]
def n23_QM : List Nat := [1,2,4,0x40,0x100,0x200,0x400,0x1000,0x2000,0x4000,0x8000]
def n23_C16 := toC16 n23_t.cuts
def n23_K16 := toC16 (n23_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_cfg : DagCfg true n23_R n23_T n23_E n23_t 2 2 2047 5 11 2048 0x100200400801 0x7fffffffffffff n23_PM n23_QM n23_C16 n23_K16 := mkDagCfg n23_B n23_tp (by decide +kernel)
def n23_P : List (List Nat) := [[3,0,1,2]]
def n23_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n23_d3_0 := decStates n23_I wBank 9 2 [0x63c0e17]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_l3_0 : LevelN true n23_T 3 n23_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n23_P 0 []) n23_cfg (LevelN_nil true n23_T 2) rfl rfl (by decide +kernel)
def n23_d3 : List (List Nat) := n23_d3_0
theorem n23_l3 : LevelN true n23_T 3 n23_d3 := n23_l3_0
def n23_x3 := toC16 n23_d3
set_option maxHeartbeats 0 in
theorem n23_len3 : 2 = n23_d3.length := by decide +kernel
def n23_d4_0 := decStates n23_I wBank 9 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_l4_0 : LevelN true n23_T 4 n23_d4_0 := levelStep_fast (nl := 2) (nx := n23_x3) (decHints n23_P 4 [0x3210]) n23_cfg n23_l3 n23_len3 rfl (by decide +kernel)
def n23_d4 : List (List Nat) := n23_d4_0
theorem n23_l4 : LevelN true n23_T 4 n23_d4 := n23_l4_0
set_option maxHeartbeats 0 in
theorem n23_L : LowN true n23_R n23_T 5 := lowSearch n23_B n23_l4 (by decide +kernel)

def n24_T : Nat := 0x18b818b818b818b8
def n24_R : List Nat := [0,1,2,3]
def n24_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,5,13)]
theorem n24_B : baseOK n24_T n24_R n24_E = true := by decide +kernel
def n24_Z : List SliceD := [(0xff00ff00ff00ff00,5,[0,1,2],false)]
set_option maxHeartbeats 0 in
theorem n24_Z_ok : ∀ s ∈ n24_Z, SliceProp true n24_R n24_T s := by
  simp only [n24_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 8) n24_B n2_B n2_L (by decide +kernel)
def n24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n24_t : Tabs := (n24_C.map (mkCut true n24_Z),[],[[]],[3,4,5,7,11,12],[0,1,2,6,8,9,10,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_tp : TabsP true n24_R n24_T n24_t := mkTabsP (cutsGood n24_Z_ok (by decide +kernel)) (by decide +kernel)
def n24_PM : List Nat := [8,0x10,0x20,0x80,0x800,0x1000]
def n24_QM : List Nat := [1,2,4,0x40,0x100,0x200,0x400,0x2000,0x4000,0x8000]
def n24_C16 := toC16 n24_t.cuts
def n24_K16 := toC16 (n24_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_cfg : DagCfg true n24_R n24_T n24_E n24_t 1 1 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n24_PM n24_QM n24_C16 n24_K16 := mkDagCfg n24_B n24_tp (by decide +kernel)
def n24_P : List (List Nat) := [[0]]
def n24_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n24_d5_0 := decStates n24_I wBank 9 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_l5_0 : LevelN true n24_T 5 n24_d5_0 := levelStep_fast (nl := 0) (nx := []) (decHints n24_P 2 [0xafe0]) n24_cfg (LevelN_nil true n24_T 4) rfl rfl (by decide +kernel)
def n24_d5 : List (List Nat) := n24_d5_0
theorem n24_l5 : LevelN true n24_T 5 n24_d5 := n24_l5_0
set_option maxHeartbeats 0 in
theorem n24_L : LowN true n24_R n24_T 6 := lowSearch n24_B n24_l5 (by decide +kernel)

def n25_T : Nat := 0x1afa1afa1afa1afa
def n25_R : List Nat := [0,1,2,3]
def n25_E : List (Nat × Nat × Nat) := [(0,0,1),(1,12,14),(2,0,4),(3,5,13)]
theorem n25_B : baseOK n25_T n25_R n25_E = true := by decide +kernel
def n25_Z : List SliceD := [(0xff00ff00ff00ff00,4,[0,1,2],false)]
set_option maxHeartbeats 0 in
theorem n25_Z_ok : ∀ s ∈ n25_Z, SliceProp true n25_R n25_T s := by
  simp only [n25_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 8) n25_B n3_B n3_L (by decide +kernel)
def n25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n25_t : Tabs := (n25_C.map (mkCut true n25_Z),[],[[]],[1,3,4,5,6,7,9,11,12],[0,2,8,10,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_tp : TabsP true n25_R n25_T n25_t := mkTabsP (cutsGood n25_Z_ok (by decide +kernel)) (by decide +kernel)
def n25_PM : List Nat := [2,8,0x10,0x20,0x40,0x80,0x200,0x800,0x1000]
def n25_QM : List Nat := [1,4,0x100,0x400,0x2000,0x4000,0x8000]
def n25_C16 := toC16 n25_t.cuts
def n25_K16 := toC16 (n25_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_cfg : DagCfg true n25_R n25_T n25_E n25_t 1 1 127 9 7 128 0x102040810204081 0x7fffffffffffffff n25_PM n25_QM n25_C16 n25_K16 := mkDagCfg n25_B n25_tp (by decide +kernel)
def n25_P : List (List Nat) := [[0]]
def n25_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n25_d4_0 := decStates n25_I wBank 9 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_l4_0 : LevelN true n25_T 4 n25_d4_0 := levelStep_fast (nl := 0) (nx := []) (decHints n25_P 2 [0x5e0]) n25_cfg (LevelN_nil true n25_T 3) rfl rfl (by decide +kernel)
def n25_d4 : List (List Nat) := n25_d4_0
theorem n25_l4 : LevelN true n25_T 4 n25_d4 := n25_l4_0
set_option maxHeartbeats 0 in
theorem n25_L : LowN true n25_R n25_T 5 := lowSearch n25_B n25_l4 (by decide +kernel)

def n26_T : Nat := 0x1ff01ff01ff01ff0
def n26_R : List Nat := [0,1,2,3]
def n26_E : List (Nat × Nat × Nat) := [(0,12,13),(1,12,14),(2,0,4),(3,0,8)]
theorem n26_B : baseOK n26_T n26_R n26_E = true := by decide +kernel
def n26_Z : List SliceD := [(0x3333333333333333,4,[2,3,0],false)]
set_option maxHeartbeats 0 in
theorem n26_Z_ok : ∀ s ∈ n26_Z, SliceProp true n26_R n26_T s := by
  simp only [n26_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 0) n26_B n7_B n7_L (by decide +kernel)
def n26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n26_t : Tabs := (n26_C.map (mkCut true n26_Z),[],[[],[0],[0,2],[2]],[4,5,6,7,8,9,10,11,12],[0,1,2,3,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_tp : TabsP true n26_R n26_T n26_t := mkTabsP (cutsGood n26_Z_ok (by decide +kernel)) (by decide +kernel)
def n26_PM : List Nat := [0x10,0x20,0x40,0x80,0x100,0x200,0x400,0x800,0x1000]
def n26_QM : List Nat := [1,2,4,8,0x2000,0x4000,0x8000]
def n26_C16 := toC16 n26_t.cuts
def n26_K16 := toC16 (n26_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_cfg : DagCfg true n26_R n26_T n26_E n26_t 1 1 127 9 7 128 0x102040810204081 0x7fffffffffffffff n26_PM n26_QM n26_C16 n26_K16 := mkDagCfg n26_B n26_tp (by decide +kernel)
def n26_P : List (List Nat) := [[0]]
def n26_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n26_d4_0 := decStates n26_I wBank 9 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_l4_0 : LevelN true n26_T 4 n26_d4_0 := levelStep_fast (nl := 0) (nx := []) (decHints n26_P 2 [0xae0]) n26_cfg (LevelN_nil true n26_T 3) rfl rfl (by decide +kernel)
def n26_d4 : List (List Nat) := n26_d4_0
theorem n26_l4 : LevelN true n26_T 4 n26_d4 := n26_l4_0
set_option maxHeartbeats 0 in
theorem n26_L : LowN true n26_R n26_T 5 := lowSearch n26_B n26_l4 (by decide +kernel)

def n27_T : Nat := 0xaaecaaecaaecaaec
def n27_R : List Nat := [0,1,2,3]
def n27_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
theorem n27_B : baseOK n27_T n27_R n27_E = true := by decide +kernel
def n27_Z : List SliceD := []
theorem n27_Z_ok : ∀ s ∈ n27_Z, SliceProp true n27_R n27_T s := by simp [n27_Z]
def n27_C : List (Nat × List (Nat × Nat × Nat)) := []
def n27_t : Tabs := (n27_C.map (mkCut true n27_Z),[],[[]],[2,3,5,6,7,9,11,13,15],[0,1,4,8,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_tp : TabsP true n27_R n27_T n27_t := mkTabsP (cutsGood n27_Z_ok (by decide +kernel)) (by decide +kernel)
def n27_PM : List Nat := [4,8,0x20,0x40,0x80,0x200,0x800,0x2000,0x8000]
def n27_QM : List Nat := [1,2,0x10,0x100,0x400,0x1000,0x4000]
def n27_C16 := toC16 n27_t.cuts
def n27_K16 := toC16 (n27_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_cfg : DagCfg true n27_R n27_T n27_E n27_t 0 0 127 9 7 128 0x102040810204081 0x7fffffffffffffff n27_PM n27_QM n27_C16 n27_K16 := mkDagCfg n27_B n27_tp (by decide +kernel)
def n27_P : List (List Nat) := [[0]]
def n27_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n27_d3_0 := decStates n27_I wBank 9 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_l3_0 : LevelN true n27_T 3 n27_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n27_P 0 []) n27_cfg (LevelN_nil true n27_T 2) rfl rfl (by decide +kernel)
def n27_d3 : List (List Nat) := n27_d3_0
theorem n27_l3 : LevelN true n27_T 3 n27_d3 := n27_l3_0
set_option maxHeartbeats 0 in
theorem n27_L : LowN true n27_R n27_T 4 := lowSearch n27_B n27_l3 (by decide +kernel)

def n28_T : Nat := 0xeac8eac8eac8eac8
def n28_R : List Nat := [0,1,2,3]
def n28_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
theorem n28_B : baseOK n28_T n28_R n28_E = true := by decide +kernel
def n28_Z : List SliceD := []
theorem n28_Z_ok : ∀ s ∈ n28_Z, SliceProp true n28_R n28_T s := by simp [n28_Z]
def n28_C : List (Nat × List (Nat × Nat × Nat)) := []
def n28_t : Tabs := (n28_C.map (mkCut true n28_Z),[],[[],[0,2]],[3,6,7,9,11,13,14,15],[0,1,2,4,5,8,10,12])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_tp : TabsP true n28_R n28_T n28_t := mkTabsP (cutsGood n28_Z_ok (by decide +kernel)) (by decide +kernel)
def n28_PM : List Nat := [8,0x40,0x80,0x200,0x800,0x2000,0x4000,0x8000]
def n28_QM : List Nat := [1,2,4,0x10,0x20,0x100,0x400,0x1000]
def n28_C16 := toC16 n28_t.cuts
def n28_K16 := toC16 (n28_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_cfg : DagCfg true n28_R n28_T n28_E n28_t 0 0 255 8 8 256 0x101010101010101 0xffffffffffffffff n28_PM n28_QM n28_C16 n28_K16 := mkDagCfg n28_B n28_tp (by decide +kernel)
def n28_P : List (List Nat) := [[0]]
def n28_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n28_d3_0 := decStates n28_I wBank 9 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_l3_0 : LevelN true n28_T 3 n28_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n28_P 0 []) n28_cfg (LevelN_nil true n28_T 2) rfl rfl (by decide +kernel)
def n28_d3 : List (List Nat) := n28_d3_0
theorem n28_l3 : LevelN true n28_T 3 n28_d3 := n28_l3_0
set_option maxHeartbeats 0 in
theorem n28_L : LowN true n28_R n28_T 4 := lowSearch n28_B n28_l3 (by decide +kernel)

def n29_T : Nat := 0xeee2eee2eee2eee2
def n29_R : List Nat := [0,1,2,3]
def n29_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,2,6),(3,2,10)]
theorem n29_B : baseOK n29_T n29_R n29_E = true := by decide +kernel
def n29_Z : List SliceD := [(0xff00ff00ff00ff,3,[2,0,1],false)]
set_option maxHeartbeats 0 in
theorem n29_Z_ok : ∀ s ∈ n29_Z, SliceProp true n29_R n29_T s := by
  simp only [n29_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 0) n29_B n8_B n8_L (by decide +kernel)
def n29_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n29_t : Tabs := (n29_C.map (mkCut true n29_Z),[],[[],[2]],[1,5,6,7,9,10,11,13,14,15],[0,2,3,4,8,12])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_tp : TabsP true n29_R n29_T n29_t := mkTabsP (cutsGood n29_Z_ok (by decide +kernel)) (by decide +kernel)
def n29_PM : List Nat := [2,0x20,0x40,0x80,0x200,0x400,0x800,0x2000,0x4000,0x8000]
def n29_QM : List Nat := [1,4,8,0x10,0x100,0x1000]
def n29_C16 := toC16 n29_t.cuts
def n29_K16 := toC16 (n29_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_cfg : DagCfg true n29_R n29_T n29_E n29_t 1 1 63 10 6 64 0x41041041041041 0xfffffffffffffff n29_PM n29_QM n29_C16 n29_K16 := mkDagCfg n29_B n29_tp (by decide +kernel)
def n29_P : List (List Nat) := [[0]]
def n29_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n29_d3_0 := decStates n29_I wBank 9 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l3_0 : LevelN true n29_T 3 n29_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n29_P 1 [0]) n29_cfg (LevelN_nil true n29_T 2) rfl rfl (by decide +kernel)
def n29_d3 : List (List Nat) := n29_d3_0
theorem n29_l3 : LevelN true n29_T 3 n29_d3 := n29_l3_0
set_option maxHeartbeats 0 in
theorem n29_L : LowN true n29_R n29_T 4 := lowSearch n29_B n29_l3 (by decide +kernel)

def n30_T : Nat := 0x6ee000006ee
def n30_R : List Nat := [0,1,2,3,4]
def n30_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,9,13),(3,3,11),(4,1,17)]
theorem n30_B : baseOK n30_T n30_R n30_E = true := by decide +kernel
def n30_Z : List SliceD := [(0xffff0000ffff,5,[0,1,2,3],false)]
set_option maxHeartbeats 0 in
theorem n30_Z_ok : ∀ s ∈ n30_Z, SliceProp true n30_R n30_T s := by
  simp only [n30_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 0) n30_B n20_B n20_L (by decide +kernel)
def n30_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n30_t : Tabs := (n30_C.map (mkCut true n30_Z),[],[[],[0]],[1,2,3,5,6,7,9,10],[0,4,8,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_tp : TabsP true n30_R n30_T n30_t := mkTabsP (cutsGood n30_Z_ok (by decide +kernel)) (by decide +kernel)
def n30_PM : List Nat := [2,4,8,0x20,0x40,0x80,0x200,0x400]
def n30_QM : List Nat := [1,0x10,0x100,0x800,0x1000,0x2000,0x4000,0x8000,0x10000,0x20000,0x40000,0x80000,0x100000,0x200000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n30_C16 := toC16 n30_t.cuts
def n30_K16 := toC16 (n30_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_cfg : DagCfg true n30_R n30_T n30_E n30_t 1 1 16777215 8 24 16777216 0x1000001000001000001000001000001000001000001 0xffffffffffffffffffffffffffffffffffffffffffffffff n30_PM n30_QM n30_C16 n30_K16 := mkDagCfg n30_B n30_tp (by decide +kernel)
def n30_P : List (List Nat) := [[0]]
def n30_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]
def n30_d5_0 := decStates n30_I wBank 9 1 [0x1f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_l5_0 : LevelN true n30_T 5 n30_d5_0 := levelStep_fast (nl := 0) (nx := []) (decHints n30_P 2 [0x7e0]) n30_cfg (LevelN_nil true n30_T 4) rfl rfl (by decide +kernel)
def n30_d5 : List (List Nat) := n30_d5_0
theorem n30_l5 : LevelN true n30_T 5 n30_d5 := n30_l5_0
set_option maxHeartbeats 0 in
theorem n30_L : LowN true n30_R n30_T 6 := lowSearch n30_B n30_l5 (by decide +kernel)

def n31_T : Nat := 0x308b8000308b8
def n31_R : List Nat := [0,1,2,3,4]
def n31_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,4,12),(4,0,16)]
theorem n31_B : baseOK n31_T n31_R n31_E = true := by decide +kernel
def n31_Z : List SliceD := [(0xaaaaaaaaaaaaaaaa,7,[1,2,3,4],false),(0xff00ff00ff00ff,6,[0,2,1,4],false),(0x55005500550055,4,[2,4,1],false),(0x5555555555555555,5,[4,2,1,3],false),(0xa000a000a000a,3,[1,4],false),(0xffff0000ffff,5,[0,1,2,3],false),(0x11001100110011,3,[2,4],false),(0x1111111111111111,4,[4,2,3],false),(0xa0a0a0a0a0a0a0a,4,[1,3,4],false),(0xff000000ff,3,[0,2,1],false),(0x22002200220022,3,[2,4],false),(0xaaaa0000aaaa,3,[1,2,3],false),(0x2222222222222222,4,[4,2,3],false)]
set_option maxHeartbeats 0 in
theorem n31_Z_ok : ∀ s ∈ n31_Z, SliceProp true n31_R n31_T s := by
  simp only [n31_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact mkSlice (w := 1) n31_B n13_B n13_L (by decide +kernel)
  · exact mkSlice (w := 0) n31_B n19_B n19_L (by decide +kernel)
  · exact mkSlice (w := 0) n31_B n1_B n1_L (by decide +kernel)
  · exact mkSlice (w := 0) n31_B n9_B n9_L (by decide +kernel)
  · exact mkSlice (w := 1) n31_B n0_B n0_L (by decide +kernel)
  · exact mkSlice (w := 0) n31_B n23_B n23_L (by decide +kernel)
  · exact mkSlice (w := 0) n31_B n0_B n0_L (by decide +kernel)
  · exact mkSlice (w := 0) n31_B n1_B n1_L (by decide +kernel)
  · exact mkSlice (w := 1) n31_B n3_B n3_L (by decide +kernel)
  · exact mkSlice (w := 0) n31_B n8_B n8_L (by decide +kernel)
  · exact mkSlice (w := 1) n31_B n0_B n0_L (by decide +kernel)
  · exact mkSlice (w := 1) n31_B n6_B n6_L (by decide +kernel)
  · exact mkSlice (w := 1) n31_B n1_B n1_L (by decide +kernel)
def n31_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(5,[(0,0,1)]),(6,[]),(7,[]),(8,[]),(0,[(3,2,3)]),(9,[]),(5,[(2,2,3)]),(0,[(1,1,3),(3,2,4)]),(10,[]),(0,[(1,2,3)]),(11,[]),(0,[(1,1,3)]),(0,[(3,1,3)]),(0,[(1,0,3),(3,1,4)]),(0,[(1,1,3),(1,0,1)]),(0,[(1,1,3),(1,0,4)]),(0,[(3,1,3),(1,0,4)]),(0,[(1,0,1),(3,3,4)]),(0,[(1,0,1),(1,1,3),(3,2,5)]),(0,[(1,1,3),(3,0,4)]),(0,[(1,0,1),(1,1,3),(3,3,4)]),(0,[(1,0,1),(1,1,3),(0,3,4)]),(0,[(1,0,1),(3,0,3)]),(0,[(3,0,3)]),(0,[(1,0,3)]),(0,[(1,0,1),(1,0,3)]),(0,[(1,0,1),(3,3,4),(3,0,3)]),(0,[(3,0,3),(1,1,4),(1,0,1)]),(0,[(3,0,3),(1,1,4)]),(12,[]),(0,[(1,0,3),(3,1,4),(1,0,1)]),(0,[(1,0,1),(2,3,4)]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(1,0,1),(1,3,4)]),(0,[(1,0,1),(0,3,4)])]
def n31_t : Tabs := (n31_C.map (mkCut true n31_Z),[],[[]],[3,4,5,7,11,16,17],[0,1,2,6,8,9,10,12,13,14,15,18,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_tp : TabsP true n31_R n31_T n31_t := mkTabsP (cutsGood n31_Z_ok (by decide +kernel)) (by decide +kernel)
def n31_PM : List Nat := [8,0x10,0x20,0x80,0x800,0x10000,0x20000]
def n31_QM : List Nat := [1,2,4,0x40,0x100,0x200,0x400,0x1000,0x2000,0x4000,0x8000,0x40000,0x80000,0x100000,0x200000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n31_C16 := toC16 n31_t.cuts
def n31_K16 := toC16 (n31_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_cfg : DagCfg true n31_R n31_T n31_E n31_t 42 42 33554431 7 25 33554432 0x40000020000010000008000004000002000001 0x7fffffffffffffffffffffffffffffffffffffffffff n31_PM n31_QM n31_C16 n31_K16 := mkDagCfg n31_B n31_tp (by decide +kernel)
def n31_P : List (List Nat) := [[8,7,9,2,4,3,6,1,0,5,12,11,21,16,30,13],[25,35,116,17,43,49,47,42,44,54,46,53,50,52,57,150],[23,14,48,45,51,55,70,19,56,31,72,76,122,28,20,124],[59,157,158,60,64,61,71,74,152,79,81,138,68,66,62,67],[153,80,78,77,91,90,104,109,144,134,128,129,131,143,149,154],[38,307,119,161,123,156,120,63,69,73,75,82,85,86,92,89],[58,94,95,88,115,110,108,132,130,163,146,171,29,136,100,65],[96,139,142,83,121,101,93,97,98,106,111,107,105,112,113,141],[160,126,133,135,159,145,137,148,147,117,125,103,172,175,174,188],[187,162,99,118,114,151,155,127,140,84,102,166,169,184,189,204],[226,250,251,342,316,344,328,345,36,87,317,308,331,309,306,305],[294,167,173,164,165,168,170,334,322,182,191,183,302,190,193,201],[203,211,212,303,224,225,249,259,256,257,254,260,252,261,185,176],[343,327,349,315,350,179,347,329,181,330,18,37,352,353,351,237],[194,319,341,337,348,246,332,314,283,239,333,321,192,311,346,238],[245,335,312,199,198,205,202,200,206,207,208,217,213,247,214,240],[323,313,219,220,221,227,223,231,230,243,258]]
def n31_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]
def n31_d3_0 := decStates n31_I wBank 9 13 [0x288104a1e8701062,0x11832a32617d464c,0x70c8700e118e055,0x4ac80710f0e001,0x10c0036119880036,0x4c83671950e236,0xe036]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_l3_0 : LevelN true n31_T 3 n31_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n31_P 0 []) n31_cfg (LevelN_nil true n31_T 2) rfl rfl (by decide +kernel)
def n31_d3 : List (List Nat) := n31_d3_0
theorem n31_l3 : LevelN true n31_T 3 n31_d3 := n31_l3_0
def n31_x3 := toC16 n31_d3
set_option maxHeartbeats 0 in
theorem n31_len3 : 13 = n31_d3.length := by decide +kernel
def n31_d4_0 := decStates n31_I wBank 9 122 [0x2cc2560f820c06a,0x7c3a0835064c25c,0x20cc09008741088,0x158140b04198120b,0x220121c041983808,0x64106c048043e08,0x2104201e820d409,0x249408360280002,0x211009008f41088,0x1e016a4238001201,0x11c2ca527004601d,0x68d81c0d11c161a,0x68961f0d12cac5f,0x3034650c8689a3e,0x58344e18068b80a,0xc16733a1c8344e,0xc16a63a00ce65c,0x1d0505c0182c5074,0x38a6000185c1c82,0x39200c0f838e27f,0x1d14e0e2b0001803,0x158ac552b058180e,0xa8c603721580655,0x14c2c0c541d00017,0x2ce81f0594cfe0b,0x1d0ae03059d00619,0x159000b2b030060b,0x2cac2305959ca0b,0xc416567302cac75,0x159520b299881656,0x2a8ac1605958600b,0x7c38530b2a8ac03,0x4ac1c3a1583856,0x159d01c2b39c3856,0x70ac030e159d21c,0x188385618870ac23,0xdc961c238f43853,0x3a8385616870a61c,0x211da37760bdd637,0xc03e5c050300610,0x2acb80177171443b,0xc327401ab0b803,0xc4325c11864b84c,0x130021938988325c,0x1702c192e3bc325c,0x4ac74780f406ad,0x17014000100d0436,0xce8ae019710203,0x210a20c019d0183f,0x30e85c050001803,0x9623350d84656,0x18c6c2d299c55e4b,0x280048318006c01,0x1645a402c98c8055,0x28000c00a050201,0xc0b84a18171e23e,0x12c9c00008c0f020,0x59604e0b1489c72,0x58187404805046c,0xa]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_l4_0 : LevelN true n31_T 4 n31_d4_0 := levelStep_fast (nl := 13) (nx := n31_x3) (decHints n31_P 52 [0xbd6fcbbb4442ab9b,0x113db21622b26cb9,0x49b3cbbb7cbb43fb,0x2c9c9c311ceb0c8c,0x312ab2162b9c1c2c]) n31_cfg n31_l3 n31_len3 rfl (by decide +kernel)
def n31_d4 : List (List Nat) := n31_d4_0
theorem n31_l4 : LevelN true n31_T 4 n31_d4 := n31_l4_0
def n31_x4 := toC16 n31_d4
set_option maxHeartbeats 0 in
theorem n31_len4 : 122 = n31_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def n31_g5 {W : List (List Nat)} (hs : List Nat) := levelStep_fast (Wpart := W) (nl := 122) (nx := n31_x4) hs n31_cfg n31_l4 n31_len4 rfl
def n31_d5_0 := decStates n31_I wBank 9 192 [0x20cba0b4195de43f,0x180b60904180dc19,0x59e65e18980bc1f,0x17800612f074c25e,0x20dc1a7a978a4f4,0x178021d041e8121d,0x1e82e0e041983408,0x15816082f0001c08,0x178000b041d81608,0x1e8121f041b83e08,0x17832082f0005808,0x1d8123d041b89408,0x178a2082f0009808,0x20bc2004178a408,0x20dc0004820dc2e,0x1b81400041b84009,0x2804083b0b81408,0x4107a050081066,0x20f80001020f400,0x1e41201041b01201,0x17416412b8043a41,0x104f24a209743241,0x7c3a5b520fc0001,0xc3a7a2f00c3a7a,0x74bc0111874f401,0x43a7942074b631,0x583a5e18074bc09,0x294bc2d5896d623f,0x5c344f14068ba03,0x13c201a2797c344f,0x68bc030d1786e1a,0x344f048689e23,0x1ac141a27880344f,0x24021a36800021a,0x3dc7ef61f830345d,0x298ae731f82ce657,0x40507c058a0ae0b,0xc507c0f8a0ba03,0x80505d200a0ba00,0x58505c000045079,0x18c0617071d9f03f,0x1cca60e2b8002e0e,0x1e83e0e2d800160e,0x30060e3a000060e,0x1cc9a0e2da141c57,0x24180e3a800180e,0xfc9a552b8581c5e,0x15c2e2a2b9546e55,0xa8ea001516c902a,0x5cce09151741801,0x1ac00030b9b8000b,0x15c2ca82f0000217,0x14cba642995c1453,0x2cae090614cea01,0x2cae001602ce649,0xc16560182cbc19,0x3e416570000c1676,0x15d640b2b95c1657,0x2cae010595cca0b,0x2416572882cae0c,0x15c140b2b8801657,0x1cc14000599c5c0b,0x40b39800020b,0x706e1c1f8043857,0x15c001c2b8243857,0x124ba232f978401c,0x16cfe3f20124ba19,0x1f01403081b85afa,0x17846102f0300610,0x40ae860813cea10,0x40b60a06040ce63,0x17806b32f3ec7e2d,0x7cbc2c0f96c2cb3,0x43e5b1887cbc03,0x16c001f2d8083e5b,0x7cf20c0f974401f,0xf8b6031f1781201,0xb0f8fd1fbf07e01,0x16c0003161e80637,0x3f87c16161789a2c,0x2b07e521b93d563f,0x1f006192e00c325e,0x15d00192f0000619,0x64ba010c9749819,0x4327910064ba09,0x21cf4ff1fab47e00,0x400bc16439780003,0x1c04bc09]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_l5_0 : LevelN true n31_T 5 n31_d5_0 := n31_g5 (decHints n31_P 568 [0xdcb2ac03b23f71f0,0x9b36db0681f1bcb4,0xcfb00ac2bc10f882,0x34310f856fb2b5d8,0x3a6114a11334a331,0xabb4a4433f9ba7c3,0xc60cc8c091f4a344,0xf2c0db52b162bcb9,0x40cdc0920ac2b5a1,0x24bab3856d584b4b,0x2c3b01b0bb122c3c,0xeb7c437c2eb1c10c,0xb4331e11e313664,0xb36eb1063c2b7d64,0x65f2e066fb3c22,0x69119cdc11002ec0,0x8510622db49b6211,0x5d20a1f62fb1e28c,0xf0c1fb1f338d502b,0xd80bc85d1f25020d,0x30f9d20f8ad20f89,0x30a10df643f40f73,0xafc58bd53f48540f,0x3f03f1fcd47be1f4,0x300050f733ddcd36,0xa40b40d360f4b033,0x40b117b113340d44,0x3f002e30d1ed70f7,0xf14ed113fd133347,0xd770f31011ed7780,0xf117b1ea02f83f7f,0x1744101e112f6812,0x18322f1112f4630d,0x475f14a93f1e1218,0x1fcd90ffc042f32f,0x2fa0f39ba3f44bde,0x2f4e6f44b3faa0f4,0x72f90f0ada462f45,0x4d3f182f44c3fbb4,0xdf146847c8ad82f,0xf04ff3fe3f42aa81,0xab85f14fa2f30f92,0x74b0f95fb2f24f1c,0x21b30fb0fc0f34f7,0x1d30dd0480f72a5f,0xb5f51b1d344f3d0f,0xdd041d130a5f0405,0x882f8779dd6f8600,0x40d6f9c70f79db0f,0x4f1103d02d5b043f,0x2880055061b65,0xc5f58064f581122b,0xbe0ffcd5f1b74f1b,0xf1345b842ff0f0d,0xf2c820f01f82c2ff,0xf58c2f220f11f8d2,0x5b8080681f30a84]) (by decide +kernel)
def n31_d5_1 := decStates n31_I wBank 9 135 [0x1f0e8032f408065e,0x17894032f000ae03,0xcbc65019788003,0x2d0065e8180cbc4d,0x98033b160065e,0x178a2032f0fc065e,0xcbcb001978a403,0xb8065e1000cbcb5,0x198065605000066e,0x178067a050080676,0xcf4000080cf400,0xcf858019700002,0x1d0000c019f01201,0x17800802f0281803,0x1020a5e538f89504,0x2d8b8585b178e83e,0x465e2588cbc58,0x2233d080465e,0xea5e04804467c,0x17800312f0f4625e,0x1781201189f04031,0x15cba20311780062,0x220b6000095cf220,0xfc00a92dac87e00,0x15e0e3f100f4b706,0x13e143f848fc9b08,0x42c7e360095c404b,0xfc410c2b8809857,0x2047f0f1fc387f0d,0xfe223f880fd5c3f,0x4507e711fc4c7f12,0x15c1252278010c4f,0xfcae003195c0115,0x1441857012dcae0c,0x289057050001867,0x16c5aaf2d801085b,0x194b6711696c002d,0x89a5b00934b601,0x62c5b00004966b,0x26b001300273,0x47300120b60a,0x128ba0a00008c60a,0x50a5d04a20ba09,0x1e418402e804805d,0x174122d2e824023d,0x1741201259b41317,0x4bab8009740318,0x30ba0a06004ea64,0x24c65504920ba20,0x245a59050241875,0x240279000300279,0x4605c000c0bc00,0xf82d192f024605c,0x5045e0b178bcb4,0x4bc1600979043e,0x2c5e0b008bc72,0x17814162f2d42c5e,0x172363e390fa3416,0x2c0c]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_l5_1 : LevelN true n31_T 5 n31_d5_1 := n31_g5 (decHints n31_P 512 [0xb64f02b22a0f15b2,0x62e5f35b083f35b4,0x73f44f4bf0f1228,0x81f5b51b54f4bc5f,0x35b5bf5f35b85b05,0xf121f4b84f0a2f,0x600f366624466223,0x2300f11062235602,0x321fed62d0441e62,0xf2e3e2f313fc190f,0x32f3330011441d21,0x60f3113353538882,0x666f1fd0f5588836,0x294f52441e62282,0xb62f301f03a4ff2f,0xf010f2f2f3f301f2,0xc3f3d2f0672f320a,0x311f062024f3d2f2,0x223f034f311f8d3f,0xc85275f77b785116,0xb1f85a7a7b95f4d0,0x8531f2ba4fb4f92f,0x3f857b4371f4377b,0xa850d5f70750f586,0x87b857b77b7857b,0x73f61044fa144782,0x864c1174c141f21f,0xf106d4f1c4f04041,0x18120df604e4f1d4,0x231f2bf2fb10df76,0xb14c41f410bc2f41,0x400f676eb4164c10,0x2624267471144c33,0x82161262182ac727,0x1322120022e0dc73,0xe06b0617340f441f,0x1e06b010731006b1,0x210623c141f2006b,0x4f00033f32b06d7d,0xd5d7d111e022000f,0x91f6d64e01110f6,0x68d5566442868060,0xb2b1e02b055565f0,0x4f026d1f60011882,0xf0a3f3e0f082bc9,0x5882e3e2f8d05f3e,0x3e2f03fd35588005,0x331e122f3]) (by decide +kernel)
def n31_d5 : List (List Nat) := (n31_d5_0 ++ n31_d5_1)
theorem n31_l5 : LevelN true n31_T 5 n31_d5 := (LevelN_append n31_l5_0 n31_l5_1)
def n31_x5 := toC16 n31_d5
set_option maxHeartbeats 0 in
theorem n31_len5 : 327 = n31_d5.length := by decide +kernel
def n31_d6_0 := decStates n31_I wBank 9 150 [0xf812602f801065f,0x38105e0e820bc61,0x13858082f05c104e,0x20bd1c041786e08,0x8105e00820bd1d,0x17800082f024105e,0x209c09041381408,0x825f0e904be0a,0x17c061d2f004825d,0x68be010e96c121d,0x17020282f8687e01,0xa0ba001417c0628,0x5c1c57048a0ba01,0x17c060e2f0dc1c5f,0x38b60c0715c120e,0x178543f008a8be00,0x5c9e010b97c0617,0xfc12532f94c7e00,0x15c16370002cbe0b,0x2247c012f97c000b,0x17400492f840925f,0xc205e8f0f41249,0x13c18102f804205f,0x243e5f0f8fc1410,0xdc585f8f8f87c3f,0x16c122c2f80c585e,0xc6e5e900ec002c,0xfc04372f8046e5f,0x17a423f00064be19,0xcbc03911780687,0x4065e2f00cbc32,0x1782c032f008065e,0xcbc00019781203,0xfa463e0600cb80a,0xf802232f19c7d24,0xc47c751f4947c23,0xfc00572f824625e,0x1007e851fa207e4a,0x2107e091e97e4c3b,0x17c9a3f328fc5a3f,0x17d723f2c0fc024b,0x4be090097c9001,0x28025f10004be00,0x2dc7e3f1f8009857,0xfc12022f800185f,0x2187e511fae07e48,0x125f938fca43f,0x17c14092f880125f,0xbe200017cc809,0x17c403f17000be0a,0x1907e2e0517cc80a,0x18c6e0a0013c5c3f,0x1986e0a0615e5037,0x2e4762d1d8280457,0xf400022d800025b,0x24025d06004ba58,0x587c301f024185d]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_l6_0 : LevelN true n31_T 6 n31_d6_0 := levelStep_fast (nl := 327) (nx := n31_x5) (decHints n31_P 3782 [0xb01b07f4631dff6f,0xc1b27f17f03b9b1d,0x3b7e5055fb22bb8,0xab1c61e33e03e31e,0x22b72fab85853e36,0xb23243660243f022,0x44962262490c2eb8,0x33011022e3133535,0x231131116210f632,0xe3433dca33323c33,0x139346963e15e312,0x7d0df2053dc5e31e,0x63113000223e0505,0x2c1f111e02062d1f,0xe1969609ce090011,0x5552525051e15e03,0x22b68861e3553e02,0xe025532525550533,0x3368861e32b2b553,0xdf050505001af1e0,0x20200020661df561,0x70f111e0fd60f001,0x13116acbc63113eb,0x1110101123353533,0xf0d3234ed333233,0xb02af1e064bd6338,0x1060f83b8585053,0x2bc290cfc960962e,0x3af1c0013131e1ad,0xc1f70f8585222b2b,0x9623ced9d0bc09fc,0xf3bd340f39cd6662,0x85433313225d8d52,0xd430d10101e13185,0x63961e30b2bd294c,0x83b800801fe033,0x20f1e192e012e0fd,0x312e33e130f8ce1f,0x13331331e183389e,0xb4f1f433380f333e,0x2b3f2ab205c09330,0x2f6f21c9902f012f,0x3f19e5f022f201b0,0x1451df0200021e08,0x110006b6b000ec00,0xdf511661102f22f,0x324366024af052ae,0xfab53f242f228b2,0xb0017f622624442a,0x82f262f232f0c021,0xd211541df2020200,0x22eb2290f1e2a0f3,0x2020664402f62f44,0xf3f24f5ce3f5c602,0x5885c8552cf5fc0f,0xcb921df760020220,0xfac5c5c14f1bc0f7,0x5fb2fb0f04f33f34,0xf602d0df0a3fa2f0,0x3833b1f091f3425a,0x4f9e31e03033e038,0xaf1e3b1f41d44e36,0x4f1dc21df037f026,0x40222e071f704df,0x4433030007af1,0xaf033f4d774f4f11,0x6b00b06010009af8,0x7793f4d6b3303000,0xa444a477444ba400,0x334f0f77444aa84f,0x4401fa41e1dca343,0xa7223f32625e0df6,0xaf63233011053351,0x3111363f1e31362a,0xf3274f332333e0f,0x1a21df247f20baff,0x33d2f7c2f200f123,0x34caf00140770140,0x114114113313e0f1,0x14b4f1141100f771,0x4f0b26262422dafa,0x444114b4f333c227,0x202211f774701fa,0x851d0f11f2f41471,0xd0f7100017711758,0xe141e16cb031df61,0x1f14a4f11411d4f2,0x1105533801df3652,0xe36311e3626eaf60,0x23363631ff0f3112,0xdf657f620bf0faf0,0x621f74c111434321,0x31f4449262694a3f,0x6601f1e41144c334,0x271175885c4f7747,0x7150f292f021df,0xf3e141f1116c1117,0xfb5f6c117601ddd2,0x4fc11df058851150,0x4f7227415f76470e,0xe471f67f452f3e49,0x1f25f72462a403f3,0x444b415f4c4f77f1,0x7f465f7b87f85f4b,0xb454f4b44a7fa4a9,0x5d4b4b44b1e44b44,0x83f16fa4a1f06f44,0x444c4fa11fa44b4a,0x44b44b8d4b4b81f7,0x47d9bb7fe2f6d35f,0xbd7fc7f0244aaa4a,0x2e5f5f62be7f0af1,0xe01e31e058587e50,0x60cc01e362261e31,0x22026f026f7f41bf,0x2901b0907f42bf3d,0xbf10ec0a1f1208f0,0xe06b0251df060003,0x20cfe011221126b3,0xf651e162261e1000,0xbf05566a01dfbe0d,0x2266365bf38b6064,0x655f6266b1f45f66,0x6f2061b03d0c7f02,0x77bf06bf3405f623,0x38f228f45f1618f1,0xf447676491133943,0x885662244438f455,0xb21df71b46f06905,0xdcccc8bf6006792f,0xbbf93fabf9bf48fa,0xf30f26082f58fc2f,0x5885fb46fdbfcccb,0x764740b00be11df0,0x44fbf0b44ebf6776,0x58587e502e540b4,0x369961e33e01e31e,0x260cf02d625b63e,0x251f020068f21cf,0xf1e0622cf6311300,0xf1168f001002003c,0x21b6927fec03b278,0x6243d2229bf22009,0xc1f2278fd11df26,0x15e0226d1141441e,0x1e18e029e062261e,0x3113264cf6063b06,0x600168f1e062e0,0x2d261b62d7fec02,0x6cf25cf32b0f602d,0xdf8885b514688f67,0xf706901b56f55ed0,0xcf5b02207e4fd21d,0x8f98f9d0e5b8cf7,0xf062601df2e5fa8f,0x57dbcfdb56facf9c,0x21df210b5518880b,0x10177710711720b2,0x852110b3e10b11,0x5628f0df61e3558,0xdcf1e3005ccf5525,0x61f0df680083b562,0x335556505551e32,0x5361df62f0df5220,0x60fcf6ecf066656,0x366df0df46326446,0x2525552056662663,0x330808005461df53,0x61e342fff0df3355,0xf22000200675fb8f,0xc8f012021e0761d,0xf63113a0fd8f1100,0xdf35353313614f66,0x3233101033113961,0x76f63f8f234e8f33,0x35ccf5461df50564,0x80800336562e535,0x551e34c0df2b8f2,0xf13f8e0df1e03b00,0xf266f26061e010c8,0xfff0df220013138b,0xdf5b8f51ca61dfdc,0xf01d09f78fd8f9e0,0xf9cf7cf066f0ce0d,0x9f66626274fe8f8c,0xf376f34f0df331f1,0xf333132254f81f94,0x29f313535333c61d,0xf19f3f8f10101133,0x636333ebf276f255,0xf4e3071df331be3,0x3345f409f41e13e,0x555851e133329f33,0xe01e31e058587e58,0x555851e369961e31,0xe01e31e055527e58,0xe502e51e31e21e31,0xe31e01e31e058587,0x200021e03e362961,0xdf012021e0861df8,0x90f011df11000111,0x3ff01dfd01df3113,0x1df7e582e585e7fe,0xe31e03e31e0555e6,0xe51e336f2e01df21,0x1e31e058587e502,0x55851e364961e31e,0x1e0555f61df7e585,0x4211df41e31e01e3,0xb7e58555851e328f,0x1e31e03e31e05553,0x1e3632f411df6,0x10611df83b1e03b,0xb511df311df6061e,0x9ce0df001313cbfb,0xf10911dfa11df5b2,0x85701df51e24afe2,0x17f441e243f28285,0x5c1b07447600212f,0x2118285851521e10,0x7711baf112111211,0x6e6f47f671177010,0x6c858515112daf11,0xf263e1faf61e1918,0x107717117239f57,0x5610df4bf1984f17,0x98610df8585901df,0x691f6bf26fc7f669,0x67c5f18f70cc1b06,0x2e026e025e099600,0x20f1e11e21e1ae02,0xfcc051df092311df,0x6b8585051e02f11d,0xff6f1100014e06b8,0xe01165c1b67117b3,0x8af07072e0485853,0x175af46af41e1000,0x854eaf6c3f37f671,0xdf057f040bf9485,0x497f474661e4668d,0x20df4cf49722774b,0x1b01cfd7f9985852,0xf6623f5cf66995b0,0xf44fd5f88f77121d,0xdf02920df0220773,0xdf20351df022bd01,0x421df1521df5c441,0x1df52e2fcfecf26,0xe4661e292828585b,0x6744729020269961,0x96e0985853e0600,0x226711769961e100,0x7d0f1e1420414116,0xf20002003b0ecc8f,0x1df2621b204f948,0x1b0b2f9298f0222e,0xf01df820df06f160,0xf421df48f98f201b,0xf159f143449f16c0,0x9796ffbf269f1086,0xf0df0bcb61f0ba2f,0x641df434340f1e44,0x2e4bcf1721df1444,0xbf444b4b4440b40b,0x18f047bf94858545,0x772e6494747440b0,0x17172e1918585116,0x10b288f216cf1191,0x2211df09f0770616,0x9f2b6fb4f0a6f79f,0x231e4f161f167f78,0x2f461f4bbf20c6f1,0x1e14848585151e19,0x14b6f1114111c6f4,0x695f61f6196fd0f,0xe07af85850006b00,0x13c0df237f207072,0x510f22aaf0017171,0xd0df047f04caf858,0x7447a44467271e2a,0x6b000224ba7f4,0xf07f114e01008585,0xcf001717cc21b6f7,0x2859c58285d1f222,0x225b01b00cf27f2,0x200022474744602,0x2e2115e020858500,0x411dffc001717116,0x16f158f2a8f099f2,0x1b511dfe1f201b0,0x9f146ff11dfa8f3b,0xd70b0b9f431204fa,0x10b3b06c1170171d,0x11df2711df71150f,0x4b7f721df58f56f9,0x4c9fcd40b2f4b0df,0xb724703f7940b29,0xc1b1b66f744b15f4,0x6f81b8585811df5b,0xdf746fcc56f5b4da,0xd9f1b0df761f7821,0xb1431c0f5c2b0df,0x12403f0b4f1f01dd,0x86c8585151116c11,0xdf261f20b1e186f,0x5bd4476f1150f11d,0xb44e0df061f0858,0x9f33419f444b15f4,0x444e9f4411489f46,0x729477f7470b2429,0x3bfae06bde0727,0x1e11bf42bf41e10,0x9961e10009ae09de,0x6c3111329f131e16,0x1b9f177159f33113,0x8f89f196f0b01011,0xf277600106111443,0x1e26922269e2df0d,0x2292261e269961e4,0xd343334f8f644626,0xf47711496f1180f0,0x64640b24244e9fc9,0xfae06bde07762242,0x1dfe31df1e10009a,0xde01e1ab0dfd3f04,0x169961e10009ae09,0x11df3d3d22d8f3e,0x4f79f220070f3d3d,0xcf0a11df022f99ff,0x3f96441dfa4fb6fa,0x1df14c69f600906f,0xed44e8f2235f1164,0x9fc9f422114b6f33,0x747646425f74744e,0x2265e2c01df4e267,0x61e46229265e2692,0x43313006446699,0x21114111001421e1,0x727717f2f71479f1,0x186f159f0034fa6f,0x60f0ec0ec111df00,0x11002ec22611dffd,0xdbf2051df262f99f,0x624f6351dfd4fc6f,0x111e041f86f62292,0xf16c33131106c0,0x1b9f00abfa6f1c6f,0x677176111b5f717,0x81e0300033e05550,0x30030001af1e0808,0xf2b31131e02af000,0xdf01131132b72f3a,0xf0071df133cf0761,0x803b806003b00364,0x61df6363f961df36,0xcb61df261df653fa,0xf363c61df35c0df7,0x555a5f3d61d]) n31_cfg n31_l5 n31_len5 rfl (by decide +kernel)
def n31_d6 : List (List Nat) := n31_d6_0
theorem n31_l6 : LevelN true n31_T 6 n31_d6 := n31_l6_0
def n31_x6 := toC16 n31_d6
set_option maxHeartbeats 0 in
theorem n31_len6 : 150 = n31_d6.length := by decide +kernel
def n31_d7_0 := decStates n31_I wBank 9 20 [0xfc3a3f208fc103e,0x1247e171f8387e28,0xf86e3f160fc203f,0xc87f291fae87e03,0xfc043f060fc023f,0xa1f8007e09]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_l7_0 : LevelN true n31_T 7 n31_d7_0 := levelStep_fast (nl := 150) (nx := n31_x6) (decHints n31_P 1401 [0x51c59c528f050db5,0x30137c02c0888353,0x93fb0c3ab903ceb0,0xbb9352fdc398cac,0xf3e050880080db50,0x70001070200044,0x12e0ad2e06bde03b,0x3e195d8d91e196e0,0x2284f20252828252,0x8b2272224271e202,0x229d2228cde230f2,0xe242295dc1f91e42,0x777538080531e496,0x63f21e0e7f73f1e0,0x33900094f000707,0x31e703030033010f,0x777000bc1e036b0,0x1f41e7000bd00777,0x538282531e740f4d,0x2721e7012223f201,0x2131cd3922254f22,0x2fb32231e7233233,0x1f17770d77211211,0xf227772777e1f1f,0x6889453fc2e72228,0x196b4f901d2f5938,0x1e797249621f9260,0x4343a00df13160f3,0xfd16bb93394331e7,0xfc1e76119111e741,0x777977796402f967,0x7051f2e050808050,0x771e01b0df100,0x720df5e0900081f,0x3f2e010026e06b7e,0x190f232f23e1000b,0x5f592b868892561e,0x68b99099600f906c,0xff9f226749641f97,0x4241e2f9f2f9f272,0x290f53f2692b9262,0x42426996440fc3f4,0x964d3f969229926,0xf2264f5208288225,0x2227122427100051,0x2000b0f0922265f,0x27c0220101020020,0x14f010102002200,0x22e3f2211221105f,0x868813f2d5041412,0xd0f9263b99f4f590,0xe07196b5f9712996,0x2d02d013f000b2f1,0xab90013f2d001010,0x900101005f0c0f06,0x69961e1fa2f19009,0x595f5e4f58886191,0x92fdb5f7fb1f5353,0x10f04d13b0f085f0,0x3cd71f3b2f093f03,0xf391f372f30f1d7b,0xe02de08050805060,0xe2f0007000107025,0x1e23e19e02009000,0xf5f0508080501e1,0xe008fd4f7e09de08,0x2b0df1007004f21,0x1e097e013f00771e,0x1e27b23e169961e1,0xe286a0f252828256,0xdf2f2f2066922265,0x1e42e2662f202ab0,0xb0df422762226996,0x2293e29267722264,0xf2002085f0644626,0xf0f5020020051f51,0x10851f82508201f,0x20020022c051f201,0xf31f01bc055f102e,0x12411000c0fad045,0xf7153f9d226f4c21,0xf9a4f71ed70f7dc4,0x1942f20f43f03fa5,0x3103304d133fd1dd,0x8111f153701e7131,0xf101136c13818153,0x6f102e701e711055,0x17d11170d1e71103,0x77077c3f4a1f4112,0x911135f111777a9f,0xe7233233413171f3,0x20c3423825382531,0x17d4011e7211411,0x2e721e7a2f16d144,0xd9f7727744239f42,0x3f0944425f444777,0x10103b03b03b0009,0x503b3ceb003b3b00,0x3b83b5083bc2f74f,0x14fb3f045f31f08,0x999009001bd036f1,0xf87f91f1f6d1913f,0x29b03f97f2d5f9c1,0x7f719106f175f33f,0xb00083fe5f7135f6,0x24241e28b28b21d8,0xb8258b2ac8b8b28b,0x3f232f26f4c28258,0x98d87f94d1fa1f4e,0x24f0cb03fa7f0e0f,0x922480f239f42f3f,0x2f9449f16f42e922,0xf7425fb7f750f740,0xf3222e6f82f12f22,0xe74343f00df13191,0x52fdc33f00df4331,0x7741dd1845384534,0x191106f11777a9f,0xf7734f0b0135f15f,0x3f9449f16f4777d9,0xa3f0b2425f77f24d,0x77797793e7]) n31_cfg n31_l6 n31_len6 rfl (by decide +kernel)
def n31_d7 : List (List Nat) := n31_d7_0
theorem n31_l7 : LevelN true n31_T 7 n31_d7 := n31_l7_0
def n31_x7 := toC16 n31_d7
set_option maxHeartbeats 0 in
theorem n31_len7 : 20 = n31_d7.length := by decide +kernel
def n31_d8_0 := decStates n31_I wBank 9 1 [0x1f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_l8_0 : LevelN true n31_T 8 n31_d8_0 := levelStep_fast (nl := 20) (nx := n31_x7) (decHints n31_P 30 [0xc7cdc0c8cbde82c8,0x79c9b5deb78c3c71,0xd7abdb8dac7fb52f,0xbb7a]) n31_cfg n31_l7 n31_len7 rfl (by decide +kernel)
def n31_d8 : List (List Nat) := n31_d8_0
theorem n31_l8 : LevelN true n31_T 8 n31_d8 := n31_l8_0
set_option maxHeartbeats 0 in
theorem n31_L : LowN true n31_R n31_T 9 := lowSearch n31_B n31_l8 (by decide +kernel)

def n32_T : Nat := 0x3404a0003404a
def n32_R : List Nat := [0,1,2,3,4]
def n32_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,1,9),(4,0,16)]
theorem n32_B : baseOK n32_T n32_R n32_E = true := by decide +kernel
def n32_Z : List SliceD := [(0xff00ff00ff00ff,7,[1,0,4,2],false)]
set_option maxHeartbeats 0 in
theorem n32_Z_ok : ∀ s ∈ n32_Z, SliceProp true n32_R n32_T s := by
  simp only [n32_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 0) n32_B n16_B n16_L (by decide +kernel)
def n32_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n32_t : Tabs := (n32_C.map (mkCut true n32_Z),[],[[]],[1,3,6,14,16,17],[0,2,4,5,7,8,9,10,11,12,13,15,18,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_tp : TabsP true n32_R n32_T n32_t := mkTabsP (cutsGood n32_Z_ok (by decide +kernel)) (by decide +kernel)
def n32_PM : List Nat := [2,8,0x40,0x4000,0x10000,0x20000]
def n32_QM : List Nat := [1,4,0x10,0x20,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x8000,0x40000,0x80000,0x100000,0x200000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n32_C16 := toC16 n32_t.cuts
def n32_K16 := toC16 (n32_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_cfg : DagCfg true n32_R n32_T n32_E n32_t 1 1 67108863 6 26 67108864 0x400000100000040000010000004000001 0xfffffffffffffffffffffffffffffffffffffff n32_PM n32_QM n32_C16 n32_K16 := mkDagCfg n32_B n32_tp (by decide +kernel)
def n32_P : List (List Nat) := [[0]]
def n32_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]
def n32_d7_0 := decStates n32_I wBank 9 1 [0x1f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_l7_0 : LevelN true n32_T 7 n32_d7_0 := levelStep_fast (nl := 0) (nx := []) (decHints n32_P 2 [0x1afe0]) n32_cfg (LevelN_nil true n32_T 6) rfl rfl (by decide +kernel)
def n32_d7 : List (List Nat) := n32_d7_0
theorem n32_l7 : LevelN true n32_T 7 n32_d7 := n32_l7_0
set_option maxHeartbeats 0 in
theorem n32_L : LowN true n32_R n32_T 8 := lowSearch n32_B n32_l7 (by decide +kernel)

def n33_T : Nat := 0x733f0000733f0
def n33_R : List Nat := [0,1,2,3,4]
def n33_E : List (Nat × Nat × Nat) := [(0,18,19),(1,8,10),(2,0,4),(3,0,8),(4,0,16)]
theorem n33_B : baseOK n33_T n33_R n33_E = true := by decide +kernel
def n33_Z : List SliceD := [(0xaaaaaaaaaaaaaaaa,7,[2,3,1,4],false)]
set_option maxHeartbeats 0 in
theorem n33_Z_ok : ∀ s ∈ n33_Z, SliceProp true n33_R n33_T s := by
  simp only [n33_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 1) n33_B n13_B n13_L (by decide +kernel)
def n33_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n33_t : Tabs := (n33_C.map (mkCut true n33_Z),[],[[]],[4,5,6,7,8,9,12,13,16,17,18],[0,1,2,3,10,11,14,15,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_tp : TabsP true n33_R n33_T n33_t := mkTabsP (cutsGood n33_Z_ok (by decide +kernel)) (by decide +kernel)
def n33_PM : List Nat := [0x10,0x20,0x40,0x80,0x100,0x200,0x1000,0x2000,0x10000,0x20000,0x40000]
def n33_QM : List Nat := [1,2,4,8,0x400,0x800,0x4000,0x8000,0x80000,0x100000,0x200000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n33_C16 := toC16 n33_t.cuts
def n33_K16 := toC16 (n33_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_cfg : DagCfg true n33_R n33_T n33_E n33_t 1 1 2097151 11 21 2097152 0x40000200001000008000040000200001000008000040000200001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffff n33_PM n33_QM n33_C16 n33_K16 := mkDagCfg n33_B n33_tp (by decide +kernel)
def n33_P : List (List Nat) := [[0]]
def n33_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]
def n33_d7_0 := decStates n33_I wBank 9 1 [0x1f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_l7_0 : LevelN true n33_T 7 n33_d7_0 := levelStep_fast (nl := 0) (nx := []) (decHints n33_P 2 [0x20fe0]) n33_cfg (LevelN_nil true n33_T 6) rfl rfl (by decide +kernel)
def n33_d7 : List (List Nat) := n33_d7_0
theorem n33_l7 : LevelN true n33_T 7 n33_d7 := n33_l7_0
set_option maxHeartbeats 0 in
theorem n33_L : LowN true n33_R n33_T 8 := lowSearch n33_B n33_l7 (by decide +kernel)

def n34_T : Nat := 0x1faaf0001faaf0
def n34_R : List Nat := [0,1,2,3,4]
def n34_E : List (Nat × Nat × Nat) := [(0,8,9),(1,20,22),(2,0,4),(3,1,9),(4,0,16)]
theorem n34_B : baseOK n34_T n34_R n34_E = true := by decide +kernel
def n34_Z : List SliceD := [(0x3333333333333333,7,[0,2,3,4],false)]
set_option maxHeartbeats 0 in
theorem n34_Z_ok : ∀ s ∈ n34_Z, SliceProp true n34_R n34_T s := by
  simp only [n34_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 0) n34_B n21_B n21_L (by decide +kernel)
def n34_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n34_t : Tabs := (n34_C.map (mkCut true n34_Z),[],[[]],[4,5,6,7,9,11,13,15,16,17,18,19,20],[0,1,2,3,8,10,12,14,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_tp : TabsP true n34_R n34_T n34_t := mkTabsP (cutsGood n34_Z_ok (by decide +kernel)) (by decide +kernel)
def n34_PM : List Nat := [0x10,0x20,0x40,0x80,0x200,0x800,0x2000,0x8000,0x10000,0x20000,0x40000,0x80000,0x100000]
def n34_QM : List Nat := [1,2,4,8,0x100,0x400,0x1000,0x4000,0x200000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n34_C16 := toC16 n34_t.cuts
def n34_K16 := toC16 (n34_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_cfg : DagCfg true n34_R n34_T n34_E n34_t 1 1 524287 13 19 524288 0x1000020000400008000100002000040000800010000200004000080001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n34_PM n34_QM n34_C16 n34_K16 := mkDagCfg n34_B n34_tp (by decide +kernel)
def n34_P : List (List Nat) := [[0]]
def n34_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]
def n34_d7_0 := decStates n34_I wBank 9 1 [0x1f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_l7_0 : LevelN true n34_T 7 n34_d7_0 := levelStep_fast (nl := 0) (nx := []) (decHints n34_P 2 [0x20fe0]) n34_cfg (LevelN_nil true n34_T 6) rfl rfl (by decide +kernel)
def n34_d7 : List (List Nat) := n34_d7_0
theorem n34_l7 : LevelN true n34_T 7 n34_d7 := n34_l7_0
set_option maxHeartbeats 0 in
theorem n34_L : LowN true n34_R n34_T 8 := lowSearch n34_B n34_l7 (by decide +kernel)

def n35_T : Nat := 0x2a5f70002a5f70
def n35_R : List Nat := [0,1,2,3,4]
def n35_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,0,4),(3,0,8),(4,1,17)]
theorem n35_B : baseOK n35_T n35_R n35_E = true := by decide +kernel
def n35_Z : List SliceD := [(0x3333333333333333,7,[0,2,4,3],false),(0xcccccccccccccccc,7,[0,3,2,4],false),(0xaaaaaaaaaaaaaaaa,6,[4,1,3,2],false),(0xff00ff00ff00ff,6,[0,4,2,1],false),(0xffff0000ffff,5,[3,1,2,0],false),(0xaaaa0000aaaa,4,[3,1,2],false),(0x303030303030303,4,[0,3,4],false),(0x333300003333,4,[2,3,0],false),(0xcc00cc00cc00cc,5,[4,0,2],false),(0xf0f0f0f0f0f0f0f0,4,[4,0,1,3],true),(0xf000f000f000f0,3,[1,4,0],true),(0x222200002222,3,[2,3],false),(0x3030303030303030,3,[3,4,0],true),(0xaa00aa00aa00aa,3,[4,2,1],false),(0x202020202020202,3,[3,4],false),(0xc0c0c0c0c0c0c0c,4,[0,3,4],false),(0x808080808080808,3,[3,4],false)]
set_option maxHeartbeats 0 in
theorem n35_Z_ok : ∀ s ∈ n35_Z, SliceProp true n35_R n35_T s := by
  simp only [n35_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact mkSlice (w := 0) n35_B n21_B n21_L (by decide +kernel)
  · exact mkSlice (w := 2) n35_B n16_B n16_L (by decide +kernel)
  · exact mkSlice (w := 1) n35_B n17_B n17_L (by decide +kernel)
  · exact mkSlice (w := 0) n35_B n24_B n24_L (by decide +kernel)
  · exact mkSlice (w := 0) n35_B n25_B n25_L (by decide +kernel)
  · exact mkSlice (w := 1) n35_B n3_B n3_L (by decide +kernel)
  · exact mkSlice (w := 0) n35_B n5_B n5_L (by decide +kernel)
  · exact mkSlice (w := 0) n35_B n7_B n7_L (by decide +kernel)
  · exact mkSlice (w := 2) n35_B n2_B n2_L (by decide +kernel)
  · exact mkSlice (w := 4) n35_B n29_B n29_L (by decide +kernel)
  · exact mkSlice (w := 4) n35_B n8_B n8_L (by decide +kernel)
  · exact mkSlice (w := 1) n35_B n0_B n0_L (by decide +kernel)
  · exact mkSlice (w := 4) n35_B n8_B n8_L (by decide +kernel)
  · exact mkSlice (w := 1) n35_B n6_B n6_L (by decide +kernel)
  · exact mkSlice (w := 1) n35_B n0_B n0_L (by decide +kernel)
  · exact mkSlice (w := 2) n35_B n5_B n5_L (by decide +kernel)
  · exact mkSlice (w := 3) n35_B n0_B n0_L (by decide +kernel)
def n35_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(8,[(1,0,2),(0,1,3)]),(0,[(1,2,3)]),(12,[]),(8,[(2,0,2)]),(8,[(1,0,2)]),(3,[(3,1,2)]),(13,[]),(8,[(3,0,1)]),(0,[(1,2,3),(0,0,4)]),(3,[(0,0,1)]),(8,[(0,0,1)]),(14,[]),(0,[(1,1,2)]),(15,[]),(1,[(3,2,3)]),(0,[(2,1,2)]),(3,[(0,1,2)]),(1,[(1,2,3)]),(0,[(1,1,2),(0,0,4)]),(0,[(1,1,2),(3,3,4)]),(16,[]),(1,[(1,1,2),(1,2,3)]),(1,[(1,2,3),(0,0,4),(1,1,2)]),(1,[(1,2,3),(0,0,4)]),(0,[(1,1,3)]),(1,[(1,1,2)]),(0,[(1,1,3),(3,2,4)]),(8,[(3,0,2)]),(1,[(1,1,2),(3,3,4)]),(1,[(1,1,2),(0,3,4)]),(3,[(0,0,2)]),(3,[(0,0,2),(1,1,4)]),(1,[(2,0,3)]),(1,[(0,0,3)]),(0,[(2,0,3)]),(8,[(1,0,1)])]
def n35_t : Tabs := (n35_C.map (mkCut true n35_Z),[],[[]],[4,5,6,8,9,10,11,12,14,17,19,21],[0,1,2,3,7,13,15,16,18,20,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_tp : TabsP true n35_R n35_T n35_t := mkTabsP (cutsGood n35_Z_ok (by decide +kernel)) (by decide +kernel)
def n35_PM : List Nat := [0x10,0x20,0x40,0x100,0x200,0x400,0x800,0x1000,0x4000,0x20000,0x80000,0x200000]
def n35_QM : List Nat := [1,2,4,8,0x80,0x2000,0x8000,0x10000,0x40000,0x100000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n35_C16 := toC16 n35_t.cuts
def n35_K16 := toC16 (n35_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_cfg : DagCfg true n35_R n35_T n35_E n35_t 48 48 1048575 12 20 1048576 0x10000100001000010000100001000010000100001000010000100001 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n35_PM n35_QM n35_C16 n35_K16 := mkDagCfg n35_B n35_tp (by decide +kernel)
def n35_P : List (List Nat) := [[6,23,5,2,3,4,9,0,1,25,32,10,7,30,42,18],[11,8,48,52,17,49,53,50,43,51,64,19,60,55,57,58],[63,54,56,14,35,24,59,61,67,65,69,12,62,21,77,80],[104,83,66,102,70,68,76,81,100,29,108,38,39,71,72,73],[16,84,82,87,88,90,92,94,96,93,74,75,36,89,105,85],[106,79,110,111,109,103,78,101,91,95,20,22,86,41,99,97],[98,44,46,26,45,13,34,28,40,31,15,47,107,33,27,37]]
def n35_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]
def n35_d3_0 := decStates n35_I wBank 9 4 [0x6e54680d808d062,0x188001b958910000,0x6c04bb]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_l3_0 : LevelN true n35_T 3 n35_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n35_P 2 [0x11]) n35_cfg (LevelN_nil true n35_T 2) rfl rfl (by decide +kernel)
def n35_d3 : List (List Nat) := n35_d3_0
theorem n35_l3 : LevelN true n35_T 3 n35_d3 := n35_l3_0
def n35_x3 := toC16 n35_d3
set_option maxHeartbeats 0 in
theorem n35_len3 : 4 = n35_d3.length := by decide +kernel
def n35_d4_0 := decStates n35_I wBank 9 20 [0x187072030e01066,0x1a0e40d0a8e0d415,0x18e41b341380424,0x1980424031c85c15,0x2283606330283606,0x80c620d8080c72,0x4b0761b0122cc61b,0x6d74244406d784e,0x8486a460909c00,0x6d764e0d9d89c1b,0x6d1a4e]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_l4_0 : LevelN true n35_T 4 n35_d4_0 := levelStep_fast (nl := 4) (nx := n35_x3) (decHints n35_P 25 [0xeb7ba1221a37b7ba,0xba7bcb1ab97ba1a1,0x2e]) n35_cfg n35_l3 n35_len3 rfl (by decide +kernel)
def n35_d4 : List (List Nat) := n35_d4_0
theorem n35_l4 : LevelN true n35_T 4 n35_d4 := n35_l4_0
def n35_x4 := toC16 n35_d4
set_option maxHeartbeats 0 in
theorem n35_len4 : 20 = n35_d4.length := by decide +kernel
def n35_d5_0 := decStates n35_I wBank 9 64 [0xfc7cbd2d9a4ee5e,0x1810761c0209f2d,0xfe5c3f1f074b602,0x44705b030e0af2f,0x1781a3827854705b,0xf80c57340fc4868,0x540c7a050540c76,0x18ec020a818e400,0x18ec24031780414,0x18e62e0315c1469,0x189c1b031780002,0x13d163f12038b41b,0x2cae150596c368b,0x54f5301fa387e0a,0x17800240a9e8040d,0x54bc2e0a96cd215,0x50bcbc1f4c47e12,0x16e643f00050b60d,0x90bc8d121780424,0x6c484e05090bc1b,0x8485a0006c486e,0x28ec5e3b0f8ec3f,0x4cc7e8d1f8b97c5b,0x1184f450fe683f,0x15d141b27828364f,0x8b6002396c14bf,0xd808961b]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_l5_0 : LevelN true n35_T 5 n35_d5_0 := levelStep_fast (nl := 20) (nx := n35_x4) (decHints n35_P 243 [0xab7bab07b17b31c7,0x3087eb8b21a1cbcb,0x33a144bb4b2bb2c3,0xbba1114c3c14b111,0xbb36c125ca143bab,0xb22a1db2c3c26c19,0x14cdb1a11db117d8,0x71a11a16111db7c1,0x6037873bc9028b08,0x873bb5b63222bcba,0xb65b0b662cc0d5b0,0xa16c0b0d8c015060,0x1228bdca1a12a1dc,0xd8ca11d21fba11a1,0xbb2f0ba1fbeb0b0,0xd8c0d8c87661166a,0x68768761c0b0b660,0x2ec7c422c05b5c87,0xb111909613c09790,0x9090009901fb4cd,0xbcdb0]) n35_cfg n35_l4 n35_len4 rfl (by decide +kernel)
def n35_d5 : List (List Nat) := n35_d5_0
theorem n35_l5 : LevelN true n35_T 5 n35_d5 := n35_l5_0
def n35_x5 := toC16 n35_d5
set_option maxHeartbeats 0 in
theorem n35_len5 : 64 = n35_d5.length := by decide +kernel
def n35_d6_0 := decStates n35_I wBank 9 57 [0x1dcbe771f818ee5f,0x17a6a3f052f4be0a,0x74be020417c0c08,0x8705f01074b60a,0x1387e062717c703f,0x15c00062f8540c5e,0x38b60a0315c0406,0x16c14112f82c7e00,0xf87e000896c0411,0xbc01362f0287c5f,0x282a5f06854bcc0,0x17c00152d8082a5b,0x81a5f0a0fc0414,0x907c001217c483f,0x1a4be691f800485e,0xfc723f052f8be0a,0xfc7ebf1f9087e65,0x8745f090fc8e3f,0xfca23f460fccc3f,0xb8145f05000be1b,0x45b0d8bc5c3f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_l6_0 : LevelN true n35_T 6 n35_d6_0 := levelStep_fast (nl := 64) (nx := n35_x5) (decHints n35_P 1458 [0x8727b24b0c5b22d5,0xc5b2224b22066078,0xbfd27b34b25b0c0,0x771888a72b26ab06,0x61a112e21460b422,0x5b33422421544451,0xb0c0c5b524b5330c,0x8b262cb60220c8b5,0x1b40644fdeb5a1a,0xe19060c2f04410bb,0xf540550093e09901,0xf33cb66610f00fd2,0x6640040440788721,0xbc7c9b3c4c10f00f,0x9b669b9b10f00feb,0x73b616a111a3b09b,0x568d51116771888a,0xba14143b4161a3e1,0x3b14331122331114,0x13b3b1e130f20f14,0x3b5c1fb3b3bec3b,0x1fb4b66cc531f609,0x91444fc9da15b3dc,0x1e130330014b099a,0xa1118b11337d11ec,0x56b5b447cfc19d44,0x2225c2235335524b,0x441dfc6b5b233ad,0x900b05060002b001,0x4490091140f0b111,0x80b8770b0b33cc00,0xfe2f400466455478,0x6b0b3d662e0bbd50,0x411411000616161b,0xa913361e16134334,0x110003c600a191a,0x1e2353355215612b,0x336000b6a11a2336,0x554667768886741f,0x661d0bf2f8c04404,0x601b6bbb60b60b0b,0x1a115b112b66e2ab,0x664b22212216aa4e,0x52e05001e5120b,0xe01e22e091e01e50,0x13311222b214e095,0x1a1133260f2211e2,0x5d0551f6b1b2214d,0x1006d370f5c61f0,0x81f71f04b040400,0x3613ec3b13b3b900,0x4c6d00900099014d,0x551e091f002b0020,0x3233cd1e2fb29020,0x4409000bd6d9009,0xa877116a1a617d63,0xba1f530033443788,0xb11180f3b3b1e15c,0xdb1f56506190f3b3,0x77126bc5a1a380f4,0x4ccc1f43553788a8,0x9c1222b123200013,0x1114e2dc20b21212,0xc2b35050901a0f1a,0x2b1a12b262116cd9,0x1cd1f0b226119caa,0x12b1121c0fb0f20b,0x21a2a2b19ca19c11,0xf22162640f1d0f61,0x1e1f2cd9c2b20be0,0x612b0b662b62b322,0x221210b69c6a1a2b,0x788727b110b660b2,0xf5b2344335530660,0xf5b222d2270f22f1,0xb2adf1f3545b2d02,0x113434643e10dd67,0x416611a8a8787171,0x312f62e256c65433,0x78767661b61b3232,0x64550b6551b0b868,0xb62221222400440b,0x717111b115223232,0xb645516551a8a878,0x3131e1090300340,0x4040008787009900,0x232e249b649bfd00,0xb780b871b0b0b1b3,0x4403e5646466871,0x990003133b13b90,0xf434300898787070,0x60f2252c5d500091,0xb2d02f1b553231e2,0x34431e5606087871,0x569b60422f1b22f,0x8700990003232229,0x4555000540400087,0x4b03f5b34341e254,0x231f84b87874b74b,0x904b2343424b6060,0x7870709003131e10,0x4640b0b040400898,0xf213e220f290000b,0x72e090023232bb0,0x3032e071f898787,0xf0f45d42db51f2,0x43d4606b1b1b2e0f,0x3d6dd6b1b232f406,0xffc0b66d50f8c09b,0xb0b663636352f642,0x9b60b66868787670,0x230f11212e091e06,0x95e095e01212c0f1,0xfdb13fdb4e081f00,0x1690f9d0b50f8c01,0x23f0b966d0f6a0f1,0x4640066602b6090b,0x5445456566]) n35_cfg n35_l5 n35_len5 rfl (by decide +kernel)
def n35_d6 : List (List Nat) := n35_d6_0
theorem n35_l6 : LevelN true n35_T 6 n35_d6 := n35_l6_0
def n35_x6 := toC16 n35_d6
set_option maxHeartbeats 0 in
theorem n35_len6 : 57 = n35_d6.length := by decide +kernel
def n35_d7_0 := decStates n35_I wBank 9 13 [0xfc0c3f0e8fc103f,0x407e111f85c7e0e,0xfc643f068fc2a3f,0xa1f8007e02]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_l7_0 : LevelN true n35_T 7 n35_d7_0 := levelStep_fast (nl := 57) (nx := n35_x6) (decHints n35_P 864 [0x2220272828272353,0xee342ab22242028b,0x2f1115b12e3533bb,0xc15225a5b162fa16,0x3000522552250c16,0x41e0708080701030,0x91e0ac004000d1f0,0x52252121012e0,0x56e07c6e094e033f,0xa7772f134359b2c5,0xc90f4b0171886ba8,0xb42f4b52333011cb,0xe342e3cc4e352ab7,0x3e46b11172f13bb6,0x211d24445c4421a2,0x10303000444fb44,0x401e470880080770,0xe091e0500052f000,0x3e43e01e11e4012,0xec0044404441e,0x58575253535551e4,0x454055521f505758,0xb2e1b1e51e47e21e,0x4441e51e41e53e46,0x898819703034445,0x2411c11141333771,0xae304e3528b1115,0x9090910a9010001,0xdc2210fc10110ad1,0x855702535355520b,0xf545ac557750858,0x220029921e04555b,0x1b05552551e20,0x505091b082f9082f,0x3032e50055006060,0x333708800807700,0xf32f1e04000e0f04,0x3e307e340f51e0a1,0xe095e01e3f0f33cc,0xb01f20003d2e0bd6,0x5057585857535323,0x555c0f5450555a0f,0x1b13359e3f0f7e34,0x5a1b192fa192f111,0x91e05e52d14d11e,0x1e51e21e0302031e,0x48e095e080708070,0x53e05004000d0f0,0xd006b9911f01e51e,0xfb1f45c1e40ad11b,0x16c14d311c63161,0x443f49446b00011f,0x6b897089711f701e,0x5d602e401e490908,0xd65e1f1e404467c0,0xed99ac0564c3c8,0x12521d20b0fc123d,0x6326d60fcd70f152,0xacac2b0330f328b,0x909ac0ed90ed02b0,0x8ed8970897ac7050,0x3e5005006ec05d60,0xd0b468d640b50bdd,0xf26b6b2a2f1b0007,0x52254fb1e42dc201,0x1b32abcb3241f12f,0xb53e46b6b1b6ba2f,0x86b71b86b71b51b1,0xc1f080f52cdd51e4,0x4453e49d20f0eb8d,0x4445]) n35_cfg n35_l6 n35_len6 rfl (by decide +kernel)
def n35_d7 : List (List Nat) := n35_d7_0
theorem n35_l7 : LevelN true n35_T 7 n35_d7 := n35_l7_0
def n35_x7 := toC16 n35_d7
set_option maxHeartbeats 0 in
theorem n35_len7 : 13 = n35_d7.length := by decide +kernel
def n35_d8_0 := decStates n35_I wBank 9 1 [0x1f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_l8_0 : LevelN true n35_T 8 n35_d8_0 := levelStep_fast (nl := 13) (nx := n35_x7) (decHints n35_P 36 [0x3cb343bb32c781e7,0x4e787782e737b37c,0xc46cabbc3c4eb4c4,0x8b41]) n35_cfg n35_l7 n35_len7 rfl (by decide +kernel)
def n35_d8 : List (List Nat) := n35_d8_0
theorem n35_l8 : LevelN true n35_T 8 n35_d8 := n35_l8_0
set_option maxHeartbeats 0 in
theorem n35_L : LowN true n35_R n35_T 9 := lowSearch n35_B n35_l8 (by decide +kernel)

def n36_T : Nat := 0x2e666e002e666e
def n36_R : List Nat := [0,1,2,3,4]
def n36_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7),(3,3,11),(4,6,22)]
theorem n36_B : baseOK n36_T n36_R n36_E = true := by decide +kernel
def n36_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0,6,[0,3,1,4],false)]
set_option maxHeartbeats 0 in
theorem n36_Z_ok : ∀ s ∈ n36_Z, SliceProp true n36_R n36_T s := by
  simp only [n36_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 4) n36_B n15_B n15_L (by decide +kernel)
def n36_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n36_t : Tabs := (n36_C.map (mkCut true n36_Z),[],[[]],[1,2,3,5,6,9,10,13,14,17,18,19,21],[0,4,7,8,11,12,15,16,20,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_tp : TabsP true n36_R n36_T n36_t := mkTabsP (cutsGood n36_Z_ok (by decide +kernel)) (by decide +kernel)
def n36_PM : List Nat := [2,4,8,0x20,0x40,0x200,0x400,0x2000,0x4000,0x20000,0x40000,0x80000,0x200000]
def n36_QM : List Nat := [1,0x10,0x80,0x100,0x800,0x1000,0x8000,0x10000,0x100000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n36_C16 := toC16 n36_t.cuts
def n36_K16 := toC16 (n36_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_cfg : DagCfg true n36_R n36_T n36_E n36_t 1 1 524287 13 19 524288 0x1000020000400008000100002000040000800010000200004000080001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n36_PM n36_QM n36_C16 n36_K16 := mkDagCfg n36_B n36_tp (by decide +kernel)
def n36_P : List (List Nat) := [[0]]
def n36_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]
def n36_d6_0 := decStates n36_I wBank 9 1 [0x1f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l6_0 : LevelN true n36_T 6 n36_d6_0 := levelStep_fast (nl := 0) (nx := []) (decHints n36_P 2 [0x1afe0]) n36_cfg (LevelN_nil true n36_T 5) rfl rfl (by decide +kernel)
def n36_d6 : List (List Nat) := n36_d6_0
theorem n36_l6 : LevelN true n36_T 6 n36_d6 := n36_l6_0
set_option maxHeartbeats 0 in
theorem n36_L : LowN true n36_R n36_T 7 := lowSearch n36_B n36_l6 (by decide +kernel)

def n37_T : Nat := 0x3faa00003faa00
def n37_R : List Nat := [0,1,2,3,4]
def n37_E : List (Nat × Nat × Nat) := [(0,8,9),(1,20,22),(2,18,22),(3,1,9),(4,0,16)]
theorem n37_B : baseOK n37_T n37_R n37_E = true := by decide +kernel
def n37_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0,5,[0,3,1,4],false)]
set_option maxHeartbeats 0 in
theorem n37_Z_ok : ∀ s ∈ n37_Z, SliceProp true n37_R n37_T s := by
  simp only [n37_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 4) n37_B n18_B n18_L (by decide +kernel)
def n37_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n37_t : Tabs := (n37_C.map (mkCut true n37_Z),[],[[],[1]],[9,11,13,15,16,17,18,19,20,21],[0,1,2,3,4,5,6,7,8,10,12,14,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_tp : TabsP true n37_R n37_T n37_t := mkTabsP (cutsGood n37_Z_ok (by decide +kernel)) (by decide +kernel)
def n37_PM : List Nat := [0x200,0x800,0x2000,0x8000,0x10000,0x20000,0x40000,0x80000,0x100000,0x200000]
def n37_QM : List Nat := [1,2,4,8,0x10,0x20,0x40,0x80,0x100,0x400,0x1000,0x4000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n37_C16 := toC16 n37_t.cuts
def n37_K16 := toC16 (n37_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_cfg : DagCfg true n37_R n37_T n37_E n37_t 1 1 4194303 10 22 4194304 0x40000100000400001000004000010000040000100000400001 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffff n37_PM n37_QM n37_C16 n37_K16 := mkDagCfg n37_B n37_tp (by decide +kernel)
def n37_P : List (List Nat) := [[0]]
def n37_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]
def n37_d5_0 := decStates n37_I wBank 9 1 [0x1f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l5_0 : LevelN true n37_T 5 n37_d5_0 := levelStep_fast (nl := 0) (nx := []) (decHints n37_P 2 [0xee0]) n37_cfg (LevelN_nil true n37_T 4) rfl rfl (by decide +kernel)
def n37_d5 : List (List Nat) := n37_d5_0
theorem n37_l5 : LevelN true n37_T 5 n37_d5 := n37_l5_0
set_option maxHeartbeats 0 in
theorem n37_L : LowN true n37_R n37_T 6 := lowSearch n37_B n37_l5 (by decide +kernel)

def n38_T : Nat := 0x188bb880188bb88
def n38_R : List Nat := [0,1,2,3,4]
def n38_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,24,28),(3,0,8),(4,9,25)]
theorem n38_B : baseOK n38_T n38_R n38_E = true := by decide +kernel
def n38_Z : List SliceD := [(0xffff0000ffff0000,6,[0,1,2,3],false)]
set_option maxHeartbeats 0 in
theorem n38_Z_ok : ∀ s ∈ n38_Z, SliceProp true n38_R n38_T s := by
  simp only [n38_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 16) n38_B n14_B n14_L (by decide +kernel)
def n38_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n38_t : Tabs := (n38_C.map (mkCut true n38_Z),[],[[]],[3,7,8,9,11,12,13,15,19,23,24],[0,1,2,4,5,6,10,14,16,17,18,20,21,22,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_tp : TabsP true n38_R n38_T n38_t := mkTabsP (cutsGood n38_Z_ok (by decide +kernel)) (by decide +kernel)
def n38_PM : List Nat := [8,0x80,0x100,0x200,0x800,0x1000,0x2000,0x8000,0x80000,0x800000,0x1000000]
def n38_QM : List Nat := [1,2,4,0x10,0x20,0x40,0x400,0x4000,0x10000,0x20000,0x40000,0x100000,0x200000,0x400000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n38_C16 := toC16 n38_t.cuts
def n38_K16 := toC16 (n38_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_cfg : DagCfg true n38_R n38_T n38_E n38_t 1 1 2097151 11 21 2097152 0x40000200001000008000040000200001000008000040000200001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffff n38_PM n38_QM n38_C16 n38_K16 := mkDagCfg n38_B n38_tp (by decide +kernel)
def n38_P : List (List Nat) := [[0]]
def n38_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]
def n38_d6_0 := decStates n38_I wBank 9 1 [0x1f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_l6_0 : LevelN true n38_T 6 n38_d6_0 := levelStep_fast (nl := 0) (nx := []) (decHints n38_P 2 [0x20fe0]) n38_cfg (LevelN_nil true n38_T 5) rfl rfl (by decide +kernel)
def n38_d6 : List (List Nat) := n38_d6_0
theorem n38_l6 : LevelN true n38_T 6 n38_d6 := n38_l6_0
set_option maxHeartbeats 0 in
theorem n38_L : LowN true n38_R n38_T 7 := lowSearch n38_B n38_l6 (by decide +kernel)

def n39_T : Nat := 0xeeeefef0eeeefef0
def n39_R : List Nat := [0,1,2,3,4]
def n39_E : List (Nat × Nat × Nat) := [(0,8,9),(1,8,10),(2,0,4),(3,1,9),(4,1,17)]
theorem n39_B : baseOK n39_T n39_R n39_E = true := by decide +kernel
def n39_Z : List SliceD := [(0xff00ff00ff00ff,4,[2,4,0,1],false)]
set_option maxHeartbeats 0 in
theorem n39_Z_ok : ∀ s ∈ n39_Z, SliceProp true n39_R n39_T s := by
  simp only [n39_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 0) n39_B n29_B n29_L (by decide +kernel)
def n39_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n39_t : Tabs := (n39_C.map (mkCut true n39_Z),[],[[],[0]],[4,5,6,7,9,10,11,12,13,14,15,17,18,19,21,22,23,25,26,27,29,30,31],[0,1,2,3,8,16,20,24,28])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_tp : TabsP true n39_R n39_T n39_t := mkTabsP (cutsGood n39_Z_ok (by decide +kernel)) (by decide +kernel)
def n39_PM : List Nat := [0x10,0x20,0x40,0x80,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x20000,0x40000,0x80000,0x200000,0x400000,0x800000,0x2000000,0x4000000,0x8000000,0x20000000,0x40000000,0x80000000]
def n39_QM : List Nat := [1,2,4,8,0x100,0x10000,0x100000,0x1000000,0x10000000]
def n39_C16 := toC16 n39_t.cuts
def n39_K16 := toC16 (n39_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_cfg : DagCfg true n39_R n39_T n39_E n39_t 1 1 511 23 9 512 0x40201008040201008040201008040201008040201008040201 0x7fffffffffffffffffffffffffffffffffffffffffffffffffff n39_PM n39_QM n39_C16 n39_K16 := mkDagCfg n39_B n39_tp (by decide +kernel)
def n39_P : List (List Nat) := [[0]]
def n39_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]
def n39_d4_0 := decStates n39_I wBank 9 1 [0x1f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_l4_0 : LevelN true n39_T 4 n39_d4_0 := levelStep_fast (nl := 0) (nx := []) (decHints n39_P 1 [0]) n39_cfg (LevelN_nil true n39_T 3) rfl rfl (by decide +kernel)
def n39_d4 : List (List Nat) := n39_d4_0
theorem n39_l4 : LevelN true n39_T 4 n39_d4 := n39_l4_0
set_option maxHeartbeats 0 in
theorem n39_L : LowN true n39_R n39_T 5 := lowSearch n39_B n39_l4 (by decide +kernel)

def n41_T : Nat := 0x7120012075200fa
def n41_R : List Nat := [0,1,2,3,4,5]
def n41_E : List (Nat × Nat × Nat) := [(0,0,1),(1,17,19),(2,0,4),(3,1,9),(4,3,19),(5,3,35)]
theorem n41_B : baseOK n41_T n41_R n41_E = true := by decide +kernel
def n41_Z : List SliceD := [(0x3333333333333333,8,[4,5,0,3,2],false),(0xcccccccccccccccc,8,[2,4,3,5,0],false),(0xffff0000ffff0000,8,[5,1,3,0,2],false),(0xffffffff,9,[4,1,0,2,3],false),(0xffffffff00000000,9,[4,3,0,1,2],false),(0xffff0000ffff,6,[0,2,1,5,3],false),(0xff000000ff0000,6,[2,5,0,1],false),(0xf0f0f0f0f0f0f0f,7,[4,3,5,0,1],false),(0xff00ff00ff00ff,7,[2,0,4,5,1],false),(0x333300003333,5,[2,0,5,3],false),(0x330000,3,[0,2],false),(0x3300000000,3,[0,2],false),(0xf000f000f000f0,4,[0,5,1,4],true),(0x5555555555555555,6,[4,5,1,3,2],false),(0xaaaaaaaaaaaaaaaa,5,[2,1,3,5,4],true),(0x11111111,4,[4,2,3],false),(0xc0c0c0c0c0c0c0c,6,[4,3,5,0],false),(0x5555000055550000,5,[5,1,3,2],false),(0xf0f0f0f,6,[4,3,0,1],false),(0x5555555500000000,5,[4,3,1,2],false),(0x4444000044440000,4,[3,5,2],false),(0x5555000000000000,4,[3,1,2],false),(0x11110000,3,[2,3],false),(0xffff000000000000,7,[3,0,1,2],false),(0x44440000,3,[2,3],false),(0x33003300330033,5,[4,5,0,2],false),(0xa0a0a0a0a0a0a0a,4,[1,3,5,4],true),(0xff000000ff,5,[2,0,1,5],false),(0xa0a0a0a,3,[1,3,4],true),(0xf0f0f0f00000000,5,[4,3,0,1],false),(0x3300000033,4,[0,2,5],false),(0xf0f0000,3,[3,0,1],false),(0x2222222222222222,4,[2,3,5,4],true),(0xc0c0c0c,5,[3,4,0],false),(0xcccccccc,7,[4,2,0,3],false),(0xf0f000000000000,3,[3,0,1],false),(0x33333333,7,[4,0,3,2],false)]
set_option maxHeartbeats 0 in
theorem n41_Z_ok : ∀ s ∈ n41_Z, SliceProp true n41_R n41_T s := by
  simp only [n41_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact mkSlice (w := 0) n41_B n34_B n34_L (by decide +kernel)
  · exact mkSlice (w := 2) n41_B n32_B n32_L (by decide +kernel)
  · exact mkSlice (w := 16) n41_B n33_B n33_L (by decide +kernel)
  · exact mkSlice (w := 0) n41_B n35_B n35_L (by decide +kernel)
  · exact mkSlice (w := 32) n41_B n31_B n31_L (by decide +kernel)
  · exact mkSlice (w := 0) n41_B n30_B n30_L (by decide +kernel)
  · exact mkSlice (w := 16) n41_B n15_B n15_L (by decide +kernel)
  · exact mkSlice (w := 0) n41_B n38_B n38_L (by decide +kernel)
  · exact mkSlice (w := 0) n41_B n36_B n36_L (by decide +kernel)
  · exact mkSlice (w := 0) n41_B n12_B n12_L (by decide +kernel)
  · exact mkSlice (w := 16) n41_B n0_B n0_L (by decide +kernel)
  · exact mkSlice (w := 32) n41_B n0_B n0_L (by decide +kernel)
  · exact mkSlice (w := 4) n41_B n28_B n28_L (by decide +kernel)
  · exact mkSlice (w := 0) n41_B n37_B n37_L (by decide +kernel)
  · exact mkSlice (w := 1) n41_B n39_B n39_L (by decide +kernel)
  · exact mkSlice (w := 0) n41_B n5_B n5_L (by decide +kernel)
  · exact mkSlice (w := 2) n41_B n14_B n14_L (by decide +kernel)
  · exact mkSlice (w := 16) n41_B n22_B n22_L (by decide +kernel)
  · exact mkSlice (w := 0) n41_B n24_B n24_L (by decide +kernel)
  · exact mkSlice (w := 32) n41_B n18_B n18_L (by decide +kernel)
  · exact mkSlice (w := 18) n41_B n3_B n3_L (by decide +kernel)
  · exact mkSlice (w := 48) n41_B n3_B n3_L (by decide +kernel)
  · exact mkSlice (w := 16) n41_B n0_B n0_L (by decide +kernel)
  · exact mkSlice (w := 48) n41_B n13_B n13_L (by decide +kernel)
  · exact mkSlice (w := 18) n41_B n0_B n0_L (by decide +kernel)
  · exact mkSlice (w := 0) n41_B n26_B n26_L (by decide +kernel)
  · exact mkSlice (w := 1) n41_B n27_B n27_L (by decide +kernel)
  · exact mkSlice (w := 0) n41_B n20_B n20_L (by decide +kernel)
  · exact mkSlice (w := 1) n41_B n8_B n8_L (by decide +kernel)
  · exact mkSlice (w := 32) n41_B n23_B n23_L (by decide +kernel)
  · exact mkSlice (w := 0) n41_B n7_B n7_L (by decide +kernel)
  · exact mkSlice (w := 16) n41_B n6_B n6_L (by decide +kernel)
  · exact mkSlice (w := 1) n41_B n27_B n27_L (by decide +kernel)
  · exact mkSlice (w := 2) n41_B n2_B n2_L (by decide +kernel)
  · exact mkSlice (w := 2) n41_B n16_B n16_L (by decide +kernel)
  · exact mkSlice (w := 48) n41_B n6_B n6_L (by decide +kernel)
  · exact mkSlice (w := 0) n41_B n21_B n21_L (by decide +kernel)
def n41_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[(0,0,2)]),(6,[]),(7,[]),(8,[]),(9,[]),(1,[(2,1,2)]),(10,[]),(11,[]),(7,[(2,0,1)]),(12,[]),(13,[]),(14,[]),(15,[]),(16,[]),(17,[]),(8,[(2,0,1)]),(2,[(3,3,4)]),(18,[]),(19,[]),(2,[(1,3,4)]),(20,[]),(6,[(2,0,2)]),(21,[]),(3,[(2,2,3)]),(6,[(3,0,2)]),(22,[]),(6,[(1,0,2)]),(3,[(2,0,4),(1,2,3)]),(23,[(1,1,3)]),(3,[(1,2,3),(3,4,5),(2,0,4)]),(23,[(1,1,3),(3,0,4)]),(6,[(1,0,2),(3,3,4)]),(24,[]),(23,[(1,1,3),(3,2,4)]),(25,[]),(3,[(2,0,4),(1,2,3),(0,5,6)]),(8,[(0,0,1)]),(4,[(0,2,4)]),(26,[]),(27,[]),(28,[]),(3,[(1,2,4),(0,0,5)]),(2,[(1,2,3)]),(1,[(0,1,2)]),(23,[]),(16,[(0,0,1)]),(7,[(0,0,1)]),(23,[(1,0,3)]),(1,[(1,0,4),(3,2,5)]),(23,[(3,1,3)]),(29,[(0,0,1)]),(29,[]),(4,[(1,2,4)]),(3,[(2,0,3)]),(30,[]),(4,[(1,1,4),(1,2,5)]),(4,[(1,1,2),(1,1,4),(3,2,6)]),(7,[(0,0,3)]),(7,[(0,0,3),(1,1,5)]),(1,[(1,2,4)]),(4,[(1,1,2),(1,2,4)]),(3,[(1,2,4),(2,2,3)]),(2,[(1,2,3),(0,4,5)]),(31,[]),(3,[(2,0,3),(1,2,5)]),(7,[(3,1,3)]),(4,[(1,1,4)]),(3,[(1,2,4),(3,3,5)]),(3,[(1,3,4),(1,2,5)]),(3,[(2,2,4),(1,3,5)]),(32,[]),(16,[(1,1,3)]),(4,[(3,1,4)]),(2,[(1,2,3),(2,4,5)]),(3,[(1,2,3),(3,4,5)]),(4,[(2,2,4),(1,1,5)]),(0,[(1,2,3)]),(4,[(3,1,4),(1,2,5)]),(16,[(0,0,3)]),(18,[(0,0,2)]),(0,[(1,3,4)]),(33,[]),(3,[(1,3,4)]),(2,[(1,2,3),(1,4,5)]),(7,[(0,0,3),(2,1,5)]),(16,[(2,1,3)]),(3,[(1,3,4),(3,2,5)]),(4,[(1,1,4),(3,2,5)]),(3,[(1,3,4),(0,2,5)]),(7,[(0,1,3)]),(4,[(1,1,4),(0,2,5)]),(4,[(1,1,2),(1,1,4),(0,2,6)]),(4,[(1,1,2),(1,1,4),(0,0,5)]),(4,[(1,1,2),(1,1,4)]),(4,[(1,1,2),(1,1,4),(3,4,5)]),(4,[(1,1,2),(1,1,4),(0,4,5)]),(3,[(2,0,2)]),(3,[(0,0,2)]),(2,[(1,2,3),(3,4,5)]),(4,[(1,1,2),(3,4,5),(3,2,4)]),(2,[(1,3,4),(1,2,3)]),(4,[(1,2,4),(3,1,5)]),(23,[(2,0,1)]),(3,[(0,0,2),(2,4,5)]),(23,[(1,0,1)]),(3,[(0,0,2),(1,4,5)]),(3,[(0,0,2),(1,3,5)]),(4,[(1,1,2)]),(1,[(2,2,4)]),(0,[(3,2,4)]),(3,[(1,2,4),(1,2,3)]),(0,[(1,2,4)]),(0,[(2,2,3)]),(4,[(3,1,2)]),(3,[(2,2,4)]),(3,[(1,2,3),(2,2,4)]),(4,[(3,1,2),(1,2,4)]),(4,[(3,1,2),(1,4,5)]),(3,[(1,2,4)]),(1,[(1,2,4),(0,1,5)]),(4,[(1,1,2),(0,0,5)]),(4,[(1,1,2),(0,0,5),(3,2,4)]),(23,[(1,0,3),(1,1,4)]),(4,[(1,2,4),(1,1,2),(0,0,6)]),(34,[(1,2,3),(0,0,4)]),(35,[]),(34,[(1,2,3),(0,0,4),(1,1,2)]),(1,[(1,2,4),(0,1,5),(1,0,4)]),(2,[(1,3,4),(1,2,3),(0,4,6)]),(4,[(2,2,4),(1,1,2),(0,0,6)]),(4,[(1,2,4),(1,1,2),(0,4,6)]),(0,[(1,2,3),(3,4,5)]),(4,[(1,1,2),(3,4,5)]),(2,[(1,3,4),(1,2,3),(3,4,6)]),(4,[(1,1,2),(2,4,5)]),(4,[(3,2,4),(1,1,5),(1,1,2)]),(4,[(1,1,2),(1,4,5)]),(4,[(1,2,4),(3,1,5),(1,1,2)]),(4,[(1,1,2),(0,4,5)]),(1,[(1,0,4),(1,2,4)]),(4,[(3,2,4),(1,1,2)]),(4,[(2,2,4),(1,1,2)]),(3,[(1,2,3),(0,0,5),(1,2,4)]),(3,[(1,2,3)]),(4,[(3,2,4)]),(4,[(3,2,4),(2,0,5)]),(4,[(3,2,4),(1,1,5)]),(0,[(3,2,4),(1,3,5)]),(4,[(2,2,4)]),(3,[(2,2,3),(1,4,5)]),(1,[(1,0,4)]),(3,[(1,2,3),(2,0,5)]),(4,[(1,2,4),(3,3,5)]),(36,[(1,1,3)]),(3,[(1,2,3),(0,0,5)]),(1,[(1,0,4),(0,2,5)]),(0,[(1,2,4),(3,3,5)]),(4,[(1,2,4),(0,3,5)]),(4,[(0,2,4),(1,1,5)])]
def n41_t : Tabs := (n41_C.map (mkCut true n41_Z),[],[[]],[1,3,4,5,6,7,17,20,22,24,25,26,33,36,49,52,56,57,58],[0,2,8,9,10,11,12,13,14,15,16,18,19,21,23,27,28,29,30,31,32,34,35,37,38,39,40,41,42,43,44,45,46,47,48,50,51,53,54,55,59,60,61,62,63])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_tp : TabsP true n41_R n41_T n41_t := mkTabsP (cutsGood n41_Z_ok (by decide +kernel)) (by decide +kernel)
def n41_PM : List Nat := [2,8,0x10,0x20,0x40,0x80,0x20000,0x100000,0x400000,0x1000000,0x2000000,0x4000000,0x200000000,0x1000000000,0x2000000000000,0x10000000000000,0x100000000000000,0x200000000000000,0x400000000000000]
def n41_QM : List Nat := [1,4,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x10000,0x40000,0x80000,0x200000,0x800000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000,0x100000000,0x400000000,0x800000000,0x2000000000,0x4000000000,0x8000000000,0x10000000000,0x20000000000,0x40000000000,0x80000000000,0x100000000000,0x200000000000,0x400000000000,0x800000000000,0x1000000000000,0x4000000000000,0x8000000000000,0x20000000000000,0x40000000000000,0x80000000000000,0x800000000000000,0x1000000000000000,0x2000000000000000,0x4000000000000000,0x8000000000000000]
def n41_C16 := toC16 n41_t.cuts
def n41_K16 := toC16 (n41_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_cfg : DagCfg true n41_R n41_T n41_E n41_t 165 165 35184372088831 19 45 35184372088832 0x40000000000200000000001000000000008000000000040000000000200000000001000000000008000000000040000000000200000000001000000000008000000000040000000000200000000001000000000008000000000040000000000200000000001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n41_PM n41_QM n41_C16 n41_K16 := mkDagCfg n41_B n41_tp (by decide +kernel)
def n41_P : List (List Nat) := [[20,16,8,17,9,15,18,5,19,44,6,24,2,7,23,45],[26,28,46,10,0,3,1,4,13,32,76,12,21,40,42,71],[29,27,60,22,54,25,63,65,82,125,74,14,67,31,47,80],[52,79,89,48,30,66,117,61,92,58,77,57,64,158,187,145],[172,159,203,95,43,149,167,169,173,201,121,73,50,175,177,179],[185,162,182,213,161,198,210,87,106,170,174,176,202,232,180,188],[212,249,34,116,11,114,49,86,171,168,247,233,193,181,186,190],[191,192,204,205,214,265,240,246,259,75,312,166,165,257,220,215],[216,206,242,197,184,194,195,104,199,200,211,224,227,229,228,264],[231,68,266,238,239,237,243,268,245,178,263,267,81,91,69,134],[221,62,37,209,207,208,230,251,260,217,196,226,234,235,236,241],[51,248,262,261,252,253,256,137,271,288,303,397,36,130,250,183],[189,107,90,55,258,218,223,225,219,129,244,254,94,270,277,276],[275,315,287,289,290,309,311,156,345,126,128,56,136,38,39,105],[222,164,255,432,423,425,434,393,426,297,372,118,435,433,436,272],[269,278,410,274,284,280,283,281,282,298,293,291,292,286,295,294],[299,300,310,306,308,307,305,304,347,341,421]]
def n41_d5_0 := decStates xRoots6 wBank 9 12 [0x18179e40707cdcc7,0x3cc72181c1e63ce0,0x18ec561832c76070,0x643609362b09060e,0x4842718ec562132,0x510c0e0510a142b,0xa21488760702885,0x12038]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l5_0 : LevelN true n41_T 5 n41_d5_0 := levelStep_fast (nl := 0) (nx := []) (decHints n41_P 3 [0x5b480df480df]) n41_cfg (LevelN_nil true n41_T 4) rfl rfl (by decide +kernel)
def n41_d5 : List (List Nat) := n41_d5_0
theorem n41_l5 : LevelN true n41_T 5 n41_d5 := n41_l5_0
def n41_x5 := toC16 n41_d5
set_option maxHeartbeats 0 in
theorem n41_len5 : 12 = n41_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def n41_g6 {W : List (List Nat)} (hs : List Nat) := levelStep_fast (Wpart := W) (nl := 12) (nx := n41_x5) hs n41_cfg n41_l5 n41_len5 rfl
def n41_d6_0 := decStates xRoots6 wBank 9 48 [0x1817ce8f33c4e49d,0xc302f36c3cc22f8,0x71799e0a0c0bcf32,0x4e71d81c5e6790c0,0x2bc0f3b2bc240717,0x333c2ed863781d86,0x7b10af038140c771,0x617079ea274817a8,0x3cb32205c1e7a89,0xd079ce590797618,0x3caf020341e7b0f0,0x70794e070796e070,0x4740f2dc240f2dc0,0x5b8981e538981e5b,0x6c042203cf42d03c,0x39aa7a5b810680f3,0x6040901c22934f87,0x1c306790c0e1833,0x182ec24070c1ce3b,0x60eb0101c30758a4,0x58480a1039c56070,0x4e568984e5eb047,0x1a09cfc2d09cbd13,0x4c782b44c782f408,0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l6_0 : LevelN true n41_T 6 n41_d6_0 := n41_g6 (decHints n41_P 94 [0x7df9febd2f04f57b,0x6d6b7b6d06b7b6d0,0x7b6c36f7b7b380df,0xb3b57b330af1ba7c,0x7bb0f6b7b518f30,0x9b7be2f14f7b6d7d,0xb5b6639b57b30b60,0xb7057b01e39557b5,0xfe1f00e1f07c0f6,0xbd2f996b2d5b8b0c,0x7b5537b57]) (by decide +kernel)
def n41_d6_1 := decStates xRoots6 wBank 9 48 [0x3e0901c4473cfc7d,0x716e3f0f16e790f1,0x792fa801e2dc241,0x3516e791f8f23f85,0x33422ec0e6a29e82,0x5098285796cb25d9,0x70a1dc1319050f,0x23c1a57a44285f01,0x29069ec1310834fa,0x688a5b8488a5b810,0x71099e4303884cf2,0x4eb0901c42738ec0,0xac0e213ac040710,0x4309884db15884bb,0x7c4c9223c0e392bc,0x273969244f899244,0x15e071495e120381,0x72bc0e472bc4c29,0x4c0e67b180e57b14,0x433c76130399e430,0x9f638988f1d8ac0,0x47b186f628dec713,0x90a4b71d8ac]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l6_1 : LevelN true n41_T 6 n41_d6_1 := n41_g6 (decHints n41_P 103 [0xb000b65577d7b553,0xc0af33b0b3b0b7b6,0x7c28ff1fa0b65b61,0xf76b8b28f21f4b6b,0xd0f708b5b02f2b50,0xb56b7b3d2f50fd0f,0x6b6b2d6d2b5b8b37,0xc7bf9f7d7bf9f07d,0xf8b6b0c6cb0f28f7,0xf6b3d380dfe2f28,0xb7beb7b56b6bc0f5,0xb6bdbdb77db8b7be,0x9b7bdb4b4b6]) (by decide +kernel)
def n41_d6_2 := decStates xRoots6 wBank 9 8 [0x4091ce130901ce7,0x8427d0ac24538ac,0x13a80e05109f4042,0x120381526038144,0x2d0100a7b01]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l6_2 : LevelN true n41_T 6 n41_d6_2 := n41_g6 (decHints n41_P 45 [0xfd0f6b2d6d6d5b8b,0x4b4b00774b4b00e1,0x95b1af46f46f5b5b,0x2f2e393399580df,0xf7c7b21f7bf1f46f,0x4b7c02b02]) (by decide +kernel)
def n41_d6 : List (List Nat) := (n41_d6_0 ++ (n41_d6_1 ++ n41_d6_2))
theorem n41_l6 : LevelN true n41_T 6 n41_d6 := (LevelN_append n41_l6_0 (LevelN_append n41_l6_1 n41_l6_2))
def n41_x6 := toC16 n41_d6
set_option maxHeartbeats 0 in
theorem n41_len6 : 104 = n41_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def n41_g7 {W : List (List Nat)} (hs : List Nat) := levelStep_fast (Wpart := W) (nl := 104) (nx := n41_x6) hs n41_cfg n41_l6 n41_len6 rfl
def n41_d7_0 := decStates xRoots6 wBank 9 48 [0x408950ee17950af,0x3c42542bc30542bc,0x702014a87704ca85,0x17c1e2717e13a195,0x5f808644e3ec3c4e,0x68bf01308bf1d138,0x17976143d17e1e3,0x45e5f8101a2f3f83,0x9510b7038bcaf03,0x7647a317e07a295e,0x783c0c5f8e41c063,0xfca3818af0c018b,0x3f83c062fc0a2703,0x7e0f018be010780c,0x3c8a062fc0414031,0x7013200c7d9ac0c5,0x40807031de290317,0x7384c0c5f81c0c57,0x404031ee0403818,0x2818be010e40c7d8,0x63f80a44031f84,0x18fe36018be029b,0x62f8f6062f80a34,0x20140c7f108]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l7_0 : LevelN true n41_T 7 n41_d7_0 := n41_g7 (decHints n41_P 685 [0xb35b3336c321f36c,0xc937b6b6b36c3a3f,0x9a0a0309094e07b6,0xd94b1b91b7b6b009,0x3395b9fb0aa099d9,0x99d3396b6b7ba00a,0xa0aaa1ba1baa7b9d,0xb5b95b93993a90aa,0x6b6b9a00a3390c9f,0x3324f3ebeb31ea7b,0xeb395b35b330c3fb,0xb6b36b0c7b37beb3,0x3fb95b3eb00eb336,0xaa3a3a1e3900330c,0x3373eb7beb0033a3,0x35395b35b330c3fb,0x36b6b36b0c7b37b5,0x55995556f44f534f,0xf1a131b25a7eb9eb,0xb6c7b66f54f04bb0,0x1e312f33364f9360,0x22feb7be2f04fc0f,0xe6d7007eb6c1c4b0,0x938b35b3333b00f0,0x6b6b324f38f3f2f3,0x7be1f6d50f33937b,0xb5b616d03f17bd2f,0x6d74b10f4b4b65,0x10f4b60b0b6774b0,0xb903304e4b6d0e4b,0x6b979a94b0778b95,0x777b4b1e7977b6b,0x6453241211076b1b,0x4b0951419522410b,0x90204c25b8800070,0x5b04b6b4b03b06b0,0xb884b6b0e4b1e04c,0x55b5b553e65b3355,0x466331e51535342e,0x1c15521c1c4b4b1e,0x8c0000b645b631c,0x6b030204c25b8807,0x4b1e04c5b04b03b0,0x334b11254b6b4b6b,0x5b1e07b6ba30a1c4,0xa02b0309074f05b0,0xa1e031f5b06b06b0,0xc24b6b2b6b0099a0,0x8d000b604b5b61,0x6b00393030033073,0x251c41112131327b,0xe54b441165665332,0x2c665b6663656882,0x651e655b5b7c2c55,0x1150b615b63656db,0xc60b001e41e61c15,0x304b0226b2d55b7,0x1114b6b004411660,0xc60b004400111e65,0x31f60b1e454c61]) (by decide +kernel)
def n41_d7_1 := decStates xRoots6 wBank 9 48 [0x56497c0402818f6,0x7c9eca2fc52c42fc,0x60e2bc300e2ed943,0xe41c5d8481c5b81,0x205f83d205fd207f,0x7b2c7f3db2cbf02a,0x4b70285c1e7bd247,0x796e930796e1707,0x660f2dc4e0f2f48c,0x28541e7d8d41e5f8,0x6440797a0d0797e0,0x2fc780f2dc680f2f,0x1e5b8101e5b8101e,0x283cf60983cb7010,0x2270b9fb4a1fc080,0x24cbd029102e7e81,0x1e0897c274a17a27,0x7874112fc0e112bc,0x25f13c225f1f0225,0x1dc0403844fe4a84,0x7d1b4225f0100e11,0x44497c0402844]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l7_1 : LevelN true n41_T 7 n41_d7_1 := n41_g7 (decHints n41_P 905 [0x44331133e6103131,0x3e6135122030b600,0x6f60b0b60044115b,0xb33546c73b00f1b3,0xaa29bbbbb9b47744,0xbcbcbab71b1b7332,0x94b4b994b4b3355a,0x59d9995292959339,0x9aa8b95b903307b5,0x997b6b6b9794b02b,0xb4b0e2b4b4b9a99a,0xaa65b5b616d03f17,0xb0002b71154b4b51,0xb4b554b60b0b6774,0xb4b2b4b4b2b4b2b2,0xe54b221e55b5b114,0x7729bbbbb9b20022,0xbcbcbab01b1b0002,0x3f1b7b6b1e09900a,0x1f8ba5db920df751,0x24333420db920df4,0x3321129bbbbb9b42,0x33abcbcbab71b1b7,0x9bbbbb9b12211e4b,0xcbab71b1b7552112,0xf33405554b55abcb,0x1b518f320df32f23,0x8f320df51b1b530e,0x2e357b84f34e5331,0x5252599951e3eb39,0x4c554c55eb555335,0x865b86886bb69cbb,0x560f6555b5b41f33,0x55339c9c620f20f5,0x357b0044355532f5,0xb61700233eb3391e,0x51348f9c0b3b3330,0x8f558f0b671b146c,0x685866594f51f4d6,0x5b8b3386689b889b,0x556dbdb556658b5b,0x1e561f9c535a4f53,0xb2d7041b0705523f,0x51b51b2e513fb4f6,0xb55eb555eb94f335,0x4c350b62344318fe,0x534eb33f7bf80df5,0x80df7b009b49c344,0x3933351f33933fbf,0x25523342f30f371f,0xc555335559b29c32,0xe357b9b39c543f54,0x1e363f53f371f391,0x4f3fb9557b003135,0x2242e3b4f2e3933a,0x31b21129bbbbb9b4,0xbabab571b1b71b9c,0xf3341f55abcbcb5c,0x3af2af32f76f8b76,0xb0c23f2c5b0c338b,0x391f3933381ffb3d,0x63320f7b3676f35b,0x3330c5b37b55360f,0x320f7b365b353539,0x3997b5335b360f63,0x9090007b51e2593,0x96b06b07090a0903,0xb6b006b0090991e0,0x2c3c9a7a1947b6b7,0x7b59911229544339,0x7b6b095922003090,0xb001e269193c191,0xfb060b000194ba16,0x1f995b1e94baa339,0xdf007b780df000a,0x3c044309097b7b78,0x16097b6b00112200,0x110b62233363131,0xa1414113610360b0,0x70960b0011902201,0]) (by decide +kernel)
def n41_d7_2 := decStates xRoots6 wBank 9 48 [0x305dd2c7f3e918b7,0x6860fe06860bf110,0x6182bc0e182fc080,0x10307d814305d81,0x130c176020c17602,0x7e983f8100a183e8,0x301078207d878205,0x41a103bc0414081f,0x5ed347f09040a702,0x7a051a09cfd2d89c,0x73f026272f468272,0xb7099e0bd020144,0x3f8780d111de5c11,0x2f03888bf0203444,0x116e121117e07111,0x972dd2c222ec242,0x169c5f8492e5b97,0x385b8a4665bd3c7f,0x7330bf02970b7211,0xbf0a078bf660fe7,0xf1f7500f17e0d0f,0x3c5f8a43c5f80864,0x1d0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l7_2 : LevelN true n41_T 7 n41_d7_2 := n41_g7 (decHints n41_P 926 [0x442227b500959511,0x74114339bbbbb9b2,0x933abcbcbab71b1b,0x2f338822397b5959,0xb7a2aa17b4af3331,0x4ba17b4af5c4f951,0x95700721b079d550,0xb0a307b4afc4fc4f,0xb7097a09a3395b98,0x973f970f3396b6b7,0x7be4f7bd4fc4fe0f,0x53339b2932882932,0xf3427b53371f52e3,0x229929d70f33460d,0x559953354b59b293,0x37b571f351e39b39,0xdf356e39315b91e,0xbb9b2442337b55b8,0x7921121b931b9bbb,0xabcbcbab71b1b91b,0xa047b4b9994b94b,0x1c71ba7b66f1c54f,0xf8c01b325a4b04ba,0x706b2d5b8b000f83,0x3e74b2e70001e707,0xb010f083f05b05b0,0x8b5b8b6b06b02b04,0x6b6b8b5b8b5b8b5b,0x4bdb6b6bdb3e4b5b,0x504404b4b6b4b6b,0x421b1b29bbbbb9b4,0xab21b01b224b44b3,0xb04b4b4e05abcbcb,0x6bb91fbb6b04b6b4,0x553856858691f91f,0xf5b5b53355685b83,0x60f65520f20f5676,0xf2af335b8b5576f5,0x6865b5b6bb5bbb3a,0x55b685b8335bb1f8,0xf20f633541f86f5,0x2c3fb2af3af5b562,0x6f96f37b539c3933,0xb3360f6335b5b33a,0x39dc340f5b9620f7,0xb1f3883833533838,0xb337b55b5b35b333,0xf37b539c39339b3f,0xf7b335b5b3352ff4,0x41c1c4314f7b33c1,0xb7078f2e0111e615,0x60b1c1c65b11c1e0,0x88f3ab6fac661151,0x2eb201c4b0a22feb,0x5b3333b0b017007a,0xc6f3aa3f2fa008b3,0x307b6b6b3773398f,0x7bf70df093f95b90,0xb2a6dd6fa7bf70df,0xf3b0b360b070a2e,0xe02b6d7da111e611,0x1110f11e0b7010f2,0x33360b093f10f066,0xc88224b4b333443c,0x11e61e144b4b47b1,0x5b14b1e0b7071e01,0x700661160b4b4b6,0x2b4b4ba111e61e1,0xb4b66111e0b7072e,0xb21b260b07707004,0x2240b63015b610b3,0xc3221129bbbbb9b4,0xbcbabab601b1b029,0x360b661e1abcbcb0,0x1500443380f3221e,0x63e160b54545565b,0x65b151e0b3e0113e,0x651511160b545455,0xb60b61e0115b5b5e,0xbbbb9b33537a12e0,0xe1b37422424429b,0x31c393abcbcbab73,0xe6f1b7eb5527b1c3,0x1ca8f371b7b66f1c,0x1ba71c334237b66f,0xb0f37a1]) (by decide +kernel)
def n41_d7_3 := decStates xRoots6 wBank 9 48 [0x202078fe02878be,0x7c261e2f8081e2f8,0x2352fd1c3f8091c5,0x2ecd43b810d45b8a,0x7b511fcb23d814b2,0x53ec0e152bc8b522,0x4be0119cbf0296c2,0x281ce056697c0533,0x265f8119c5f0100e,0x217e0219050fb3f5,0x2142f826142fc741,0x50be01010287f01,0x2aa17e130a17c04,0x3c8a0d2fc05552fc,0x71e0141a7793c1a5,0x15e6d0695e290697,0xd3f8260d2fcfc0d,0x7c0402834fe02084,0x78099e5f84c080d3,0x6ae3f916ac5fb3c7,0x6b2bda0379f1a057,0x10d65793c]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l7_3 : LevelN true n41_T 7 n41_d7_3 := n41_g7 (decHints n41_P 829 [0x3395229b23322332,0x66f5127b53351e39,0x9b43344334446653,0x1c1c6c31c39334b3,0x7b53539339b1e37b,0xb331b78f4b1241e3,0x44b24429bbbbb9b1,0xbab71b1b74278f24,0x6c4b78f0e4babcbc,0x4003e41307071e4b,0x2e0b8f0393391e64,0x6f5af91e61e41e0b,0x1e6de11e0b1e09f,0x1e01e0b1e01e0b1e,0x8668011e21e861e2,0xe3b1e0348f3c8f2e,0x1e23b0b3b0b3b0b1,0x1e0902f905f1e868,0xb3b1e09e8de11e3b,0x9b24421e00e3b0b3,0xb0211229329bbbbb,0x1e1abcbcbab01b1,0xe8532e85bb8860b0,0x3366330c38b65361,0xec5b1e07b56db7b,0x2b0a062f0308b5b0,0xb6b1e0906b06b070,0xa3b0bc8f91f7b6b7,0xb6155122071c1ba1,0x3512260b0b600115,0xb0b60044115b3e61,0xa000b8f3004b0060,0xc14413617b6b0039,0x530960b001122013,0xf125f7a71ba115f1,0x51220b6007f5b634,0xb0b65500115b622,0x11e46115160df536,0xf035f3c3c1155015,0x16e515f1e556f5d8,0xf503f6c7071531ba,0xb671b5b63b00,0xbaa1b1b0372e0ac3,0x35b8b3072f38c7b6,0xb41cd6f6b0c94faa,0x1b7122f3b00f1c1e,0xb93a0a00300aa2e0,0xb2e72b7aa2b6b1b1,0xea332b2b77530dfd,0xcd6c57d2b2b1b1b1,0x45f1a0b61b75b67b,0x5d1fa55f4b065b3c,0xb63a51fbc5b67bad,0xeb51f55f5b66c500,0x3773a1b1530b604b,0xbbbbb9b774b3938b,0x71b1b744b342aa29,0x7f1b7b4babcbcbab,0x550df73450df8b51,0xbbbb9b5521b21bdb,0xb1b7441e5421129b,0x554b55abcbcbab71,0x1b1ea933fbaaa2b5,0x393fb38b7b4b2b4b,0xb2b37b37ba2b3a39,0xa393938b38baa772,0x77a5e737b37ba2b3,0x8b8ba98b8b94e7a7,0x7b97b9a92ba1e8ba,0x7770702b2ba2b2ba,0xb29023888b770093,0xb4b3b6b6b3b34b34,0x33304b0933fb34b7,0xb4baa4b737374b4b,0x7b4b0092328388b7,0x3b6b6b3b]) (by decide +kernel)
def n41_d7_4 := decStates xRoots6 wBank 9 48 [0x51a110fd0113cbf,0x7c27582f426442f4,0x27d81c425781c425,0x17e1310976020208,0x2191f6d11fc08d1,0x7c735a2feb23f84c,0x6041c97f5c1feb63,0x996cb74a8ff5d1f,0x50bf360fe053617e,0x22116e042117e131,0x40e052bc0e052fc2,0x5f8e80a5f8480a5f,0x14bf13014af13014,0x7af0fe120296e5a0,0x23c7f14d80bfaf8f,0x3f098a4bf020a4bf,0x211cbfb10fe47b09,0x4ef3681cafb18fe0,0xac08073bc040403,0x3f1581caf0101caf,0x13039]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l7_4 : LevelN true n41_T 7 n41_d7_4 := n41_g7 (decHints n41_P 1083 [0x2d335b5b20a1b3ca,0x81f3fb95335339db,0x5b338b8b37b53539,0xb336db7b3366330c,0x8b8b37b53539bb3f,0xdb7b3366330c0c33,0x771b028b5ba3fa6,0xf65f65f10f2b3f70,0x5f93a902b9303b1a,0x8b98bec95b999397,0xb9702b7a062fa339,0xa5f995f985f7b6b6,0xf537b37f7b27f65f,0x3933fba85f23560d,0x4c64f393399355f3,0x7144b141e37b47f3,0x554514a41a4b65f0,0x2bb9bbb9baa4ba4b,0x1ba1b29411421b1b,0xea9aaabcbcbab21b,0xa4b4c9d87c15f4b3,0x9bbb9ba2a233db3b,0xb1b72002779577bb,0x1b7b5abcbcbab71,0xbb9b1e024246b2d7,0x324b4b11b11bbb9b,0xbcbcbab01b1b024b,0xb9b662121114b6ba,0x2552005511bb9bb,0x60babcbcbab01b1b,0xb0b62234354c431,0xbb9b66242411074f,0x1b049c345511bb9b,0xcbcb0bcbabab601b,0x4123c42119160bab,0xb69bbb9bb9b113c1,0x1b1b042244242bb9,0x33c3c00abcbcbab0,0xb37b584f35391e35,0x6415b632111e34b4,0x11c121452411510b,0x44242bb9bbb9b661,0xbcbcbab01b1b0422,0x16b2d07a5b8b60ba,0xb3e107a23a5bc131,0x4b4b113e6110114,0x72e0a4b4b2b7070,0x5b8beb360b071e0b,0xb0c700746c3a30fa,0x1e3090fb33b0b016,0xb38b95b37beb331f,0x332ba300ec35b338,0x7b3ad0f37a42f33f,0x8f0c3f3db6b36b3d,0x5b631d1f7be8f7be,0xb646c3aa58f7da,0x3fa57f8b3b0b360b,0x96f8bdb0ca740304,0xf7eb3741b3053f4b,0xb38b9552e393dbf8,0x34b5339a6f3fb338,0x5f7b37eb37363f53,0x8bc5f7b53db7b33b,0xd5f41b3013f4b86f,0x1f10f110f1e163db,0x115b5b5e60b1101d,0xb61e0a6d7d2b83f0,0x24260b0c3f2e0b60,0xb9232bb9bbb9b004,0x1b1b07b6b0011b11,0x1424211abcbcbab0,0x1909232bb9bbb9b0,0x1b1b01b0960b001,0x45576c1babcbcbab,0xbb9bbb9b6cb6f343,0xd71e1c21b21b4242,0xbcbcbab7e5f0e1b5,0xf12f23431c0af6ca,0xf36cf2f4237bd80d,0x6c67f44c12f8990d,0xb6af1b6b00200f3b,0xbbb9b00414105703,0x21b21b4242bb9,0xcbcbab01b1b00e3c,0x5062f10b1416b0ab,0xbb9bbb9b014141e1,0x1b04baa0011a2a2,0x38babcbcbab01b1b,0x5b338baaa070aa93,0x2b2b003a079339,0x85f335f36b6b7b77,0xb30362fa260df70f,0xfeb77f73f95f32b4,0xb5b8b30303032b09,0xb4baa4b4ba9a95b8,0xb0e4b04b72b2b992,0x8b3030eb77b6b6b7,0xf74b7779775b8b5b,0xb7970e4b04ba77f5,0x8b7b6b6b7b77d3fd,0x77bcd6c7d30f7d5b,0x6b0c700]) (by decide +kernel)
def n41_d7_5 := decStates xRoots6 wBank 9 44 [0x2fb2010af0981caf,0x28fe2b0217e26021,0xaf098e8bfb30ff6,0x1317e910117e2601,0x7e261bc26262bc26,0x3fd9c7f158fe911,0x3e96f691dda43fda,0x43f2dc083f2dc04,0x20480e73810525b8,0x6020916e120394e0,0x2eccc042dda4122d,0xa5f0152c5d80872,0x293cbe029f0be021,0x2213e80805221f80,0x34cbe02254be0201,0x6c2f808052d9ec04,0x6cbe02014687f014,0x7029fc042117c043,0x4be0201c0a770100,0x6d02]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l7_5 : LevelN true n41_T 7 n41_d7_5 := n41_g7 (decHints n41_P 1190 [0x39ec35b338b38b33,0xb97f42f333f7d87f,0x7b37ba7f21f3f1f7,0x3933fb3db6b36b3d,0x2328388b34b1e34b,0xb037737b0e4b34b9,0xb7b4b3b7b33b71b4,0x338b34b1e353933f,0x37b0e4b34b9339fb,0x137b37b71b4b0377,0xb721b307d5b3f4b3,0xb9bbb9b731e7933e,0x4b4b1b31b1b21b2b,0xbcbab21b31b2277b,0x9bbb9b34b3393abc,0x37b4b34b1b21b2bb,0xcbcbab21b1b31b22,0xb0ca7043f57f8bab,0x597c8b58b35307fd,0x74b57559954b5559,0xb3a52325f7bdb57b,0xeb31b53ff4f8b511,0xb338b38b33dbb7f7,0xb7b563f353952f3f,0xdb7b337af7b31b3e,0x34b35393938b38b3,0xb98b8b937b37b1e7,0xe759591e8b1e71e8,0x4b4b7b1e77b97b91,0x9bbb9b735e74b7b5,0xb4b1b31b91b31bbb,0xcbab71b31b7777b4,0xb9beb731b31babcb,0x51b51b791e7bb9bb,0xbab71b91b7775575,0x9b39b1e37ebabcbc,0x1b31b39bb3bb9bbb,0xb31b7737b539c1b3,0xabcbcb3cbabab371,0x31bbb9bbb9b34b33,0x31b7737b4b34b91b,0x31babcbcbab71b1b,0x4b1e5bb9bbb9b31b,0xbcbab71b51b773e5,0xb1e05e602fe1abc,0xb1e01e0b1e01e51e,0x9929291511e062e0,0x57c7c00219b21595,0x117552b2baa51515,0x4f572b770e4b4417,0x9b2a2b2baa2b2a25,0xc4933fb72b755527,0xb423232322f33341,0x1f06f7c7c3300429,0xb8b0e2b04b02b4ba,0x87fa5f4b77f5b8b5,0xb004b4b2e0e0f50f,0xb05b0db6b6bdb4b4,0x4b0707093f0c3f05,0xb8b5b8b6b06b02b0,0x6b8b5b8b5b8b1e75,0x1e4b777f5f775b6b,0x4b3e7000db6b6bdb,0x6f17d14b4b6b4b6b,0xbaa4b24b25b65b6e,0xb14b2214b2b4b2b2,0x2b070e4b2b4b24,0xb6e6f17d160b0b67,0xd1e4b10f4b4b5b65,0xd0772e4b10f1e4b7,0xa9997c60b0b67007,0x221992292b914b1a,0x5b5b515144797921,0x24e54b219b212525,0x249b24338851e329,0xdc637b53334b4343,0x4b429b4243431363,0x37b55eb353232333,0x53313249b2423233,0x4b434339332c32c9,0x279b2023207b5333,0x37373003395b3353,0x383866340f957b53,0x3838383a4f5332c3,0xb7b330c6330c37c3,0xf95b337b552d666d,0x23339393fb339940,0xb1af46f46f34c332,0x6967b33375fa3f37,0x11aa11449944dc9,0xc44000306a93c3c0,0x395097b6b1e01003,0x447b500353533393,0x221e122555b5b1e3,0xbb4f5c5fb1f7c3e5,0x2213665db490df34,0xb1e034b422424343,0xf11665b5b73737b4,0x1134baa4454b545,0xba4aa3f7ceb4b550,0x7badd1fd1f0d1f34,0x9fb3337c3fb9fbeb,0x3a2ba3a33375f393,0x31fd1f06f33a32b3,0x7b7be8f3eb7be8f3,0x23200338b38b95b3,0x3373734224243433,0x337b50013]) (by decide +kernel)
def n41_d7 : List (List Nat) := ((n41_d7_0 ++ (n41_d7_1 ++ n41_d7_2)) ++ (n41_d7_3 ++ (n41_d7_4 ++ n41_d7_5)))
theorem n41_l7 : LevelN true n41_T 7 n41_d7 := (LevelN_append (LevelN_append n41_l7_0 (LevelN_append n41_l7_1 n41_l7_2)) (LevelN_append n41_l7_3 (LevelN_append n41_l7_4 n41_l7_5)))
def n41_x7 := toC16 n41_d7
set_option maxHeartbeats 0 in
theorem n41_len7 : 284 = n41_d7.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def n41_g8 {W : List (List Nat)} (hs : List Nat) := levelStep_fast (Wpart := W) (nl := 284) (nx := n41_x7) hs n41_cfg n41_l7 n41_len7 rfl
def n41_d8_0 := decStates xRoots6 wBank 9 48 [0x7f01138bf02150af,0x79e87f011e8bf270,0x7f02350bf020bcb,0x5f0380c5fda87f6a,0x18bf08018bf08818,0x50317c330316e220,0x590062fc1a062f86,0x5f8e40c5f8c80c5f,0x18bf02018bf02818,0x50317c040316e020,0x17e1007176c91fc0,0xe2fc1a0e2fc6a0e,0x7c1e3f8141e5f810,0x65f8402e578442e5,0x5cbf0a85cbf1105,0x54a17e054997e05,0x3044bfb58fe941fc,0x62208976100897e4,0x2fed8112fc66112f,0x225f8f0225f81422,0x3e8]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l8_0 : LevelN true n41_T 8 n41_d8_0 := n41_g8 (decHints n41_P 3342 [0xb05b05b02b002b00,0xd3d2b2ba00a00902,0xc3030c06b06b03,0xea00a00304f0e1f3,0x5ba9fb5b96b06b02,0xb5b0c35b30cfba2b,0xf9a92ba5b6b6b7b5,0xb9b0f914f3c0f3e2,0x2ba2b6ba0007b6b6,0x9f50c31e6b0c7b2b,0xaf558af552c882c1,0xb5db3b4baa5fc559,0x65b6d0f550f51513,0x21f2e5f1f3e55b,0x1bb19b1e160b0b65,0x116f11e3f119b1bb,0x1cb1ab1011b11b11,0x1e05e602fe1ab1cb,0xe01e0b1e01e51e0b,0x5d51df51e062e0b1,0xb5aaa2c882c151df,0xdb53b2b51baaaaf2,0x31f55e5f3b3b55cd,0x2baaa5a2b7c8b58b,0x2ba2ba7752b2b50e,0x77e51df7175db50c,0xaa9b7bb7bb79b717,0xcbcb77ab1e72b77a,0x50d1e8babab77cb7,0xb0c7aa7a2b2ba0d5,0x7a8b8ba1e8b0cdbd,0xaa7a2b2ba1e8b7aa,0xba2b2b2ea50d50d7,0x3cc6baf33a7a72b2,0x33fc33dafcaf3936,0xb0b6691df4b302b0,0x32f1e31c3933fb60,0xc41f393232838fb3,0x3f37bc80df6d6d34,0xb33b314f6c3371f2,0x939363cc6aaa3b7,0xb60b0b63d2b31b2e,0x38b32baaa0a0933f,0x732b2b1e093395b3,0xaaa36b6b7b2b0307,0xf7279b7bb7bb79b7,0x3d7770002777071d,0x3030ab7cb7cb7ab7,0x6b06b2e0a0303030,0x7007a8b5ba98b5b9,0x7a92ba5b6b6b8b,0x6baa1e0a7b6b6b97,0x9b1e107072b2ba2b,0x71df1219b1bb1bb1,0xb10118d2b1121113,0xabab11cb1cbcb11a,0xb1e0a66a1e602fe1,0xe0b72e0a2b2ba1e0,0x60ba0b0ba1e0701,0x4c1514d530f2211e,0xf533f22c882c4422,0xb2baa2b49224c556,0xc83fb4f513bdbdb3,0xb44c4465b5b61154,0x52c2c60b0b62b002,0xb4444c42b2b44945,0x12122411442b42b2,0xae11d1122e122e14,0x2e142e141f0f116,0x1e51e0b1e05e61e1,0x62e0b1e01e0b1e0,0x101711df4b01011e,0xb020525b88000770,0x6b001b1b01b7002,0x5b5b614b0501103b,0x6b6b04b42b2b4006,0x1e055b066b4b0e0b,0x1e04b2b2b004b00a,0x1eaf4c16b02b6b2b,0x10131214c261811,0x11e6f0f14c3b10b1,0x6f04c2e044ca1f41,0x11c2e14c1611e0bf,0x44d31df41460b660,0x2fe41444e107e14,0x1e01e0b1e01e6de1,0x10101014e01e0b,0x10101b11b012b0,0x11140004004b5e06,0xe0a65ba5b65b61e0,0xa2b2ba6b0b0b6b1,0xba1e06b0b0b6b1e,0xb1b4111e02b6ba6b,0x1b1112b7e1411b11,0x41e1f4f1168e11b1,0x66a1e63e101142e1,0xe0a2b2ba1e0b1e0a,0xba1e02b01e0b4b2,0x16181111e060ba0b,0x191e14c221e3f4c,0xf4c14613b10b101,0x6011c3e14c11414f,0x4c2e044ca1f4113e,0x60b4c84f1e0b58f0,0x1df4b02215b88000,0x90204c222010127,0x15b03b06b001b1b,0xa1e04c0101b1f4b,0xb42b2b4005b65b60,0x2b2b6b0b0b6b04,0x3e16161112b6b4b0,0xb10101faf124c14c,0xf51411151610b10,0xf113e60151e1414f,0x1e0430fe0f433f73,0x261811163e0b60b6,0x31971df871df1215,0xe161613b10b10101,0x5181f52f114c14c2,0xb5b5e60b10b10101,0xb61e0430fe0f4115,0xf1616144463e0b60,0x610b10b1010191fa,0x1e64664016e4152f,0x42f4ce0f4c4970f4,0xf60b440b0b440404,0xc441e0b2e0e4f0d4,0x4f58af573f22c882,0xfc5e0f221470f228,0x3b2baa2b22a1f151,0x70f4552c2c3bdbdb,0x3f53f1e0f1a4f144,0x445b65b62b2b13f6,0x2b444c42b2b4444c,0x5e144460b0b62b00,0x1f1169e10119b444,0xe61e102e14441118,0xb1e093391e0b1e05,0xe01e0b1e012f01e0,0xf96f24c152161611,0x82f81f52fab1dfa6,0x65b5b60b10b10101,0x665b0bf64f665b5b,0x5b0065b65b643f5b,0x4c1e511160b0b6,0x86f45554560b0b65,0xf0b0bf0f64b5004b,0xdf0b6eb0056a70d,0x4400b06bf0f60ba7,0x1219b1bb1bb19b14,0xb2e41b42111571df,0xb1ab1011b11b1111,0x93f1162e1ab1cb1c,0x1e61e102e13e4111,0x1e01e41e0b1e01e4,0x7e2a221e07e41e0b,0xb52e21b221b2222b,0x24a2b2b4a1e84b54,0xa1e80e3b4b3b3b22,0xb2b2baa4b2ba2b2b,0x3b2baa2baa9e81e3,0x20092726e3b2b3b,0x9aa695b613317792,0xaa60b0b671b1b72b,0xb9492b429922c889,0xaa9a92b93b97b3b2,0xdf4b52120e2b9a99,0x351df111524b2061,0x72bbcaa65b5b61bc,0x60b0b6774b0e1b2b,0xb4b425522c882caa,0x4b3b99442b2b34f2,0xb2b3b3b4b4b00fdb,0xb2b2ba2bbca9aa92,0x3baf3911e2b4b2b4,0x494469cc6841df19,0x916f99232fc39212,0x49992c60b0b62b00,0x4948982c92b44494,0x942b9a8f99292924,0x2ba9ad8f2b94442b,0x252f0f153b7b93b9,0xf334552152688612,0xd0b50b3b3b550005,0x8f5354c55527f3be,0x9ca5f561f9c9c35f,0x3b5f532e522f59c5,0x4d4d55eb585fb6f5,0xf5535f5568f4d55,0x9c9b61f4524c2543,0x5e3f5259b5bb9cbb,0x1b57b8ffcb5f5251,0xb5abab4d4d751beb,0x61fab5cbcb68f4dc,0x3f54c554c61f9c9c,0xeb37f03f530f47fb,0x9c59c4c1e4d17feb,0xceb9c61f9c61f9c5,0x74f559c61f9c61f9,0x4c54c5eb54c55f55,0x4d525feb5eb95f55,0x10eb4deb0e4d568f,0x861001110707a0a1,0xb0b5c0500255268,0x9d4ac05b05b0005c,0x6b06b001b1b040,0x2d6b00055009d0d0,0x2ba7a774a27224a7,0xe1b2aa7aa27a7a7,0x4a0e1b5e7a772ba7,0x50d1e8b3e747a777,0xcdbdb0ca2b2ba0d5,0xa1e8ba8b8ba1e8b0,0x2b2ba50d50da1e2b,0x70d7a0da2272b2ba,0xd0d26886133122a,0xd3b0b0b3b8c1c002,0x6c4008b5b5b8bac0,0xd770d0e1b8c740d,0x5b5b0d00d00c6b6b,0x206c6c08c01c0d8c,0x86100122070aa0a2,0xf3b03c0020da2a8,0x92f5b1e03b90f9,0xe1b0040a48c08b5b,0xd06b06b07000,0x8861331aa0003c0d,0x737a3a705f725526,0x3b0b0b3b5500aeba,0x5bebeb0d8c0d00d0,0xf5b8b5b8bf2f8b5b,0xfeb44eb550092fc3,0xdf71b1b7425feb35,0xdb6b72f6b0c0c120,0x61bf33ebeb05050c,0xc332bf93bd638883,0xbed0b33beb00353f,0x2c9552e3933b3b30,0x4433967f3fb332c3,0xc7b33aa4bb6f533,0x63bf337b53db7b33,0x3531b2e0bd638883,0x3b30bed0b33bac35,0x8b95b3351e30903b,0x5350062f35b338b3,0x90df7b3ac0307733,0x8c777b53db6b36bd,0x9b77bb7bbbb779b7,0xe747774b7470009b,0xab77cb7cbcb77ab1,0xb04b3030303030ab,0x96b06b00ac007034,0x75b8b5b8b98b5b,0x759595b6b6b8b7,0x6b7b70077b6b6b97,0xb1e107074b7b6b4b,0x41ac119b1bb1bb19,0x11441e16a1df4b11,0xb11cb1cbcb11ab10,0xe05e68e14b7e1aba,0x1e0b1e01e51e0b1,0xf594411e062e0b1e,0x4251e82244915101,0x3b4baa5449587f59,0x51e81159a7f9511e,0xb0b3b55c9d005222,0x2525522525c5c3b3,0x1b11b1b01013b522,0xa050201e8227701b,0x13b03b07000e1b00,0xe5201e8110009f05,0xc3b3b0b3b6b5c221,0x20225000522025c5,0x1df2123b03b6b502,0xe2122ce1811222f3,0x3b3b1e09e8de100f,0x41df911e00e3b0b,0x101419431616111,0x6888961d190b10b1,0xe0b5c1e011299266,0x119191115c5c61,0x16f919161611160b,0xb10b10101e19441,0x19112121d9129111,0x9992928666898611,0x5c5c61e0b5c1e011,0x9191818122260b00,0x2196e23b13b10101,0x20252522e8668288,0x3b1e095953b23b20,0xb5c0b3b0b3b5c5c,0x441505b05b0003b,0x4054440101581df5,0x50006b06b001b1b0,0x860005010198f501,0xb6b5c0500525286,0xb056b50005c5c50e,0x49193e1916161116,0x9191110b10b10101,0x868612121d912111,0x1e060b0011929299,0x5c0b0b5c]) (by decide +kernel)
def n41_d8_1 := decStates xRoots6 wBank 9 48 [0x3b01044bf02044bf,0x48fe040897c05089,0x48c5fb547e6a8fe8,0x5f8607f02060bf02,0x40bf06840af33840,0x40817e050817e4f0,0x404102ec04102fc0,0x222fc0a272f6da37,0x40445f8d4445f8cc,0x71e088bf06888bf2,0x17e0d4b97e041117,0x5c2dc0a332fc2a33,0x7c041e2fcb83b834,0x2352fc1a352bc3c3,0x86a5f8106a5f81,0x2a5fb007f020d4be,0x2854bb02054bf1e0,0x4a05fb347f338fe0,0x5fb387f02140b702,0x507f01050]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l8_1 : LevelN true n41_T 8 n41_d8_1 := n41_g8 (decHints n41_P 3458 [0xdf91419431616111,0x1610b10b10101671,0x19192e191d3f9116,0x29286860b10b1010,0x2e0c6f0960b00119,0x4251e8225c0b0b5c,0xfc5944144959af59,0x21e3b4baa5449151,0x838f591915155225,0xf3b522525252221e,0x2225c3b3b5c50097,0x22de19b222111811,0x5b868668e1d3f112,0x3580b83b80808686,0xe03b0e0b63b1e035,0xdc11e063b0e0b3b1,0x194182fd3f9dc616,0x104b17b1df7af949,0xb6965b60b10b14b0,0xb65b0065b6965b65,0x9929929595960b0,0xd1e0511160b0b650,0x7f1d60b390df0b69,0x60b0b6904f0024fb,0x1bb19b122200b06b,0x1411b2e21b29b1bb,0xb11b1114111681df,0x1ab1cb1cb1ab1011,0xe105e1d6f113e21e,0xb3b1e0be29e81e21,0x9b12221e00e3b0b3,0x15e45e29b1bb1bb1,0x1cb1ab1011b11b11,0x5e281118111ab1cb,0x3b111011101115e4,0xe25e81e41e23b111,0xe41e281811e07e49,0xe41e23b13b101011,0x3b03b7e49e25e81,0xe8641df1531bf351,0xf55434fc35414251,0xed3b53beb00522e3,0x5828552225221e3b,0x554452252522e82c,0xb51e3b5aa4b455f5,0x44941d193b53bdb3,0xb2994194336cc961,0x939c7f60b0b69004,0x7f9a3f1e959394bf,0x9d7f39995bffd99c,0xdfc4fc4f942f41f3,0x9d9906f75f97ba80,0x49492997b97b9b0f,0xf99b9bb5bb99b529,0x75291516f925fcd7,0xbcb9ab7b791b51b9,0xf999fd9c7fab9cb7,0x45f942f95f5f99c5,0xd5955997b97b99d9,0x7bfd9dfdc7f5c7ff,0xa8f929f597b01ffd,0xd59d57b97b959595,0x1f7b5a80df01f7b9,0x8c077b01f01f7b0,0x4ba00675b7707011,0x66b770b0b7707a7,0x4b021b1b25b8800,0x6b021b1b01b220a,0xe074b4b00700053b,0x7727270704b6b71,0xb2e7077451df7702,0xe1b3e72b2e70e1,0x4b77027707720707,0x11fdb77077706bf,0xbc039f05b05b0777,0x6b06b02b4b04b4b0,0x5b8b5b8b5b8b5b8b,0x2b1e4b2b5b6b6b8b,0x6b4b6b2bdb6b6bdb,0x5b710001e7074b4b,0x6b1e74b74b7008b7,0x5577640df7b7788f,0xb1b28b888b78c777,0xb8c1b227a4b4ba21,0x4b4b3b6b6b3b21b1,0x5178c4b4b78c0907,0x1e8541df1533bf3,0xb51b7371b01b1102,0xe3bed3b53b221e51,0x8ac39f5522202221,0x220225022e88b582,0xb1b51b775a55a3b2,0x5553bdb3b51e3b71,0xc614b3534b150e3b,0x8a1df2b4b4006ccc,0x7bf34b74b7442b2b,0x9e61dfd61df4b737,0xc1d64b0bad0b4b69,0xb2b4baaa0a0557c7,0x22b2b88b88b2b2b4,0xb08d02b000909525,0x71b1b2b1b774b0e2,0x1df54b2b3b6b6b3b,0xb542a1e8441df556,0xa1b44a442b2baaf2,0x53b221b41b72b71b,0xf05025521e3bcd3b,0x2e21e828822b4b8b,0x23b23b1e2a222a2a,0x1b2b1b7753b0e2b2,0x8854b54b53e3b71b,0x4a42ba2b4b2b4a4b,0xb2221b41b2b2b1ba,0x7c887c4b3b54b4b3,0x2b59f5549fa2b2ba,0x3bdbdb3b2b2baa4b,0xb8a82b8587c82b8a,0x2baa2baa22287c83,0xa4b2b2b3ba2b2b3b,0x3bdb53b2b1b2ba1b,0x8a7a73b4b2b2ba3b,0x21e81e3b1e41e21e,0x81e41e21e3b1e41e,0xbd9e83e44e24221e,0x9bf35b2e85bde89b,0xb35b35b35b343f5b,0xbf3abf59e85b8835,0x3dbfcbf67f322f5b,0x60fc1f7b62f30e5b,0xfc1f20f7bc1f3c1f,0x7bc3f5b5b560f320,0x5b7bc1f7b520fc1f,0x3232dd332425bc1f,0xf1c3411635b63344,0x4b4b30a0334433eb,0xf63888363360b0b6,0x112233fbf932370d,0x30b00f0b33b6c003,0x95b1c13191313b3b,0xb21b1b02027b1c00,0xa11635b6037031b1,0x6b7030e1b00a369f,0x20886006b0b0b,0xb03b1103032203,0xb6b95b0101030131,0x11e615971df180f7,0x4b080f2e041c1c41,0x2180f26181111e0b,0xb1100f0b11010131,0xb66111c111513b3,0xfa111e61bcac1bc6,0xbc0e1b00abc651d,0x21bc26181111e0b7,0x12cf1c111cf0cf11,0xc13b3b1100f0b110,0xbc06611011e7f11b,0xb5b5b8b5560b079f,0x2881df1c5d242008,0x8c745d1c4445d25d,0xc6b6b5d775d0e1b,0xb5b8c79f31315050,0xc1c005d25d286865,0x3b1c0b00f0b1c3b8,0x388f8c0e1c008c3b,0xcaf341163cc682f3,0x32fc332424433daf,0x1df4b302b0334432,0x191313fb60b0b646,0x68695b3e7f33311c,0xf0011f5f39232328,0x3099f89f37b290d,0xac1bc3b0b0b3b38c,0x4b4ba111e61b111b,0x111e0b7070e1b00a,0xcf4b2e1bc2216181,0xf0b11014cf4b113,0x110114b113b3b110,0xf13c60b077070066,0x3c8883c3c13c671d,0x3c3b1e01123c9266,0xf61e13b3b3c0e90f,0x1413c4312c611a2,0x13c111910b10b101,0x883682f333c3c001,0x422332bf932bd638,0x311223434fc3322,0xb3b30bed0b33beb0,0x3695b51313331913,0x344311a2f35b632c,0xb0c633004b403f53,0x12b17b5006db0b30,0x66a5b6a1112b118d,0xb0ba1e0702ba2ba,0xf111611163e160ba,0xb1e10114cf1115c,0x1d60df0b1e1c60df,0x1e0b1e01e65e107e,0x8fe41e01e0b72e0,0x1012cf16cf16161,0x70075b65b60b10b1,0x60b0b6700760b0b6,0x24422c882c550707,0xbaa4b119ff7f4224,0x3f7cf553bdbdb3b4,0xd0f550ff3f53f7f6,0x1c91c926ffb26ffb,0xdd50df9959f8cf0e,0xddd7b31f6c6c9cfd,0xbbfb9b3fcf3f37bd,0x3294349239bfbbb3,0x1b6c7341c232acf4,0xb3cb7bab37bcf1b3,0xa9f393fb3fbab7bc,0x3f53fb9f31c338f9,0x937b37b36c3ccf31,0xb1cfb26ffb9fb26f,0x7bfbdd7b26ffb6cf,0x7b98bf96c91c9dd9,0xfdd7b6c1c6c1c7b9,0xdddd7bdd7b1cd50d,0x75e00e1b9b0e1b7b,0xb0cfe10e1b5e0700,0xb94b91e0b5e64e14,0x208860066e0b2,0xb7301b01b2202203,0xb03b1103031b21,0x10103303100103,0x5b35b638b3695b6b,0x1b01b703a17f3a11,0x6b0b6b0b2d6b301b,0x403030306007b0e,0x301b01b440440300,0x3000b06b111b41b7,0x1a0a00101303030,0x5b6366b06b00104b,0xb7032b6b00119339,0xa6b0b0b6b01b1b01,0x2b2b425522c882ca,0x51df075705074b74,0x2b3b4bdb3b2b4b02,0x65b6a2ba4b31312b,0x2b992b2baaa9a95b,0xc360b0b671b1b72b,0x4b38b1df03dc030d,0x31b04a4003004a0,0x6b06b2b4b01b41b,0x33fba2b5ba9fb5b9,0x5b6b6b7b5b005b5b,0xb92b0099339a92ba,0x6baa1e0a0007b6b6,0xb2b01b04b0e2ba2b,0x106b06b36b6b7b31,0x8bb89b8111b01b01,0x221b21b2229b8bb,0xcb0ab02224070004,0x1011e28181ab0cb0,0xe81e201010110110,0x3b6b3b3b72e0be29,0xb2f5b2e03b1e00e,0xdf3c02428c08b5b0,0xb0403c4440202c81,0x100506b06b001b1,0x3c25d28683c0001,0xb3c0e90f3c3b03c0,0xd116b00e3c0003b3,0x8f431dc611cc6111,0xb10101041df91410,0x3c13c2e191610b10,0xb00119292868601,0x90f3b2e0241df096,0x2c9f82221223b90f,0x19e2f31dfe31df3e,0xe8681e106e12221e,0x3b1e0327f3341dfd,0xb0b3b3b1e03b0b1e,0xb1bb19b1e11e00e3,0x41211b11b1219b1b,0x11b1214111e81df1,0xab1cb1cb1ab1211b,0x61e109e1541df3e1,0xdfa1e0b1e0a66a1e,0xe01e0b1e0a36f441,0x4441e060ba0b0ba1,0xf1219b1bb1bb19b1,0xb11122e4242111e3,0x1cb1cb1ab1011b11,0x111641df1162e1ab,0x1e41e61e102e13e4,0xe0b1e01e41e0b1e0,0x6181f0f111e07e41,0x1010131eaf512152,0x151113b3b11ed0b1,0x54115b5b5e611515,0x4463e0b60b61e045,0x44d31dfc31df7e41,0x5e65e14445e16e40,0xb1e093391e0b1e0,0x1e0b1e0741df01e,0xb1bb1bb19b12221e,0x11411116f1415e29,0xb1cb1ab1011b11b1,0x41df113e21e1ab1c,0x1e09e29e81e28e18,0xc551e00e3b0b3b3b,0xf7f422424422c882,0xdbdb3b4baa4bdddd,0x41dfa4fe41df553b,0x5b6f7f151051df5c,0xf0e3c80f3c80f5b6,0xdf80f80f49fa41d,0x6e5f00b41df19f06,0xbb1bb19b1e160b0b,0x12141214141219b1,0xab1011b11b111412,0x41df3e1ab1cb1cb1,0xc1e68e1f41df2e1d,0x9f3c1e0b1e03c663,0x1e01e0b1e03c80f1,0x1e060b3c0b0b3c]) (by decide +kernel)
def n41_d8_2 := decStates xRoots6 wBank 9 48 [0x2f02834bf21034bf,0x697e040697e3c069,0xd2f8240d2dc040,0x358fe7c1fc8a3f81,0x14885e93c7f358de,0x3020c8bf02084bf0,0x2587f1c8fe021917,0xa5b2fda63fdb87f,0x51a17f6f1fdac3f8,0x1087f3d8fe341fc0,0x3f02014bf1e014bf,0x68fe130297e02029,0x4523f8fc7fb80fe7,0x3f238ff721fee23f,0x38fe040395e04039,0x4243f9b47f038de0,0x5f84c085f808085f,0xe87f010e8]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l8_2 : LevelN true n41_T 8 n41_d8_2 := n41_g8 (decHints n41_P 4202 [0x12bc1bc3e1616111,0x15cf511c71df4b1,0x70df0b1172f0b11,0x6110114b11b11b11,0xa4b4ba70700113e,0xb071e0b7070e1b0,0x21df121526181116,0x1481dff71df118c8,0xb11ed0b11016cf51,0x1dcfbc1bc2e163b3,0x115b5b5e60b11101,0x1b00a37fd9fa39f0,0xecf2e0b60b67030e,0x707070700e1b60b0,0x2b7707a703d7770,0x777011fdb7707a7,0xf7079f0ecf05b05b,0xb02b2b07a707751d,0x5b8b5b8b6b06b0a2,0x6b6b8ba8b5baa77a,0xb2ba7a7851df7a5b,0x7a0e1b0c6b6b0ca2,0x112b2ba2b6ba77a7,0x2b1491b71df16161,0xd0b1101aa144118d,0x1dcf161611d0b11a,0x4b01101a1a2e1e7f,0xbcd9fbc1e60b10b1,0x60b1e02b114b045f,0x1e0b01b1b01b704b,0xb4b425522c882caa,0x14b1442b2bda1df2,0x931df4b151fcf54b,0xddb4b3b2b4ba31df,0x9f12b2b3b3b4b4bc,0xb65b64baa2bccf1d,0xb4b2b2baaabca2b5,0xb774b1e2bbc2b4b2,0xe160b0b671b1b2b1,0x11c71df111611163,0xb1e101142b113cf1,0xf60df0b1e1e60df0,0x5e65e102e14b7e1,0xb72e01e4b1e0b1e,0x11e062e0b1e0701e,0x1db1df4b1dc616dc,0x442ba14b2b414b4b,0xb14b0b12b4b0aaa,0x5b6a65ba5b65b64b,0xba60b0b65b0065b6,0x2fc51dfa51dfa2b2,0xb64b2b02b02ba3f3,0x2b0002ba11160b0,0xb04b2b2b6a2b0baa,0x60b0b62b1b1b2b01,0x53e21e822200b06b,0x351df383fb4fbaf3,0x9b141df81e3b3eb3,0xe29b8bbbb88bb89b,0xf51df434d5fc3455,0xab3b3b731beb1b37,0xbcb350df3bcb3bab,0xb59e29e81e2ab3bc,0xe3b350df3b3beb5e,0x392c3fb32c2c4444,0xa2b2b3e43a7f91bf,0xb39b2c37b37b2b3a,0x1f9fc3299b3bbfbb,0x161df2b22e424230,0x1b1b2ba1ba261df7,0xab3cb7bcb3ab7b73,0xb2baa2b1e492cfd9,0x92baa91e47b2c0c7,0xb0a2ba2b7e47b97b,0x1e21e8771b08c71,0x708c08c0704b04b,0xb8bb8bb89b83b03b,0x4b747221b21b2229,0xcb73bab3b2224777,0xe2abab3b3bcb3bcb,0x78c08c077de2de81,0xe3b02e3b4b3b3b7,0x21e878c361df73b0,0x3b4bf6f461df4b1e,0x3b4b74b71e21e81e,0xe81e20e3b790df3b,0xe3b790df3b3b5e25,0x9f03bf3030307770,0xc007451df0303030,0xbb39b8b6b06b0708,0x31b91b0209b3bb5b,0x43e6f54f7bf344b2,0x1b8c01b022361df7,0xb3cb6bcb6bab7b27,0x75b8b5b8b98b5b9a,0x61df95b6b6b8b700,0x77b6b6b970074b95,0xdf7b6b88f6b7b700,0x6686888660707640,0x6364f65b1df362e8,0x8c9f86bd581e6363,0x6bd6bd656bd6bb88,0x5687b8585858584e,0xf2c3a5f5761df32c,0x8b30c2d0c38b661d,0xdf7bdb360f660f6,0xf52d5663a0dfdb3a,0x60f653a0df60f6f2,0xd9149419fd62d2d6,0xc93c9396b1df9341,0x6cc9cc69a51df0e3,0x108f433898fd9dc9,0xb0b64b00901f994,0x32c61df399b61df6,0x90df65f65f94c92,0xa9aa61df961df97b,0x3197c3b7b93b9e2f,0xa0993d6f91cb1df9,0x988b96cc692baaa0,0x4499fa1df2b94008,0xf992324a1df39292,0x92b60b0b62b9111d,0x92b2b1e090099292,0x6b6b3b71b1b91b77,0xdfa2b2ba1e21e83b,0x2b8cff1ff61dfa41,0xe2de81e21e3b2baa,0xb1ea4e22b22a2242,0xba1ba2b0e3b2b3b3,0x1151161615e3b2b1,0x1faf124c4125414c,0x5b5b60b10b101015,0xb9b6bb5b9b65b5b6,0xb65b0065b65b6bb5,0x56f58af5511160b0,0xc52560b0b65004c5,0x1b07171df254d5f,0xcb0bababe3f6751b,0x5ab6cbcbb70df0b,0x3f60bb70df0b6eb0,0x99926f92c00b06be,0x929fc929fbf992bf,0x97b97b9aa2b3e4dd,0x99b2cbb59b992c59,0xc0c7b2baa2b1e4bb,0x92b2baa2b96e47b2,0xa79442424447b97b,0x9cb7bab972b1ba1b,0x1a2ba2b7e4ab7bcb,0xb0211b0210101010,0x10110110014b011,0x9b0bb09b0965b601,0xb6b1e05b65b6bb0,0xb9701b0001b06b0b,0x6b0b0b6b72e04b94,0xb0ab011140700040,0x6b0b6b1e0ab0cb0c,0x201b02ce04b6b0b,0xb5b9ae08b1df001b,0x5bbb09b0bb09b095,0x59590701e6b1e01e,0x5af000401e6b3e0,0xb0ab0101b01b0004,0x2d2e6b1e0ab0cb0c,0x12521555341df1e0,0x59b1df5351c2f0f5,0x2c52c868691f91f3,0x1252abf591f2c91f,0xb53beb005334d3e5,0x71df533b3b50bed0,0x50c0c55aa4b44357,0xe25e855eb55dbdb5,0x3b2b31ea2b2b5e48,0xb89b8bb89b81e25e,0xb5e402fe25e81e4b,0x3bab3b731ba1ba72,0xe3b7e4ab3bcb3bcb,0x51180f1151161611,0xb101013e4280f112,0xb65b5b65b5b60b10,0x61e4bb5b9b6bb5b9,0xb2b6e460b0b65b00,0x44460b0b62b2b002,0x2b1b01b072b44242,0x4ab6cb0bcb0bab67,0x21bc0bc000b06b7e,0x3386fbb1dfbcbc21,0xb661df8b86865b5b,0x252dbfcbf5b8b5b8,0xf381df51b0055001,0xf4b3b0b0b3b33505,0x730ac034b85fa71d,0xf6b0a0df2d0a0df7,0xdf72f552ddb6b72,0xb0bc0ac05b05b00a,0x4b04b4b0271b0271,0xb6b06b0700ac004b,0x9b7bb79b75b8b5b8,0xb70075b8b5b8bbb7,0x1b0ac71b75b6b6b8,0xbdb770ac071e4b10,0xe747774b747db6b6,0x77ab7cb7cb7ab1,0x74b4b6b4b6b4b7ac,0xcb1df306e21e8070,0xb03b07000703b1f0,0xbb89b8bb89b81e23,0x4bbe21b2221b29e8,0x74307fc8f4a1df34,0xb3bab3b771b01b07,0xb3b7007ab3bcb3bc,0x616103b01e3b72f3,0xc1b1251b1bc11511,0x4f1db1dfb71df12b,0xb5b60b10b101015f,0x9b6bb5b9b65b5b65,0xb670075b65b6bb5b,0x7700771e511160b0,0x15f5fcf54560b0b6,0xbab6771b01b07745,0xb67007ab6cb0bcb0,0x707070df60b72f0,0x10c1df53158c5050,0x5b5bacecf55393f5,0x6b2f55b8b5b8b58b,0xdf53445525200868,0x55445443d5f553a1,0x71b1b51b775495f5,0x5005db6b56b0c0c5,0x3b3b50bed0b53bac,0xf3fb72fac555005,0xf151333d3f919134,0xb3eb3dcf33381f52,0xcc63dc3695b37b37,0x3923232118686cc3,0x2447fb3f33443c5f,0x4b443232fc3324,0x116ad0b30b1d633,0xe71dfd71df37bad0,0x223b0b0b3b3ac030,0x313d41df51552225,0x526e8c2f5828a9f5,0x4f55544552525222,0xb443151fc5344547,0x23bcd3b51e3b5aa4,0x1e3b500081df3b52,0x3fb95a9f3352e393,0xd36bbf3fb33761df,0xf53c5f393983868b,0x1df4333b5f53771d,0xd7b33fc7b33eb3a7,0x1df181df37b5353c,0x30b3b3b33ac03028,0x11919161613bed0b,0x101492149219119,0xb65b6965b60b10b1,0x6bb5b9b6bb99b65,0x599af5960b0b65b0,0x901f929fc92987f,0xd1e0511160b0b650,0x5b90df60b16f0b69,0xcb0bab6791b01b07,0x1e800b06bab6cb0b,0x91df717a2b2ba1e2,0x21e3b72baa1e7179,0xbb89b8bb89b2e81e,0x7e21b2221b4e25e8,0xa2baa771ba2b71ba,0xb2220e3b2b3b3b7a,0x3bcb3bcbcb73bab3,0x7c7c8b3e3babab3b,0x1df2ba36f5536f8b,0x4b7bf4b152ba2b8a,0xcdbdb0c7aa74b51,0xb8ba8b2ba7c8b58b,0x7aa7bb59b8bbb4b9,0x2baaf2ba7c8b7c8b,0x71b2b22b1ba2a2ba,0xaa7a7775db50c7aa,0xba272b2ba2b2ba7a,0xbcb4b4bab5271ba1,0xa7a7abab4b4bcb5c,0x1fdafcaf1c3e21e8,0xfca81df41cebf1ca,0x6c651dfddacf4a1f,0xb2e81e21e3b69f6c,0xfe25e8bb89b8bb89,0xdf3b3b6c1c6c1c07,0xb6c7781df0e3b890,0xb3bab3b744f1b6c1,0x1011e3bab3bcb3bc,0x411b041010101010,0x5b601010110111b0,0xb0bb09b0a65ba5b6,0xa6b0b0b6b1e0bb09,0x1e070200020a2b2b,0x1b0001b06b0b0b6b,0x2b6ba6b0ba72e070,0xab0cb0cb0ab0111,0x1b0401b04de071e,0x9b0a5b5ba1e5b5e,0xa1e6b1e0bb09b0bb,0xe04b0200020a2b2b,0xa6b6ba4e0701e6b1,0xb0101b01b0002b6b,0x1811e0ab0cb0cb0a,0xf113c1108f113e28,0x13b1010143c11408,0x9b8bb89b2e81e23b,0x1e03c07fe25e8bb8,0xe3b6af3b6af3b3ba,0x51f1b01b07b81df1,0xb3bcb3bcb3bab3b7,0xeb1df7c7c03b03ba,0xa4142b2b1a0a0b7f,0xb2b32b34b2b4baa4,0xb5b8b5b8bcc6cc64,0x4b9891df9ec2becf,0x75f23f491df961df,0x4048d4b2b44b92b9,0xb8d02b8d02b2b001,0xad0b4b6331b000e2,0x2b02b2b031d64b0b,0xb2b7b0c6b6b0c773,0xf397c3ec37cfb2b4,0x741df2b324f9fb1d,0x34b4b2b312fd4f2b,0x37b37b2b2b32b32b,0xfbecfbec2b9fbec9,0x8b3ec38bfbecfbec,0x1df9ecfbec7becec,0xf94b9191df92b909,0xf971f3591df3a61d,0xa1df4b2b7b97b906,0x12fe4fd4f4b8d2bb,0xe2b3d7b2be9fdb2b,0x3d7b4be9fdb7b1b0,0xb03d3db7bdb33d7b,0xb089f0d71df05b05,0x704a1b0471b0a02,0xb8b6b06b0702b02b,0xb79b7a8b5ba5b8b5,0x78b0ec077bb79b7b,0x7a2b2ba5b6b6b8b7,0x2b01e7272a1df72,0x71ba0c6b6b0c772b,0x2b07a1001b08d72b,0xba2b6ba7a8d02b00,0xb7cbcb77ab1e72b2,0xb0772b077abab77c,0xdf241df8becec8b2,0xe4f3d2b99fc6fe71,0xbdb3d72bf81df72b,0xbec8bec8bec8b3dd,0xc8bec8b78bec7ec8,0xdf72bd8f291df2be,0x73ddbdb3d794f391,0xdb2b78d2bca1df4b,0x7e9fdb73ddb2be9f,0xdf308b3038b03ddb,0x51df06e4398f00c1,0xb96b06b0702b0077,0xb3bb39b8b1e498b5,0xb6b6b8b7007bb5b9,0xf9233a1df3291e45,0x1b47b6b6b9700777,0x1df76e401e41b444,0xb771b2b01b03d7f8,0x7ab3cb6bcb6bab7,0xcf1f71df1616107,0x2b1b12ba118d2b11,0xb10b101014a1b14,0xba665b5b6a5b65b6,0x7bb5b9b6bb5b9b65,0xdf2b2ba60b0b6700,0x4b24b2ba34f2bda1,0x702b074b4b24bfcf,0x72ba11160b0b64b,0xb2b0b6a7a8d02b00,0xdf62b60bae60df0,0x1b2b01b03d74b7f6,0xb0bcbcb4b0bab677,0x2c2c0707abab4b6c,0xe41df144470f4455,0x2bb9f7cf313f41df,0x44cc6cc682c82c2b,0xf5bf5252b61df249,0x2b9470f42b2b4429,0x8f44360df260df44,0x1df223151fc53220,0xb2ba2ba291df2b09,0x62b002b3bdbdb3b2,0xf3e353933fb60b0b,0x36fb33fb3c51dfb9,0xc61df39cc3cc63dc,0x3b3f3e0f39d7f393,0x337be80df7d7d47f,0xeb33591df491df32,0x1df4b337b37b3c0f,0xb30b1d6332b03079,0x4b02fd91df4b6ad0,0x9cf21fb91dfb41df,0x8b7c8b82c82c2b4b,0x22b2a5da2b2b4b7c,0x4b2b52b2baa4a424,0x1baa1e2b5d2b2424,0x2ba2b3b4bdb3b2b5,0x4b2b0cdbdb0c775a,0x5d97f081df5d1e8b,0x171a1df717a2b2ba,0xcdbdb0c72baa1e7,0xbb79b7a8b8ba1e8b,0xe8b78baa77bb79b7,0xa1ba471b7a2b2ba1,0xc5ddb5d77a2ba74,0xaa2baa271ba271ba,0xab1e72b2ba2b2ba7,0xa772ba7ab7cb7cb7]) (by decide +kernel)
def n41_d8_3 := decStates xRoots6 wBank 9 7 [0x26022fccc3f9f87f,0x66b0fc121dc263f8,0x40297]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l8_3 : LevelN true n41_T 8 n41_d8_3 := n41_g8 (decHints n41_P 537 [0x5d555d8b57f57f8b,0x53a1df51941df1e4,0x51df7e21dfd21df1,0x8b0cdbdb0c72baa8,0xbbb59b8b1e45d8b5,0xc8b7aa7bb57f9b8,0x55d77aa776e40c8b,0x9e4241b4241b455d,0xb5ab0c771ba1ba77,0xdf72ba7ab5cbdbc,0xa1df2ba1e21e8a53,0x4a1df4b14b2ba2bf,0x21e3b7aa74b4b14b,0xbb89b8bb89b2e81e,0xce21b2221b4e25e8,0xe3b2b3b3b7aaa7a,0x3bab3b771ba1ba77,0xdf1e3bab3bcb3bcb,0xdf3f535051df5c41,0xc8c2f52cfd55fb5d,0x1df29f2e59598582,0xdf11e574f55995f6,0xb57bfc57b5eb5b91,0xb3b552ba5ac91df4,0x93fb3fb3bcddb553,0xff3fdd33e0f35393,0x955937b37b3eb3d9,0xb861df9bfb5fbfd5,0xd11dfbbfb9b3bb39,0xfbfd7bfdfbebfbbb,0x959d7f01f959597b,0xeb5b5f4d57b97b95,0xdffc7b5cdfc7beb5,0xb30a1df7f91dfe91,0xfc7b731b1bd2feb1,0x3cbcbcd7bcb3abab,0xf161617bfceb7bab,0x12b18d11cf1481d,0xb65b65b60b10b101,0x4b60b0b670075b65,0x708d074b48fea1df,0xca1df760b0b66bf,0xf60be60df0b678d0,0xe41e81e20707f60d,0x2baa2b1e4de25e81,0x40f591e3b7e41e3b,0xdc5b1dfdcfb40f95,0xfb40f59bf40fdc33,0xffb40ffb40f33fb5,0x3f1d97bfb40f7b40,0x92336b1df295959d,0xdf57b97b959594bf,0x3242343f8f5349b1,0xb3eb34bbb1df4323,0xf52f3ad7b382f7b4,0xbd1f5d1feb581ff0,0xdf82f7b5ad82f7be,0xb3e1feb3fb1dfeb1,0x7b82feb7b37b37]) (by decide +kernel)
def n41_d8 : List (List Nat) := ((n41_d8_0 ++ n41_d8_1) ++ (n41_d8_2 ++ n41_d8_3))
theorem n41_l8 : LevelN true n41_T 8 n41_d8 := (LevelN_append (LevelN_append n41_l8_0 n41_l8_1) (LevelN_append n41_l8_2 n41_l8_3))
def n41_x8 := toC16 n41_d8
set_option maxHeartbeats 0 in
theorem n41_len8 : 151 = n41_d8.length := by decide +kernel
def n41_d9_0 := decStates xRoots6 wBank 9 18 [0x7e171fc1c3f8187f,0x43f8407f230fe111,0xa8fe351fc663f88,0x7ee63f8347f280fe,0x7f1e0fe051fc643,0x87f02]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l9_0 : LevelN true n41_T 9 n41_d9_0 := levelStep_fast (nl := 151) (nx := n41_x8) (decHints n41_P 1650 [0x19b6bb1bb69b1444,0xf223fb0f139f48f2,0xb0d0f1170df30f51,0xb0bab1821df01b11,0xf6160bf1ab0bcb1c,0x31f21f142f94f10b,0x2f14e5f430f51f44,0x5b60b10b141f0103,0xb65b006465b45b6,0x71f4f1f33f460b,0xb42b40460b0b602f,0x6b870df64770df0,0x298f222c5f22200b,0xdf2e29b2bb2bb29b,0x2fbf21b21b222840,0xe21e8ab2cb2cb2ab,0x2b2b63f4f1f13f41,0xe848841e21e3b53f,0xb41e243f2e243e25,0xe3b4e40df3b42b42,0x72ba50f72bad0f73,0x2ba279babb7bba9b,0xab71b41e1b2ac0f7,0x2f92f8babacb7cba,0x4a1ff6fe4fd4f8b9,0xcdbdb0c1e1b42b2b,0x8b2b492f8b92f8b0,0x492f8b92f8b1e1b4,0xdb0c84f2e1b42b2b,0x2b2b42e1b41b0cdb,0x89b12221e1b2b2b4,0xf44fb1f9b6bb1bb,0x86fb0f11cf52f41a,0x11df01b11b073f14,0xb5ccb5ccb5cab5c7,0x6f244fb1f226181a,0xa6f21f154f81f129,0x868628821e5c0101,0x83f293f21e5c8086,0xf4f5c25c264f202,0xe5ca90df5c5cf6f0,0x9b47af4445bf4444,0x840df449b4bb4bb4,0xb42b41b41b444222,0xabab44cb4cbcb44a,0xe4283f34f22c882c,0x23bdbdb3b2baa2b1,0x2c83b8a82b1e4288,0x3b22b2a242244228,0x3f73b2ba3b7e43b2,0x9fb8f70f74bfc8f7,0x1b9b8bbb8bb89b70,0x42bc0f74cf4b470e,0xcb11fdbab3b1b21b,0xababb30df3bcb7cb,0x2b264f07f28b888b,0xe1b05f1b2b02f15f,0x88b28823bdbdb3b1,0x5f288b83b1e1b88b,0xe1b21b2b43f225f3,0x3b84f2e1b3b23b22,0x1bb30df3b2b11fdb,0x29b2a0f221b11f1e,0x223cf3e29b2bb2bb,0x9f221b21b1b1e242,0xab2cb2cb2ab2d7f2,0xa5f17f296f2e21e8,0x3f8c8c27f22f31f,0x9e29e82228221e3b,0xdf3b3ba1f8c8c37f,0xb4170df444e3b690,0x9b9b44bb4bbbb449,0x41b3e424446bf424,0xb4cbcb44ab42b41b,0xca2fa2f2cabab44c,0x2e422fa6fb3f95f2,0xdbdb0c2baa2b4e5f,0xb1e4a2f2ca2f2c0c,0x4a2f2ca2f2c2baa2,0xcdbdb0c2baa2b1e,0xe1ba2ba2b6e42b44,0x279b0bb7bb09b70,0x7eaf0472070f7abf,0xab71bd5f1b4050f,0xf05b05b0ab0cb7cb,0x1f062ff2f003f0c3,0x6b02e1bd5f1b2b4,0x8b5b8b5b8b5b8b6b,0x2b5b6b6b8b1e1b5b,0x6b2d1e1b2b53f67f,0xb11f6b2b1e1b2d6b,0x5c221e1b660dfdb6,0x9b22bb2bbbb229b2,0xb2224222ebf3e29b,0xb2cb2ab238f21b21,0x12e2a7f28181ab2c,0xb13b1010195f197f,0xf00c6f9e29e81e23,0x3b01e3b90f3b3bd4,0xb4bb49b4870df440,0xe42444bbf4249b4b,0xcb44ab42b41b41b3,0x16161abab44cb4cb,0x12e424f417f1b7f,0xe45b65b60b10b101,0xb1e460b0b65b0061,0x6b7e460b0b62b002,0xb1bb69b10e1b00b0,0x73f179f87f219b6b,0xdfccf75f4b41285f,0x74f447f2bd0f1931,0xb11f0bab11bd5f1b,0xbab760df0bcb1cbc,0x5f127f177f16161a,0x5f3e1b2b32f106f4,0x5b65b65b60b10b1d,0xf2b60b0b61e1b5b6,0xb605f2e1b2b63fa3,0xb61e1bf5f1b60b0,0x81e1b760df60b11f,0xf2a31df2dbf2221e,0xaa2b1e43e2d8f2a8,0x2bb2bb29b21e3b2b,0xe81e41e2bb29b29b,0x21b21b1b1e242e25,0x2cbcb22ab2b6f2b2,0xe49e2422abab22cb,0xf22cf2221e81e3b7,0xb2b71f59f2b3e2e6,0x9b2bb29b21e3b1e1,0x1e81e1b1e81e2bb2,0x1b42227cf2220e1b,0x2ab2cb2cb2ab21b2,0x1b2e23e1b22249f2,0xe1b0e3b11f3b3b1e,0xfb1f2a7f2bd88bd1,0x4f69f89fb7f2e244,0x3facac77fb3f42f9,0xc9f823ba0fa0f3bc,0x9b111df9bbdc9f28,0xdbb55fbb89bbdbb8,0xbd83b8bd8bd8bd8b,0x4f299f244f5cb1f8,0xbf3b23b207f2ac23,0xfb4fa4ff3f0cf4c,0xac1bacd11df9bf4e,0xbaba0f3b70f12f1b,0xbcbcbeda0fcba0fa,0xf3be4facace7fab3,0xac3ba0f3ba0feda0,0xf8bb2fb2f8b3ba0f,0x7f44437ff4fe7fc6,0xe1bf5f1b3e458f4f,0x8bb2f8b0cdbdb0c1,0x4bb49b4bb49b4b2f,0xb2f8bb2f8b1e1b1e,0xc1e1b3e424a9f424,0xb41b41e1b0cdbdb0,0xabab44cb4cbcb44a,0x1b11f1e1b4e43e1b,0xf97fdcdcccccdcdc,0xf4a5f54f81f69f89,0xf45f2e430f51f424,0xad1d62ff2f2b2b06,0xccc4ccdcccdc1dad,0xcc9bdcbbcc9bdc4d,0xdccc1dccdcccdcbb,0xcf28bf413fbcf41d,0x9f5af56f2e1ff3f8,0x1dadad1d15f2b2b5,0x8d2b430f870df51f,0x1d4170dfad42b8d4,0xd21df6cf5cfc70df,0x1b14f2b1b2be21df,0xcbadab1d50fd2f1b,0x1dad2b1dab1dcbad,0x293f99f2c2f88c2f,0x9fd6fd3f433fbcf4,0xf8fb5fb0f04ff3fb,0xcdcd3b67f2b2ba3f,0xbc2f4c2f8428823b,0x8c2fbb89bc2fbb89,0x4224228c1f83b82b,0x225f35f22b49f22e,0xd42b42b42223b23b,0xcf850df3b4840dfc,0xfe2f1b2b1b2b9cfa,0x3bcbcdcbcdab3bc0,0x3bcd2b3bab]) n41_cfg n41_l8 n41_len8 rfl (by decide +kernel)
def n41_d9 : List (List Nat) := n41_d9_0
theorem n41_l9 : LevelN true n41_T 9 n41_d9 := n41_l9_0
def n41_x9 := toC16 n41_d9
set_option maxHeartbeats 0 in
theorem n41_len9 : 18 = n41_d9.length := by decide +kernel
def n41_d10_0 := decStates xRoots6 wBank 9 1 [0x3f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l10_0 : LevelN true n41_T 10 n41_d10_0 := levelStep_fast (nl := 18) (nx := n41_x9) (decHints n41_P 56 [0x2f41ff1f9bbbbb9b,0x50f14f23f21fd2fe,0x9b1eabd0f1b1b02f,0x9bbb9bbb9bbb9bbb,0x1fbb9bbb9bbb9bbb,0xb1be5fc0f04f71f3,0xf1b1b32f1eabe1f1,0xab1b1eabcbababb0,0x1b]) n41_cfg n41_l9 n41_len9 rfl (by decide +kernel)
def n41_d10 : List (List Nat) := n41_d10_0
theorem n41_l10 : LevelN true n41_T 10 n41_d10 := n41_l10_0
set_option maxHeartbeats 0 in
theorem n41_L : LowN true n41_R n41_T 11 := lowSearch n41_B n41_l10 (by decide +kernel)

def raw : Nat := 17937274288431038213
def wit : Circuit := ⟨[⟨.or, [0, 3]⟩, ⟨.and, [2, 6]⟩, ⟨.and, [4, 6]⟩, ⟨.or, [0, 2]⟩, ⟨.not, [3]⟩, ⟨.or, [5, 8]⟩, ⟨.and, [9, 11]⟩, ⟨.and, [9, 10]⟩, ⟨.or, [7, 1]⟩, ⟨.and, [12, 14]⟩, ⟨.or, [8, 13]⟩, ⟨.not, [16]⟩, ⟨.or, [15, 17]⟩], 18⟩
theorem legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) 13 :=
  ⟨wit, legal, by decide, witOK_sound legal (by decide +kernel)⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) t) : 13 ≤ t := by
  by_contra! hlt
  exact tooSmall_two_not (T := raw) (Tp := n41_T) (V := 13) (p0 := 0) (p1 := 1) (p2 := 9) (p3 := 25)
    (by decide +kernel) (by decide +kernel) n41_B n41_L h hlt

end PEqualNP.Outside.V_meta_128706__k13

theorem PEqualNP.Outside.V_meta_128706__k13 :
  (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17937274288431038213 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17937274288431038213 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_128706__k13.upper, PEqualNP.Outside.V_meta_128706__k13.lower⟩
