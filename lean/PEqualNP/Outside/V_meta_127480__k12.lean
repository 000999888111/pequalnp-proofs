import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127480__k12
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

def w0 : Nat := 0xc0c00000c0c

def w1 : Nat := 0xccc00000ccc

def w2 : Nat := 0xf0000000f00

def w3 : Nat := 0x444400004444

def w4 : Nat := 0x505000005050

def w5 : Nat := 0x550000005500

def w6 : Nat := 0xaeae0000aeae

def w7 : Nat := 0xafaa0000afaa

def w8 : Nat := 0xcccc0000cccc

def w9 : Nat := 0xeaea0000eaea

def w10 : Nat := 0xeeaa0000eeaa

def w11 : Nat := 0xf0f00000f0f0

def w12 : Nat := 0xf4f40000f4f4

def w13 : Nat := 0xf5f00000f5f0

def w14 : Nat := 0xfaaa0000faaa

def w15 : Nat := 0xfafa0000fafa

def w16 : Nat := 0xfcf00000fcf0

def w17 : Nat := 0xff000000ff00

def w18 : Nat := 0xc0c0c000c0c0c

def w19 : Nat := 0xaa00ee00aa00ee

def w20 : Nat := 0xaa00fa00aa00fa

def w21 : Nat := 0xcc44cc00cc44cc

def w22 : Nat := 0xcccccc00cccccc

def w23 : Nat := 0xea00ea00ea00ea

def w24 : Nat := 0xf050f000f050f0

def w25 : Nat := 0xf0f0f000f0f0f0

def w26 : Nat := 0xfa00fa00fa00fa

def w27 : Nat := 0xfafafa00fafafa

def w28 : Nat := 0xff000000ff0000

def w29 : Nat := 0xff00fa00ff00fa

def w30 : Nat := 0x303303003033030

def w31 : Nat := 0x30f0000030f0000

def w32 : Nat := 0x404040404040404

def w33 : Nat := 0x404444404044444

def w34 : Nat := 0x4cc04cc04cc04cc

def w35 : Nat := 0x4cc44cc04cc44cc

def w36 : Nat := 0x500050005000500

def w37 : Nat := 0x500550005005500

def w38 : Nat := 0x505000005050000

def w39 : Nat := 0x505fafa0505fafa

def w40 : Nat := 0x5ff000005ff0000

def w41 : Nat := 0x5ff00fa05ff00fa

def w42 : Nat := 0xa0a0a0a0a0a0a0a

def w43 : Nat := 0xa0a0e0e0a0a0e0e

def w44 : Nat := 0xa0a0f0a0a0a0f0a

def w45 : Nat := 0xc00ff000c00ff00

def w46 : Nat := 0xc0c00000c0c0000

def w47 : Nat := 0xc0c0c0c0c0c0c0c

def w48 : Nat := 0xc0c4c4c0c0c4c4c

def w49 : Nat := 0xc0cc0c00c0cc0c0

def w50 : Nat := 0xc0cc8c80c0cc8c8

def w51 : Nat := 0xc0ccccc0c0ccccc

def w52 : Nat := 0xc0cff0c0c0cff0c

def w53 : Nat := 0xccc0ccc0ccc0ccc

def w54 : Nat := 0xcff00000cff0000

def w55 : Nat := 0xe0a0e0a0e0a0e0a

def w56 : Nat := 0xe0e0a0a0e0e0a0a

def w57 : Nat := 0xe0e0e0e0e0e0e0e

def w58 : Nat := 0xf000f000f000f00

def w59 : Nat := 0xf00cfcc0f00cfcc

def w60 : Nat := 0xf00ff000f00ff00

def w61 : Nat := 0xf0a0a0a0f0a0a0a

def w62 : Nat := 0xf0f00000f0f0000

def w63 : Nat := 0xf0f04040f0f0404

def w64 : Nat := 0xf0f05000f0f0500

def w65 : Nat := 0xf0f0a0a0f0f0a0a

def w66 : Nat := 0xf0f0c000f0f0c00

def w67 : Nat := 0xf0f5a5a0f0f5a5a

def w68 : Nat := 0xf0ff0f00f0ff0f0

def w69 : Nat := 0xf0ffafa0f0ffafa

def w70 : Nat := 0xfff00000fff0000

def w71 : Nat := 0xfff0aaa0fff0aaa

def w72 : Nat := 0x1500150015001500

def w73 : Nat := 0x1515000015150000

def w74 : Nat := 0x15ff000015ff0000

def w75 : Nat := 0x2222222222222222

def w76 : Nat := 0x2a2a2a2a2a2a2a2a

def w77 : Nat := 0x3030303030303030

def w78 : Nat := 0x3030f0f03030f0f0

def w79 : Nat := 0x30f030f030f030f0

def w80 : Nat := 0x3232fafa3232fafa

def w81 : Nat := 0x32fa32fa32fa32fa

def w82 : Nat := 0x3300330033003300

def w83 : Nat := 0x33003f0033003f00

def w84 : Nat := 0x3300ff003300ff00

def w85 : Nat := 0x3333101033331010

def w86 : Nat := 0x3333110033331100

def w87 : Nat := 0x3333300033333000

def w88 : Nat := 0x3333303033333030

def w89 : Nat := 0x3333323233333232

def w90 : Nat := 0x33ff000033ff0000

def w91 : Nat := 0x33ff22aa33ff22aa

def w92 : Nat := 0x33ff30f033ff30f0

def w93 : Nat := 0x3f3300003f330000

def w94 : Nat := 0x3f3330303f333030

def w95 : Nat := 0x3f3f00003f3f0000

def w96 : Nat := 0x3f3f2a2a3f3f2a2a

def w97 : Nat := 0x3f3f30303f3f3030

def w98 : Nat := 0x4444000044440000

def w99 : Nat := 0x4444444444444444

def w100 : Nat := 0x4444f4f44444f4f4

def w101 : Nat := 0x4444ff444444ff44

def w102 : Nat := 0x44ff000044ff0000

def w103 : Nat := 0x4f444f444f444f44

def w104 : Nat := 0x4f4f44444f4f4444

def w105 : Nat := 0x5050505050505050

def w106 : Nat := 0x5050545450505454

def w107 : Nat := 0x5050555050505550

def w108 : Nat := 0x5050dcdc5050dcdc

def w109 : Nat := 0x5050ff505050ff50

def w110 : Nat := 0x5450545054505450

def w111 : Nat := 0x5454505054545050

def w112 : Nat := 0x5500550055005500

def w113 : Nat := 0x5500ddcc5500ddcc

def w114 : Nat := 0x5500f5f05500f5f0

def w115 : Nat := 0x5550505055505050

def w116 : Nat := 0x5555000055550000

def w117 : Nat := 0x5555040455550404

def w118 : Nat := 0x5555050055550500

def w119 : Nat := 0x5555404055554040

def w120 : Nat := 0x5555440055554400

def w121 : Nat := 0x5555500055555000

def w122 : Nat := 0x5555505055555050

def w123 : Nat := 0x5d0c5d0c5d0c5d0c

def w124 : Nat := 0x5d5d0c0c5d5d0c0c

def w125 : Nat := 0x5f0f55005f0f5500

def w126 : Nat := 0x5f550f005f550f00

def w127 : Nat := 0x5f5f50505f5f5050

def w128 : Nat := 0x8888888888888888

def w129 : Nat := 0x8888cccc8888cccc

def w130 : Nat := 0x88cc88cc88cc88cc

def w131 : Nat := 0x8c8c8c8c8c8c8c8c

def w132 : Nat := 0xa0a0a0a0a0a0a0a0

def w133 : Nat := 0xa0a0f0f0a0a0f0f0

def w134 : Nat := 0xa2a2a2a2a2a2a2a2

def w135 : Nat := 0xa8a8a8a8a8a8a8a8

def w136 : Nat := 0xaa00ee00aa00ee00

def w137 : Nat := 0xaa00fa00aa00fa00

def w138 : Nat := 0xaa00ff00aa00ff00

def w139 : Nat := 0xaaaaaaaaaaaaaaaa

def w140 : Nat := 0xaaaaaeaeaaaaaeae

def w141 : Nat := 0xaaaaafaaaaaaafaa

def w142 : Nat := 0xaaaaeeeeaaaaeeee

def w143 : Nat := 0xaaaafafaaaaafafa

def w144 : Nat := 0xaaaaffaaaaaaffaa

def w145 : Nat := 0xaaeeeeeeaaeeeeee

def w146 : Nat := 0xaaff0000aaff0000

def w147 : Nat := 0xaaffa0f0aaffa0f0

def w148 : Nat := 0xabafaaaaabafaaaa

def w149 : Nat := 0xae00ee00ae00ee00

def w150 : Nat := 0xaeaeaaaaaeaeaaaa

def w151 : Nat := 0xaeaeaeaeaeaeaeae

def w152 : Nat := 0xaeaeeeeeaeaeeeee

def w153 : Nat := 0xaeeeaeeeaeeeaeee

def w154 : Nat := 0xafaaafaaafaaafaa

def w155 : Nat := 0xafaf0000afaf0000

def w156 : Nat := 0xafafaaaaafafaaaa

def w157 : Nat := 0xafffaaaaafffaaaa

def w158 : Nat := 0xb0b0b0b0b0b0b0b0

def w159 : Nat := 0xbb00bb00bb00bb00

def w160 : Nat := 0xbbbb0000bbbb0000

def w161 : Nat := 0xbbbbb0b0bbbbb0b0

def w162 : Nat := 0xbbffaaaabbffaaaa

def w163 : Nat := 0xbfbfaaaabfbfaaaa

def w164 : Nat := 0xc000ccccc000cccc

def w165 : Nat := 0xc0c0c0c0c0c0c0c0

def w166 : Nat := 0xc0c0ccccc0c0cccc

def w167 : Nat := 0xc0c0ffc0c0c0ffc0

def w168 : Nat := 0xc0ccc0ccc0ccc0cc

def w169 : Nat := 0xc8c88888c8c88888

def w170 : Nat := 0xc8c8c8c8c8c8c8c8

def w171 : Nat := 0xc8ccc8ccc8ccc8cc

def w172 : Nat := 0xcc00cc00cc00cc00

def w173 : Nat := 0xcc00fcf0cc00fcf0

def w174 : Nat := 0xccc0c0c0ccc0c0c0

def w175 : Nat := 0xcccc0000cccc0000

def w176 : Nat := 0xcccc00cccccc00cc

def w177 : Nat := 0xcccc0c0ccccc0c0c

def w178 : Nat := 0xcccc4040cccc4040

def w179 : Nat := 0xcccc4400cccc4400

def w180 : Nat := 0xcccc8888cccc8888

def w181 : Nat := 0xccccc000ccccc000

def w182 : Nat := 0xccccc0c0ccccc0c0

def w183 : Nat := 0xccccc0ccccccc0cc

def w184 : Nat := 0xccccc888ccccc888

def w185 : Nat := 0xccccc8c8ccccc8c8

def w186 : Nat := 0xcccccccccccccccc

def w187 : Nat := 0xcececececececece

def w188 : Nat := 0xcf0fcc00cf0fcc00

def w189 : Nat := 0xcfcc0f00cfcc0f00

def w190 : Nat := 0xd5c0d5c0d5c0d5c0

def w191 : Nat := 0xd5d5c0c0d5d5c0c0

def w192 : Nat := 0xdc50dc50dc50dc50

def w193 : Nat := 0xdcdc5050dcdc5050

def w194 : Nat := 0xdcdcdcdcdcdcdcdc

def w195 : Nat := 0xdd55cc00dd55cc00

def w196 : Nat := 0xddcc5500ddcc5500

def w197 : Nat := 0xe0e0e0e0e0e0e0e0

def w198 : Nat := 0xea00ea00ea00ea00

def w199 : Nat := 0xea00ff00ea00ff00

def w200 : Nat := 0xeaea0000eaea0000

def w201 : Nat := 0xeaeaeaeaeaeaeaea

def w202 : Nat := 0xeaeaeeeeeaeaeeee

def w203 : Nat := 0xeaeeeaeeeaeeeaee

def w204 : Nat := 0xee00ea00ee00ea00

def w205 : Nat := 0xeeaaeeaaeeaaeeaa

def w206 : Nat := 0xeeeeaaaaeeeeaaaa

def w207 : Nat := 0xeeeeaaeeeeeeaaee

def w208 : Nat := 0xeeeeaeaeeeeeaeae

def w209 : Nat := 0xeeeeeaeaeeeeeaea

def w210 : Nat := 0xeeeeeeeeeeeeeeee

def w211 : Nat := 0xf000f000f000f000

def w212 : Nat := 0xf000fcccf000fccc

def w213 : Nat := 0xf000ff00f000ff00

def w214 : Nat := 0xf0303030f0303030

def w215 : Nat := 0xf0f00000f0f00000

def w216 : Nat := 0xf0f03030f0f03030

def w217 : Nat := 0xf0f0a0a0f0f0a0a0

def w218 : Nat := 0xf0f0f0f0f0f0f0f0

def w219 : Nat := 0xf0f0f4f4f0f0f4f4

def w220 : Nat := 0xf0f0fcfcf0f0fcfc

def w221 : Nat := 0xf0f0fefaf0f0fefa

def w222 : Nat := 0xf0f0fff0f0f0fff0

def w223 : Nat := 0xf0fcfcfcf0fcfcfc

def w224 : Nat := 0xf0ff0000f0ff0000

def w225 : Nat := 0xf0ffa0aaf0ffa0aa

def w226 : Nat := 0xf2f2f2f2f2f2f2f2

def w227 : Nat := 0xf3003300f3003300

def w228 : Nat := 0xf300f300f300f300

def w229 : Nat := 0xf3f30000f3f30000

def w230 : Nat := 0xf3f33030f3f33030

def w231 : Nat := 0xf3f3a2a2f3f3a2a2

def w232 : Nat := 0xf3fff0f0f3fff0f0

def w233 : Nat := 0xf444f444f444f444

def w234 : Nat := 0xf4f44444f4f44444

def w235 : Nat := 0xf4f4f0f0f4f4f0f0

def w236 : Nat := 0xf4f4f4f4f4f4f4f4

def w237 : Nat := 0xf555f000f555f000

def w238 : Nat := 0xf5f05500f5f05500

def w239 : Nat := 0xf5f0f5f0f5f0f5f0

def w240 : Nat := 0xf5f5f0f0f5f5f0f0

def w241 : Nat := 0xf8f8f8f8f8f8f8f8

def w242 : Nat := 0xf8f8fcfcf8f8fcfc

def w243 : Nat := 0xf8fcf8fcf8fcf8fc

def w244 : Nat := 0xfa00aa00fa00aa00

def w245 : Nat := 0xfa00fa00fa00fa00

def w246 : Nat := 0xfa00ff00fa00ff00

def w247 : Nat := 0xfaaafaaafaaafaaa

def w248 : Nat := 0xfaf0faf0faf0faf0

def w249 : Nat := 0xfafa0000fafa0000

def w250 : Nat := 0xfafa00fafafa00fa

def w251 : Nat := 0xfafa3232fafa3232

def w252 : Nat := 0xfafaaaaafafaaaaa

def w253 : Nat := 0xfafafafafafafafa

def w254 : Nat := 0xfafafefefafafefe

def w255 : Nat := 0xfafafffafafafffa

def w256 : Nat := 0xfaffaaaafaffaaaa

def w257 : Nat := 0xfafff0f0fafff0f0

def w258 : Nat := 0xfb00fb00fb00fb00

def w259 : Nat := 0xfbfbaaaafbfbaaaa

def w260 : Nat := 0xfbfbf0f0fbfbf0f0

def w261 : Nat := 0xfcccf000fcccf000

def w262 : Nat := 0xfcf00000fcf00000

def w263 : Nat := 0xfcf0cc00fcf0cc00

def w264 : Nat := 0xfcf0fcf0fcf0fcf0

def w265 : Nat := 0xfcfcf0f0fcfcf0f0

def w266 : Nat := 0xfcfcf0fcfcfcf0fc

def w267 : Nat := 0xfcfcf8f8fcfcf8f8

def w268 : Nat := 0xfcfcfcfcfcfcfcfc

def w269 : Nat := 0xfefafefafefafefa

def w270 : Nat := 0xfefefafafefefafa

def w271 : Nat := 0xff000000ff000000

def w272 : Nat := 0xff003300ff003300

def w273 : Nat := 0xff00aa00ff00aa00

def w274 : Nat := 0xff00ea00ff00ea00

def w275 : Nat := 0xff00f000ff00f000

def w276 : Nat := 0xff00fa00ff00fa00

def w277 : Nat := 0xff00ff00ff00ff00

def w278 : Nat := 0xff05fa00ff05fa00

def w279 : Nat := 0xff0c0c0cff0c0c0c

def w280 : Nat := 0xff444444ff444444

def w281 : Nat := 0xff505050ff505050

def w282 : Nat := 0xff55ff00ff55ff00

def w283 : Nat := 0xffaaaaaaffaaaaaa

def w284 : Nat := 0xffc0c0c0ffc0c0c0

def w285 : Nat := 0xffccffccffccffcc

def w286 : Nat := 0xfff0f0f0fff0f0f0

def w287 : Nat := 0xfff0faf0fff0faf0

def w288 : Nat := 0xfffafafafffafafa

def w289 : Nat := 0xffff0000ffff0000

def w290 : Nat := 0xffff0404ffff0404

def w291 : Nat := 0xffff0c0cffff0c0c

def w292 : Nat := 0xffff0cccffff0ccc

def w293 : Nat := 0xffff0f00ffff0f00

def w294 : Nat := 0xffff3f00ffff3f00

def w295 : Nat := 0xffff4444ffff4444

def w296 : Nat := 0xffff5050ffff5050

def w297 : Nat := 0xffff5500ffff5500

def w298 : Nat := 0xffff88ccffff88cc

def w299 : Nat := 0xffff8c8cffff8c8c

def w300 : Nat := 0xffffaaaaffffaaaa

def w301 : Nat := 0xffffaeaeffffaeae

def w302 : Nat := 0xffffafaaffffafaa

def w303 : Nat := 0xffffbb00ffffbb00

def w304 : Nat := 0xffffc0c0ffffc0c0

def w305 : Nat := 0xffffc0ccffffc0cc

def w306 : Nat := 0xffffc8c8ffffc8c8

def w307 : Nat := 0xffffcc00ffffcc00

def w308 : Nat := 0xffffea00ffffea00

def w309 : Nat := 0xffffeaeaffffeaea

def w310 : Nat := 0xffffeeaaffffeeaa

def w311 : Nat := 0xfffff000fffff000

def w312 : Nat := 0xfffff0f0fffff0f0

def w313 : Nat := 0xfffff300fffff300

def w314 : Nat := 0xfffff4f4fffff4f4

def w315 : Nat := 0xfffff5f0fffff5f0

def w316 : Nat := 0xfffffa00fffffa00

def w317 : Nat := 0xfffffaaafffffaaa

def w318 : Nat := 0xfffffafafffffafa

def w319 : Nat := 0xfffffcf0fffffcf0

def w320 : Nat := 0xffffff00ffffff00

def w321 : Nat := 0xffffffff00000000

def n6_T : Nat := 0x5252525252525252
def n6_R : List Nat := [0,1,2]
def n6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_B : baseOK n6_T n6_R n6_E = true := by decide +kernel
def n6_Z : List SliceD := []
theorem n6_Z_ok : ∀ s ∈ n6_Z, SliceProp true n6_R n6_T s := by simp [n6_Z]
def n6_C : List (Nat × List (Nat × Nat × Nat)) := []
def n6_t : Tabs := (n6_C.map (mkCut true n6_Z),[],[[]],[1,4,6],[0,2,3,5,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_tp : TabsP true n6_R n6_T n6_t :=
  mkTabsP (cutsGood n6_Z_ok (by decide +kernel)) (by decide +kernel)
def n6_PM : List Nat := [2,16,64]
def n6_QM : List Nat := [1,4,8,32,0x80]
def n6_C16 := toC16 n6_t.cuts
def n6_K16 := toC16 (n6_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_cfg : DagCfg true n6_R n6_T n6_E n6_t 0 0 31 3 5 32 0x421 0x7fff n6_PM n6_QM n6_C16 n6_K16 := mkDagCfg n6_B n6_tp (by decide +kernel)
def n6_d1_0 : List (List Nat) := [[w139,w241],[w134,w218]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_l1_0 : LevelN true n6_T 1 n6_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n6_cfg (LevelN_nil true n6_T 0) rfl rfl (by decide +kernel)
def n6_d1 : List (List Nat) := n6_d1_0
theorem n6_l1 : LevelN true n6_T 1 n6_d1 := n6_l1_0
def n6_x1 := toC16 n6_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_len1 : 2 = n6_d1.length := by decide +kernel
def n6_d2_0 : List (List Nat) := [[w128,w139,w218],[w75,w139,w218],[w139,w218,w268],[w47,w139,w218]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_l2_0 : LevelN true n6_T 2 n6_d2_0 :=
  levelStep_fast (nl := 2) (nx := n6_x1) (hintWords 2 64 [2]) n6_cfg n6_l1 n6_len1 rfl (by decide +kernel)
def n6_d2 : List (List Nat) := n6_d2_0
theorem n6_l2 : LevelN true n6_T 2 n6_d2 := n6_l2_0
def n6_x2 := toC16 n6_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_len2 : 4 = n6_d2.length := by decide +kernel
def n6_d3_0 : List (List Nat) := [[w139,w186,w218]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_l3_0 : LevelN true n6_T 3 n6_d3_0 :=
  levelStep_fast (nl := 4) (nx := n6_x2) (hintWords 4 32 [0xe4]) n6_cfg n6_l2 n6_len2 rfl (by decide +kernel)
def n6_d3 : List (List Nat) := n6_d3_0
theorem n6_l3 : LevelN true n6_T 3 n6_d3 := n6_l3_0
def n6_x3 := toC16 n6_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_len3 : 1 = n6_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_L : LowN true n6_R n6_T 4 :=
  lowSearch n6_B n6_l3 (by decide +kernel)

def n13_T : Nat := 0x7272727272727272
def n13_R : List Nat := [0,1,2]
def n13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_B : baseOK n13_T n13_R n13_E = true := by decide +kernel
def n13_Z : List SliceD := []
theorem n13_Z_ok : ∀ s ∈ n13_Z, SliceProp true n13_R n13_T s := by simp [n13_Z]
def n13_C : List (Nat × List (Nat × Nat × Nat)) := []
def n13_t : Tabs := (n13_C.map (mkCut true n13_Z),[],[],[1,4,5,6],[0,2,3,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_tp : TabsP true n13_R n13_T n13_t :=
  mkTabsP (cutsGood n13_Z_ok (by decide +kernel)) (by decide +kernel)
def n13_PM : List Nat := [2,16,32,64]
def n13_QM : List Nat := [1,4,8,0x80]
def n13_C16 := toC16 n13_t.cuts
def n13_K16 := toC16 (n13_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_cfg : DagCfg true n13_R n13_T n13_E n13_t 0 0 15 4 4 16 0x1111 0xffff n13_PM n13_QM n13_C16 n13_K16 := mkDagCfg n13_B n13_tp (by decide +kernel)
def n13_d2_0 : List (List Nat) := [[w139,w186,w218]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_l2_0 : LevelN true n13_T 2 n13_d2_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n13_cfg (LevelN_nil true n13_T 1) rfl rfl (by decide +kernel)
def n13_d2 : List (List Nat) := n13_d2_0
theorem n13_l2 : LevelN true n13_T 2 n13_d2 := n13_l2_0
def n13_x2 := toC16 n13_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_len2 : 1 = n13_d2.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_L : LowN true n13_R n13_T 3 :=
  lowSearch n13_B n13_l2 (by decide +kernel)

def n14_T : Nat := 0x2c2c2c2c2c2c2c2c
def n14_R : List Nat := [0,1,2]
def n14_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_B : baseOK n14_T n14_R n14_E = true := by decide +kernel
def n14_Z : List SliceD := []
theorem n14_Z_ok : ∀ s ∈ n14_Z, SliceProp true n14_R n14_T s := by simp [n14_Z]
def n14_C : List (Nat × List (Nat × Nat × Nat)) := []
def n14_t : Tabs := (n14_C.map (mkCut true n14_Z),[],[[]],[2,3,5],[0,1,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_tp : TabsP true n14_R n14_T n14_t :=
  mkTabsP (cutsGood n14_Z_ok (by decide +kernel)) (by decide +kernel)
def n14_PM : List Nat := [4,8,32]
def n14_QM : List Nat := [1,2,16,64,0x80]
def n14_C16 := toC16 n14_t.cuts
def n14_K16 := toC16 (n14_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_cfg : DagCfg true n14_R n14_T n14_E n14_t 0 0 31 3 5 32 0x421 0x7fff n14_PM n14_QM n14_C16 n14_K16 := mkDagCfg n14_B n14_tp (by decide +kernel)
def n14_d1_0 : List (List Nat) := [[w186,w197],[w194,w218]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_l1_0 : LevelN true n14_T 1 n14_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n14_cfg (LevelN_nil true n14_T 0) rfl rfl (by decide +kernel)
def n14_d1 : List (List Nat) := n14_d1_0
theorem n14_l1 : LevelN true n14_T 1 n14_d1 := n14_l1_0
def n14_x1 := toC16 n14_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_len1 : 2 = n14_d1.length := by decide +kernel
def n14_d2_0 : List (List Nat) := [[w186,w210,w218],[w75,w186,w218],[w132,w186,w218],[w105,w186,w218]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_l2_0 : LevelN true n14_T 2 n14_d2_0 :=
  levelStep_fast (nl := 2) (nx := n14_x1) (hintWords 2 64 [2]) n14_cfg n14_l1 n14_len1 rfl (by decide +kernel)
def n14_d2 : List (List Nat) := n14_d2_0
theorem n14_l2 : LevelN true n14_T 2 n14_d2 := n14_l2_0
def n14_x2 := toC16 n14_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_len2 : 4 = n14_d2.length := by decide +kernel
def n14_d3_0 : List (List Nat) := [[w139,w186,w218]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_l3_0 : LevelN true n14_T 3 n14_d3_0 :=
  levelStep_fast (nl := 4) (nx := n14_x2) (hintWords 4 32 [0xe4]) n14_cfg n14_l2 n14_len2 rfl (by decide +kernel)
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

def n17_T : Nat := 0x2424242424242424
def n17_R : List Nat := [0,1,2]
def n17_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_B : baseOK n17_T n17_R n17_E = true := by decide +kernel
def n17_Z : List SliceD := []
theorem n17_Z_ok : ∀ s ∈ n17_Z, SliceProp true n17_R n17_T s := by simp [n17_Z]
def n17_C : List (Nat × List (Nat × Nat × Nat)) := []
def n17_t : Tabs := (n17_C.map (mkCut true n17_Z),[],[[],[1,0,1]],[2,5],[0,1,3,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_tp : TabsP true n17_R n17_T n17_t :=
  mkTabsP (cutsGood n17_Z_ok (by decide +kernel)) (by decide +kernel)
def n17_PM : List Nat := [4,32]
def n17_QM : List Nat := [1,2,8,16,64,0x80]
def n17_C16 := toC16 n17_t.cuts
def n17_K16 := toC16 (n17_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_cfg : DagCfg true n17_R n17_T n17_E n17_t 0 0 63 2 6 64 65 0xfff n17_PM n17_QM n17_C16 n17_K16 := mkDagCfg n17_B n17_tp (by decide +kernel)
def n17_d2_0 : List (List Nat) := [[w139,w186,w241],[w76,w186,w218],[w135,w186,w218],[w57,w139,w186],[w47,w77,w139],[w132,w186,w253],[w139,w187,w218],[w131,w139,w218]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_l2_0 : LevelN true n17_T 2 n17_d2_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n17_cfg (LevelN_nil true n17_T 1) rfl rfl (by decide +kernel)
def n17_d2 : List (List Nat) := n17_d2_0
theorem n17_l2 : LevelN true n17_T 2 n17_d2 := n17_l2_0
def n17_x2 := toC16 n17_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_len2 : 8 = n17_d2.length := by decide +kernel
def n17_d3_0 : List (List Nat) := [[w128,w139,w186,w218],[w139,w186,w210,w218],[w75,w139,w186,w218],[w47,w139,w186,w218],[w132,w139,w186,w218],[w139,w186,w218,w253],[w42,w139,w186,w218]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_l3_0 : LevelN true n17_T 3 n17_d3_0 :=
  levelStep_fast (nl := 8) (nx := n17_x2) (hintWords 16 16 [0xf6554c3a90]) n17_cfg n17_l2 n17_len2 rfl (by decide +kernel)
def n17_d3 : List (List Nat) := n17_d3_0
theorem n17_l3 : LevelN true n17_T 3 n17_d3 := n17_l3_0
def n17_x3 := toC16 n17_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_len3 : 7 = n17_d3.length := by decide +kernel
def n17_d4_0 : List (List Nat) := [[w139,w186,w218]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_l4_0 : LevelN true n17_T 4 n17_d4_0 :=
  levelStep_fast (nl := 7) (nx := n17_x3) (hintWords 16 16 [0x9387d654a210]) n17_cfg n17_l3 n17_len3 rfl (by decide +kernel)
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

def n21_T : Nat := 0x224c224c224c224c
def n21_R : List Nat := [0,1,2,3]
def n21_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,3,7),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_B : baseOK n21_T n21_R n21_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_s0 : SliceProp true n21_R n21_T (0xf0f0,5,[0,1,3],false) :=
  mkSlice (w := 4) n21_B n17_B n17_L (by decide +kernel)
def n21_Z : List SliceD := [(0xf0f0,5,[0,1,3],false)]
theorem n21_Z_ok : ∀ s ∈ n21_Z, SliceProp true n21_R n21_T s := by
  simp only [n21_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n21_s0
def n21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,0,1)]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(3,0,1)]),(0,[(0,0,2)]),(0,[(1,0,2)]),(0,[(2,0,2)]),(0,[(3,0,2)]),(0,[(0,1,2)]),(0,[(1,1,2)]),(0,[(2,1,2)]),(0,[(3,1,2)])]
def n21_t : Tabs := (n21_C.map (mkCut true n21_Z),[],[],[2,3,6,9,13],[0,1,4,5,7,8,10,11,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_tp : TabsP true n21_R n21_T n21_t :=
  mkTabsP (cutsGood n21_Z_ok (by decide +kernel)) (by decide +kernel)
def n21_PM : List Nat := [4,8,64,0x200,0x2000]
def n21_QM : List Nat := [1,2,16,32,0x80,0x100,0x400,0x800,0x1000,0x4000,0x8000]
def n21_C16 := toC16 n21_t.cuts
def n21_K16 := toC16 (n21_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_cfg : DagCfg true n21_R n21_T n21_E n21_t 13 13 2047 5 11 2048 0x100200400801 0x7fffffffffffff n21_PM n21_QM n21_C16 n21_K16 := mkDagCfg n21_B n21_tp (by decide +kernel)
def n21_d5_0 : List (List Nat) := [[w139,w186,w218,w277]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_l5_0 : LevelN true n21_T 5 n21_d5_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 16 [0x87650000004321,0xcba90000]) n21_cfg (LevelN_nil true n21_T 4) rfl rfl (by decide +kernel)
def n21_d5 : List (List Nat) := n21_d5_0
theorem n21_l5 : LevelN true n21_T 5 n21_d5 := n21_l5_0
def n21_x5 := toC16 n21_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_len5 : 1 = n21_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_L : LowN true n21_R n21_T 6 :=
  lowSearch n21_B n21_l5 (by decide +kernel)

def n49_T : Nat := 0x4e004e004e004e
def n49_R : List Nat := [0,1,2,3]
def n49_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_B : baseOK n49_T n49_R n49_E = true := by decide +kernel
def n49_Z : List SliceD := []
theorem n49_Z_ok : ∀ s ∈ n49_Z, SliceProp true n49_R n49_T s := by simp [n49_Z]
def n49_C : List (Nat × List (Nat × Nat × Nat)) := []
def n49_t : Tabs := (n49_C.map (mkCut true n49_Z),[],[],[1,2,3,6],[0,4,5,7,8,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_tp : TabsP true n49_R n49_T n49_t :=
  mkTabsP (cutsGood n49_Z_ok (by decide +kernel)) (by decide +kernel)
def n49_PM : List Nat := [2,4,8,64]
def n49_QM : List Nat := [1,16,32,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n49_C16 := toC16 n49_t.cuts
def n49_K16 := toC16 (n49_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_cfg : DagCfg true n49_R n49_T n49_E n49_t 0 0 4095 4 12 4096 0x1001001001 0xffffffffffff n49_PM n49_QM n49_C16 n49_K16 := mkDagCfg n49_B n49_tp (by decide +kernel)
def n49_d3_0 : List (List Nat) := [[w139,w186,w218,w277]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_l3_0 : LevelN true n49_T 3 n49_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n49_cfg (LevelN_nil true n49_T 2) rfl rfl (by decide +kernel)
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

def n52_T : Nat := 0x3e3e3e3e3e3e3e3e
def n52_R : List Nat := [0,1,2]
def n52_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_B : baseOK n52_T n52_R n52_E = true := by decide +kernel
def n52_Z : List SliceD := []
theorem n52_Z_ok : ∀ s ∈ n52_Z, SliceProp true n52_R n52_T s := by simp [n52_Z]
def n52_C : List (Nat × List (Nat × Nat × Nat)) := []
def n52_t : Tabs := (n52_C.map (mkCut true n52_Z),[],[[],[1]],[1,2,3,4,5],[0,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_tp : TabsP true n52_R n52_T n52_t :=
  mkTabsP (cutsGood n52_Z_ok (by decide +kernel)) (by decide +kernel)
def n52_PM : List Nat := [2,4,8,16,32]
def n52_QM : List Nat := [1,64,0x80]
def n52_C16 := toC16 n52_t.cuts
def n52_K16 := toC16 (n52_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_cfg : DagCfg true n52_R n52_T n52_E n52_t 0 0 7 5 3 8 0x1249 0x7fff n52_PM n52_QM n52_C16 n52_K16 := mkDagCfg n52_B n52_tp (by decide +kernel)
def n52_d1_0 : List (List Nat) := [[w186,w226]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_l1_0 : LevelN true n52_T 1 n52_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n52_cfg (LevelN_nil true n52_T 0) rfl rfl (by decide +kernel)
def n52_d1 : List (List Nat) := n52_d1_0
theorem n52_l1 : LevelN true n52_T 1 n52_d1 := n52_l1_0
def n52_x1 := toC16 n52_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_len1 : 1 = n52_d1.length := by decide +kernel
def n52_d2_0 : List (List Nat) := [[w186,w210,w218],[w42,w186,w218]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_l2_0 : LevelN true n52_T 2 n52_d2_0 :=
  levelStep_fast (nl := 1) (nx := n52_x1) (hintWords 2 64 [1]) n52_cfg n52_l1 n52_len1 rfl (by decide +kernel)
def n52_d2 : List (List Nat) := n52_d2_0
theorem n52_l2 : LevelN true n52_T 2 n52_d2 := n52_l2_0
def n52_x2 := toC16 n52_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_len2 : 2 = n52_d2.length := by decide +kernel
def n52_d3_0 : List (List Nat) := [[w139,w186,w218]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_l3_0 : LevelN true n52_T 3 n52_d3_0 :=
  levelStep_fast (nl := 2) (nx := n52_x2) (hintWords 4 32 [0x6c]) n52_cfg n52_l2 n52_len2 rfl (by decide +kernel)
def n52_d3 : List (List Nat) := n52_d3_0
theorem n52_l3 : LevelN true n52_T 3 n52_d3 := n52_l3_0
def n52_x3 := toC16 n52_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_len3 : 1 = n52_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_L : LowN true n52_R n52_T 4 :=
  lowSearch n52_B n52_l3 (by decide +kernel)

def n53_T : Nat := 0x130e130e130e130e
def n53_R : List Nat := [0,1,2,3]
def n53_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_B : baseOK n53_T n53_R n53_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_s0 : SliceProp true n53_R n53_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n53_B n6_B n6_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_s1 : SliceProp true n53_R n53_T (0x3333,3,[0,2,3],false) :=
  mkSlice (w := 0) n53_B n13_B n13_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_s2 : SliceProp true n53_R n53_T (0xf0f,4,[0,1,3],false) :=
  mkSlice (w := 0) n53_B n52_B n52_L (by decide +kernel)
def n53_Z : List SliceD := [(0x5555,4,[1,2,3],false),(0x3333,3,[0,2,3],false),(0xf0f,4,[0,1,3],false)]
theorem n53_Z_ok : ∀ s ∈ n53_Z, SliceProp true n53_R n53_T s := by
  simp only [n53_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl
  · exact n53_s0
  · exact n53_s1
  · exact n53_s2
def n53_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(2,[(1,0,1)]),(1,[]),(2,[])]
def n53_t : Tabs := (n53_C.map (mkCut true n53_Z),[],[[]],[1,2,3,8,9,12],[0,4,5,6,7,10,11,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_tp : TabsP true n53_R n53_T n53_t :=
  mkTabsP (cutsGood n53_Z_ok (by decide +kernel)) (by decide +kernel)
def n53_PM : List Nat := [2,4,8,0x100,0x200,0x1000]
def n53_QM : List Nat := [1,16,32,64,0x80,0x400,0x800,0x2000,0x4000,0x8000]
def n53_C16 := toC16 n53_t.cuts
def n53_K16 := toC16 (n53_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_cfg : DagCfg true n53_R n53_T n53_E n53_t 4 4 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n53_PM n53_QM n53_C16 n53_K16 := mkDagCfg n53_B n53_tp (by decide +kernel)
def n53_d3_0 : List (List Nat) := [[w82,w210,w218,w277],[w57,w186,w210,w277]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_l3_0 : LevelN true n53_T 3 n53_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n53_cfg (LevelN_nil true n53_T 2) rfl rfl (by decide +kernel)
def n53_d3 : List (List Nat) := n53_d3_0
theorem n53_l3 : LevelN true n53_T 3 n53_d3 := n53_l3_0
def n53_x3 := toC16 n53_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_len3 : 2 = n53_d3.length := by decide +kernel
def n53_d4_0 : List (List Nat) := [[w186,w210,w218,w277],[w139,w186,w218,w277,w285],[w82,w139,w186,w218,w277]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_l4_0 : LevelN true n53_T 4 n53_d4_0 :=
  levelStep_fast (nl := 2) (nx := n53_x3) (hintWords 8 21 [0x4a62240]) n53_cfg n53_l3 n53_len3 rfl (by decide +kernel)
def n53_d4 : List (List Nat) := n53_d4_0
theorem n53_l4 : LevelN true n53_T 4 n53_d4 := n53_l4_0
def n53_x4 := toC16 n53_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_len4 : 3 = n53_d4.length := by decide +kernel
def n53_d5_0 : List (List Nat) := [[w139,w186,w218,w277]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_l5_0 : LevelN true n53_T 5 n53_d5_0 :=
  levelStep_fast (nl := 3) (nx := n53_x4) (hintWords 8 21 [0x2a9b6c0000000100,0x36de]) n53_cfg n53_l4 n53_len4 rfl (by decide +kernel)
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

def n54_T : Nat := 0xcacacacacacacaca
def n54_R : List Nat := [0,1,2]
def n54_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_B : baseOK n54_T n54_R n54_E = true := by decide +kernel
def n54_Z : List SliceD := []
theorem n54_Z_ok : ∀ s ∈ n54_Z, SliceProp true n54_R n54_T s := by simp [n54_Z]
def n54_C : List (Nat × List (Nat × Nat × Nat)) := []
def n54_t : Tabs := (n54_C.map (mkCut true n54_Z),[],[],[1,3,6,7],[0,2,4,5])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_tp : TabsP true n54_R n54_T n54_t :=
  mkTabsP (cutsGood n54_Z_ok (by decide +kernel)) (by decide +kernel)
def n54_PM : List Nat := [2,8,64,0x80]
def n54_QM : List Nat := [1,4,16,32]
def n54_C16 := toC16 n54_t.cuts
def n54_K16 := toC16 (n54_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_cfg : DagCfg true n54_R n54_T n54_E n54_t 0 0 15 4 4 16 0x1111 0xffff n54_PM n54_QM n54_C16 n54_K16 := mkDagCfg n54_B n54_tp (by decide +kernel)
def n54_d2_0 : List (List Nat) := [[w139,w186,w218]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l2_0 : LevelN true n54_T 2 n54_d2_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n54_cfg (LevelN_nil true n54_T 1) rfl rfl (by decide +kernel)
def n54_d2 : List (List Nat) := n54_d2_0
theorem n54_l2 : LevelN true n54_T 2 n54_d2 := n54_l2_0
def n54_x2 := toC16 n54_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_len2 : 1 = n54_d2.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_L : LowN true n54_R n54_T 3 :=
  lowSearch n54_B n54_l2 (by decide +kernel)

def n58_T : Nat := 0x4c0a4c0a4c0a4c0a
def n58_R : List Nat := [0,1,2,3]
def n58_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,1,5),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_B : baseOK n58_T n58_R n58_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_s0 : SliceProp true n58_R n58_T (0xcccc,3,[0,2,3],false) :=
  mkSlice (w := 2) n58_B n13_B n13_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_s1 : SliceProp true n58_R n58_T (0xf0f,3,[0,1,3],false) :=
  mkSlice (w := 0) n58_B n54_B n54_L (by decide +kernel)
def n58_Z : List SliceD := [(0xcccc,3,[0,2,3],false),(0xf0f,3,[0,1,3],false)]
theorem n58_Z_ok : ∀ s ∈ n58_Z, SliceProp true n58_R n58_T s := by
  simp only [n58_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n58_s0
  · exact n58_s1
def n58_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[])]
def n58_t : Tabs := (n58_C.map (mkCut true n58_Z),[],[[]],[1,3,10,11,14],[0,2,4,5,6,7,8,9,12,13,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_tp : TabsP true n58_R n58_T n58_t :=
  mkTabsP (cutsGood n58_Z_ok (by decide +kernel)) (by decide +kernel)
def n58_PM : List Nat := [2,8,0x400,0x800,0x4000]
def n58_QM : List Nat := [1,4,16,32,64,0x80,0x100,0x200,0x1000,0x2000,0x8000]
def n58_C16 := toC16 n58_t.cuts
def n58_K16 := toC16 (n58_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_cfg : DagCfg true n58_R n58_T n58_E n58_t 2 2 2047 5 11 2048 0x100200400801 0x7fffffffffffff n58_PM n58_QM n58_C16 n58_K16 := mkDagCfg n58_B n58_tp (by decide +kernel)
def n58_d3_0 : List (List Nat) := [[w42,w139,w186,w277],[w139,w172,w218,w277]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_l3_0 : LevelN true n58_T 3 n58_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n58_cfg (LevelN_nil true n58_T 2) rfl rfl (by decide +kernel)
def n58_d3 : List (List Nat) := n58_d3_0
theorem n58_l3 : LevelN true n58_T 3 n58_d3 := n58_l3_0
def n58_x3 := toC16 n58_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_len3 : 2 = n58_d3.length := by decide +kernel
def n58_d4_0 : List (List Nat) := [[w139,w186,w218,w277]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_l4_0 : LevelN true n58_T 4 n58_d4_0 :=
  levelStep_fast (nl := 2) (nx := n58_x3) (hintWords 4 32 [0x78]) n58_cfg n58_l3 n58_len3 rfl (by decide +kernel)
def n58_d4 : List (List Nat) := n58_d4_0
theorem n58_l4 : LevelN true n58_T 4 n58_d4 := n58_l4_0
def n58_x4 := toC16 n58_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_len4 : 1 = n58_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_L : LowN true n58_R n58_T 5 :=
  lowSearch n58_B n58_l4 (by decide +kernel)

def n66_T : Nat := 0xcfa0cfa0cfa0cfa
def n66_R : List Nat := [0,1,2,3]
def n66_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_B : baseOK n66_T n66_R n66_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_s0 : SliceProp true n66_R n66_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n66_B n14_B n14_L (by decide +kernel)
def n66_Z : List SliceD := [(0x5555,4,[1,2,3],false)]
theorem n66_Z_ok : ∀ s ∈ n66_Z, SliceProp true n66_R n66_T s := by
  simp only [n66_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n66_s0
def n66_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(0,0,2)]),(0,[(3,0,2)])]
def n66_t : Tabs := (n66_C.map (mkCut true n66_Z),[],[],[1,3,4,5,6,7,10,11],[0,2,8,9,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_tp : TabsP true n66_R n66_T n66_t :=
  mkTabsP (cutsGood n66_Z_ok (by decide +kernel)) (by decide +kernel)
def n66_PM : List Nat := [2,8,16,32,64,0x80,0x400,0x800]
def n66_QM : List Nat := [1,4,0x100,0x200,0x1000,0x2000,0x4000,0x8000]
def n66_C16 := toC16 n66_t.cuts
def n66_K16 := toC16 (n66_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_cfg : DagCfg true n66_R n66_T n66_E n66_t 5 5 255 8 8 256 0x101010101010101 0xffffffffffffffff n66_PM n66_QM n66_C16 n66_K16 := mkDagCfg n66_B n66_tp (by decide +kernel)
def n66_d4_0 : List (List Nat) := [[w139,w186,w218,w277]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_l4_0 : LevelN true n66_T 4 n66_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x8d1000]) n66_cfg (LevelN_nil true n66_T 3) rfl rfl (by decide +kernel)
def n66_d4 : List (List Nat) := n66_d4_0
theorem n66_l4 : LevelN true n66_T 4 n66_d4 := n66_l4_0
def n66_x4 := toC16 n66_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_len4 : 1 = n66_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_L : LowN true n66_R n66_T 5 :=
  lowSearch n66_B n66_l4 (by decide +kernel)

def n71_T : Nat := 0x410041004100410
def n71_R : List Nat := [0,1,2,3]
def n71_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,0,4),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_B : baseOK n71_T n71_R n71_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_s0 : SliceProp true n71_R n71_T (0x5555,5,[1,2,3],false) :=
  mkSlice (w := 0) n71_B n17_B n17_L (by decide +kernel)
def n71_Z : List SliceD := [(0x5555,5,[1,2,3],false)]
theorem n71_Z_ok : ∀ s ∈ n71_Z, SliceProp true n71_R n71_T s := by
  simp only [n71_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n71_s0
def n71_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,0,1)]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(3,0,1)]),(0,[(0,0,2)]),(0,[(1,0,2)]),(0,[(2,0,2)]),(0,[(3,0,2)]),(0,[(0,1,2)]),(0,[(1,1,2)]),(0,[(2,1,2)]),(0,[(3,1,2)])]
def n71_t : Tabs := (n71_C.map (mkCut true n71_Z),[],[],[4,10],[0,1,2,3,5,6,7,8,9,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_tp : TabsP true n71_R n71_T n71_t :=
  mkTabsP (cutsGood n71_Z_ok (by decide +kernel)) (by decide +kernel)
def n71_PM : List Nat := [16,0x400]
def n71_QM : List Nat := [1,2,4,8,32,64,0x80,0x100,0x200,0x800,0x1000,0x2000,0x4000,0x8000]
def n71_C16 := toC16 n71_t.cuts
def n71_K16 := toC16 (n71_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_cfg : DagCfg true n71_R n71_T n71_E n71_t 13 13 16383 2 14 16384 0x4001 0xfffffff n71_PM n71_QM n71_C16 n71_K16 := mkDagCfg n71_B n71_tp (by decide +kernel)
def n71_d5_0 : List (List Nat) := [[w139,w186,w218,w277]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_l5_0 : LevelN true n71_T 5 n71_d5_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 16 [0,0xcba98765432100]) n71_cfg (LevelN_nil true n71_T 4) rfl rfl (by decide +kernel)
def n71_d5 : List (List Nat) := n71_d5_0
theorem n71_l5 : LevelN true n71_T 5 n71_d5 := n71_l5_0
def n71_x5 := toC16 n71_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_len5 : 1 = n71_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_L : LowN true n71_R n71_T 6 :=
  lowSearch n71_B n71_l5 (by decide +kernel)

def n74_T : Nat := 0x10fa10fa10fa10fa
def n74_R : List Nat := [0,1,2,3]
def n74_E : List (Nat × Nat × Nat) := [(0,0,1),(1,12,14),(2,0,4),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_B : baseOK n74_T n74_R n74_E = true := by decide +kernel
def n74_Z : List SliceD := []
theorem n74_Z_ok : ∀ s ∈ n74_Z, SliceProp true n74_R n74_T s := by simp [n74_Z]
def n74_C : List (Nat × List (Nat × Nat × Nat)) := []
def n74_t : Tabs := (n74_C.map (mkCut true n74_Z),[],[],[1,3,4,5,6,7,12],[0,2,8,9,10,11,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_tp : TabsP true n74_R n74_T n74_t :=
  mkTabsP (cutsGood n74_Z_ok (by decide +kernel)) (by decide +kernel)
def n74_PM : List Nat := [2,8,16,32,64,0x80,0x1000]
def n74_QM : List Nat := [1,4,0x100,0x200,0x400,0x800,0x2000,0x4000,0x8000]
def n74_C16 := toC16 n74_t.cuts
def n74_K16 := toC16 (n74_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_cfg : DagCfg true n74_R n74_T n74_E n74_t 0 0 511 7 9 512 0x40201008040201 0x7fffffffffffffff n74_PM n74_QM n74_C16 n74_K16 := mkDagCfg n74_B n74_tp (by decide +kernel)
def n74_d3_0 : List (List Nat) := [[w139,w186,w218,w277]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_l3_0 : LevelN true n74_T 3 n74_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n74_cfg (LevelN_nil true n74_T 2) rfl rfl (by decide +kernel)
def n74_d3 : List (List Nat) := n74_d3_0
theorem n74_l3 : LevelN true n74_T 3 n74_d3 := n74_l3_0
def n74_x3 := toC16 n74_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_len3 : 1 = n74_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_L : LowN true n74_R n74_T 4 :=
  lowSearch n74_B n74_l3 (by decide +kernel)

def n78_T : Nat := 0x40c10fa040c10fa
def n78_R : List Nat := [0,1,2,3,4]
def n78_E : List (Nat × Nat × Nat) := [(0,0,1),(1,12,14),(2,0,4),(3,1,9),(4,1,17)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n78_B : baseOK n78_T n78_R n78_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n78_s0 : SliceProp true n78_R n78_T (0x55555555,6,[1,2,3,4],false) :=
  mkSlice (w := 0) n78_B n21_B n21_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n78_s1 : SliceProp true n78_R n78_T (0x33333333,4,[0,2,3,4],false) :=
  mkSlice (w := 0) n78_B n49_B n49_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n78_s2 : SliceProp true n78_R n78_T (0xcccccccc,6,[0,2,3,4],false) :=
  mkSlice (w := 2) n78_B n53_B n53_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n78_s3 : SliceProp true n78_R n78_T (0xf0f0f0f,5,[0,1,3,4],false) :=
  mkSlice (w := 0) n78_B n58_B n58_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n78_s4 : SliceProp true n78_R n78_T (0xff00ff,5,[0,1,2,4],false) :=
  mkSlice (w := 0) n78_B n66_B n66_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n78_s5 : SliceProp true n78_R n78_T (0xff00ff00,6,[0,1,2,4],false) :=
  mkSlice (w := 8) n78_B n71_B n71_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n78_s6 : SliceProp true n78_R n78_T (0xffff,4,[0,1,2,3],false) :=
  mkSlice (w := 0) n78_B n74_B n74_L (by decide +kernel)
def n78_Z : List SliceD := [(0x55555555,6,[1,2,3,4],false),(0x33333333,4,[0,2,3,4],false),(0xcccccccc,6,[0,2,3,4],false),(0xf0f0f0f,5,[0,1,3,4],false),(0xff00ff,5,[0,1,2,4],false),(0xff00ff00,6,[0,1,2,4],false),(0xffff,4,[0,1,2,3],false)]
theorem n78_Z_ok : ∀ s ∈ n78_Z, SliceProp true n78_R n78_T s := by
  simp only [n78_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact n78_s0
  · exact n78_s1
  · exact n78_s2
  · exact n78_s3
  · exact n78_s4
  · exact n78_s5
  · exact n78_s6
def n78_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,0,1)]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(3,0,1)]),(0,[(0,0,2)]),(0,[(1,0,2)]),(0,[(2,0,2)]),(0,[(3,0,2)]),(0,[(0,0,3)]),(0,[(1,0,3)]),(0,[(2,0,3)]),(0,[(3,0,3)]),(0,[(0,1,2)]),(0,[(1,1,2)]),(0,[(2,1,2)]),(0,[(3,1,2)]),(0,[(0,1,3)]),(0,[(1,1,3)]),(0,[(2,1,3)]),(0,[(3,1,3)]),(0,[(0,2,3)]),(0,[(1,2,3)]),(0,[(2,2,3)]),(0,[(3,2,3)]),(2,[]),(5,[]),(3,[]),(2,[(1,1,3)]),(0,[(1,1,3),(3,0,4)]),(5,[(1,2,3),(0,1,4)]),(5,[(1,2,3)]),(6,[]),(2,[(3,1,3)]),(5,[(3,2,3)]),(1,[]),(2,[(2,0,1)]),(5,[(3,0,1),(1,2,4)]),(4,[]),(2,[(1,0,1)]),(4,[(1,0,3)]),(2,[(0,1,3),(1,0,4)]),(5,[(3,0,1)]),(5,[(3,0,1),(0,3,4)]),(2,[(2,0,3)]),(3,[(3,1,3)]),(5,[(3,0,1),(1,3,4)]),(2,[(1,0,3)]),(5,[(3,0,1),(3,3,4)]),(2,[(0,0,3)]),(5,[(3,0,1),(1,0,3)]),(0,[(3,0,3),(1,1,4)]),(4,[(2,1,2)]),(3,[(0,1,3)]),(4,[(0,1,3)]),(5,[(3,0,1),(0,1,3)]),(0,[(3,1,2),(1,0,4)]),(0,[(0,1,3),(1,0,4)]),(0,[(0,2,3),(1,0,4)]),(4,[(1,0,2)]),(5,[(1,0,2)]),(5,[(1,0,2),(1,0,3)]),(3,[(0,0,2)]),(5,[(1,0,3),(1,0,2)]),(5,[(0,2,3),(1,0,4)]),(0,[(3,0,3),(2,1,4)]),(5,[(0,1,2),(1,0,2)]),(0,[(2,1,2),(3,0,1)]),(5,[(2,1,2)]),(2,[(3,1,3),(1,0,1)]),(2,[(0,1,3),(1,0,1)]),(0,[(0,1,3),(2,0,4)]),(0,[(2,1,2),(2,0,4)]),(0,[(2,0,1),(0,0,2)]),(4,[(2,1,2),(1,0,2)]),(2,[(1,0,1),(0,2,4)]),(2,[(1,0,1),(3,2,4)]),(0,[(1,1,3),(0,0,4)]),(5,[(1,0,2),(0,1,4)]),(0,[(2,1,2),(1,0,1)]),(2,[(0,1,2),(1,0,4)]),(5,[(1,1,2)]),(0,[(1,0,1),(0,2,4)]),(0,[(0,0,2),(2,1,4)]),(0,[(1,0,1),(0,3,4)]),(5,[(0,1,3)]),(2,[(2,1,3),(1,0,4)]),(5,[(2,1,3),(1,0,4)]),(5,[(2,1,3),(1,2,4)]),(0,[(1,0,1),(3,3,4)]),(5,[(2,1,3)]),(0,[(1,2,3),(0,1,4)]),(0,[(1,2,3),(2,1,4)]),(0,[(2,1,2),(2,1,3)]),(0,[(2,1,3),(3,1,3)]),(5,[(1,2,3),(3,0,4)]),(0,[(3,1,3),(2,1,3)]),(5,[(3,2,3),(1,0,2)]),(0,[(0,1,2),(1,3,4)]),(5,[(1,0,2),(1,3,4)]),(0,[(0,1,2),(2,3,4)]),(5,[(1,0,2),(2,3,4)]),(3,[(2,0,2)]),(0,[(2,1,2),(1,1,3)]),(0,[(1,1,3),(3,2,4)]),(0,[(1,1,3),(0,2,4)]),(5,[(1,0,2),(3,3,4)]),(0,[(0,2,3),(2,1,4)]),(0,[(3,1,3),(2,2,4)]),(0,[(2,2,3),(2,1,4)]),(2,[(3,0,1)]),(5,[(3,0,2)]),(5,[(3,0,2),(1,3,4)]),(5,[(3,0,2),(2,3,4)]),(2,[(0,0,1)]),(0,[(0,0,2),(1,1,4)]),(5,[(3,2,3),(3,0,2)]),(0,[(0,2,3),(1,1,4)]),(2,[(3,0,2)]),(0,[(3,1,2),(2,0,4)]),(5,[(0,0,1)]),(2,[(3,0,2),(1,1,4)]),(5,[(2,0,2)]),(0,[(3,0,2),(1,3,4)]),(0,[(1,2,3),(3,0,4)]),(0,[(1,2,3),(0,0,4)]),(5,[(2,0,3)]),(5,[(0,0,3)]),(5,[(1,0,3)]),(2,[(2,1,2),(1,0,4)]),(2,[(3,2,3),(1,0,4)]),(0,[(0,1,3),(1,2,4)]),(5,[(1,0,3),(3,0,3)]),(5,[(3,0,3),(1,0,3)]),(2,[(2,1,2)]),(5,[(3,1,2)]),(0,[(0,0,2),(1,3,4)]),(0,[(1,0,3),(0,2,4)]),(5,[(1,0,3),(0,1,4)]),(5,[(1,0,3),(3,2,4)]),(2,[(3,0,3)]),(5,[(3,0,3),(2,1,4)]),(5,[(3,0,3),(1,2,4)]),(5,[(3,0,3)]),(2,[(3,0,3),(1,2,4)]),(2,[(3,0,3),(2,2,4)]),(5,[(0,1,2)]),(5,[(0,1,2),(1,0,4)]),(2,[(2,2,3),(1,0,4)]),(5,[(2,2,3)]),(0,[(0,0,1),(3,2,4)]),(0,[(0,0,1),(0,2,4)]),(2,[(1,0,1),(2,1,2)]),(2,[(1,0,1),(0,1,3)]),(5,[(0,1,2),(1,3,4)]),(2,[(2,1,3)]),(2,[(0,1,3)]),(5,[(0,1,2),(2,3,4)]),(5,[(0,1,2),(0,1,3)]),(5,[(0,1,2),(1,2,3)]),(5,[(2,1,2),(0,3,4)]),(5,[(2,1,2),(3,3,4)]),(5,[(1,1,3)]),(5,[(2,1,3),(2,1,2)]),(2,[(3,1,2)]),(2,[(1,1,2)]),(5,[(2,1,2),(1,2,3)]),(5,[(0,2,3),(2,1,4)]),(2,[(0,1,3),(2,2,4)]),(2,[(1,0,2)]),(5,[(1,0,1)]),(0,[(0,0,3),(0,0,2)]),(2,[(0,2,3),(1,1,4)]),(2,[(2,2,3),(1,1,4)]),(5,[(1,1,2),(2,1,3)]),(5,[(0,1,3),(3,1,2)]),(5,[(3,1,2),(0,1,3)]),(2,[(1,2,3)]),(2,[(2,2,3)]),(5,[(0,1,3),(1,1,3)]),(4,[(3,1,3)]),(2,[(0,1,2),(1,3,4)]),(2,[(3,2,3)]),(5,[(3,1,3)]),(2,[(0,2,3)]),(0,[(0,0,2),(0,0,3)]),(5,[(0,1,3),(1,0,4)]),(5,[(2,1,3),(0,1,3)]),(5,[(0,1,3),(1,2,4)]),(0,[(1,2,3),(2,0,4)]),(0,[(0,0,2),(3,3,4)]),(2,[(0,1,2)]),(0,[(0,1,2),(2,0,4)]),(5,[(0,2,3)]),(2,[(0,1,2),(2,3,4)]),(3,[(2,1,2)]),(0,[(0,1,2),(3,3,4)]),(0,[(0,1,3),(2,2,4)]),(5,[(1,2,3),(3,1,4)]),(5,[(0,1,2),(3,3,4)]),(5,[(3,2,3),(1,2,3)]),(5,[(2,2,3),(1,0,4)]),(5,[(2,2,3),(3,2,3)]),(5,[(3,2,3),(1,0,4)]),(5,[(3,2,3),(2,1,4)]),(0,[(0,2,3),(2,0,4)]),(2,[(0,2,3),(2,1,4)]),(0,[(2,2,3),(2,0,4)])]
def n78_t : Tabs := (n78_C.map (mkCut true n78_Z),[],[[]],[1,3,4,5,6,7,12,18,19,26],[0,2,8,9,10,11,13,14,15,16,17,20,21,22,23,27])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n78_tp : TabsP true n78_R n78_T n78_t :=
  mkTabsP (cutsGood n78_Z_ok (by decide +kernel)) (by decide +kernel)
def n78_PM : List Nat := [2,8,16,32,64,0x80,0x1000,0x40000,0x80000,0x4000000]
def n78_QM : List Nat := [1,4,0x100,0x200,0x400,0x800,0x2000,0x4000,0x8000,0x10000,0x20000,0x100000,0x200000,0x400000,0x800000,0x8000000]
def n78_C16 := toC16 n78_t.cuts
def n78_K16 := toC16 (n78_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n78_cfg : DagCfg true n78_R n78_T n78_E n78_t 208 208 65535 10 16 65536 0x1000100010001000100010001000100010001 0xffffffffffffffffffffffffffffffffffffffff n78_PM n78_QM n78_C16 n78_K16 := mkDagCfg n78_B n78_tp (by decide +kernel)
def n78_d3_0 : List (List Nat) := [[w51,w149,w253,w289],[w15,w50,w139,w277],[w34,w201,w218,w308],[w186,w201,w248,w308]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n78_l3_0 : LevelN true n78_T 3 n78_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n78_cfg (LevelN_nil true n78_T 2) rfl rfl (by decide +kernel)
def n78_d3 : List (List Nat) := n78_d3_0
theorem n78_l3 : LevelN true n78_T 3 n78_d3 := n78_l3_0
def n78_x3 := toC16 n78_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n78_len3 : 4 = n78_d3.length := by decide +kernel
def n78_d4_0 : List (List Nat) := [[w99,w218,w229,w277,w300],[w62,w186,w253,w277,w297],[w186,w190,w253,w277,w289],[w123,w186,w253,w277,w289],[w186,w238,w253,w277,w289],[w51,w112,w253,w277,w289],[w125,w186,w253,w277,w289],[w15,w62,w112,w186,w277],[w96,w186,w253,w277,w289],[w186,w229,w253,w277,w300],[w186,w231,w253,w277,w289],[w51,w253,w277,w289,w300]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n78_l4_0 : LevelN true n78_T 4 n78_d4_0 :=
  levelStep_fast (nl := 4) (nx := n78_x3) (hintWords 64 10 [0xf72]) n78_cfg n78_l3 n78_len3 rfl (by decide +kernel)
def n78_d4_1 : List (List Nat) := [[w48,w253,w277,w289,w300],[w15,w186,w218,w245,w300],[w15,w95,w139,w186,w277],[w15,w139,w165,w175,w277],[w15,w46,w139,w186,w277],[w47,w205,w253,w277,w289],[w47,w81,w139,w277,w289],[w47,w142,w253,w277,w289],[w8,w15,w47,w139,w277],[w186,w206,w218,w245,w289],[w15,w139,w186,w220,w277],[w51,w152,w253,w277,w289]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n78_l4_1 : LevelN true n78_T 4 n78_d4_1 :=
  levelStep_fast (nl := 4) (nx := n78_x3) (hintWords 256 8 [0xd04a4a49]) n78_cfg n78_l3 n78_len3 rfl (by decide +kernel)
def n78_d4_2 : List (List Nat) := [[w51,w139,w245,w253,w289],[w26,w51,w139,w253,w289],[w51,w139,w277,w289,w318],[w15,w51,w139,w277,w289],[w69,w139,w186,w277,w289],[w139,w182,w218,w245,w289],[w139,w182,w218,w249,w277],[w15,w139,w182,w218,w277],[w156,w186,w218,w245,w289],[w15,w139,w166,w186,w277],[w15,w62,w139,w186,w245],[w15,w26,w62,w139,w186]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n78_l4_2 : LevelN true n78_T 4 n78_d4_2 :=
  levelStep_fast (nl := 4) (nx := n78_x3) (hintWords 2 64 []) n78_cfg n78_l3 n78_len3 rfl (by decide +kernel)
def n78_d4_3 : List (List Nat) := [[w15,w69,w139,w186,w277],[w62,w69,w139,w186,w277],[w139,w185,w218,w245,w289],[w41,w139,w186,w218,w289],[w139,w186,w218,w278,w289],[w26,w139,w185,w218,w289],[w139,w185,w218,w249,w277],[w39,w139,w186,w218,w277],[w15,w139,w185,w218,w277],[w139,w185,w218,w276,w289],[w29,w139,w185,w218,w289],[w139,w185,w218,w277,w320]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n78_l4_3 : LevelN true n78_T 4 n78_d4_3 :=
  levelStep_fast (nl := 4) (nx := n78_x3) (hintWords 256 8 [0xd1]) n78_cfg n78_l3 n78_len3 rfl (by decide +kernel)
def n78_d4_4 : List (List Nat) := [[w28,w139,w185,w218,w277],[w89,w139,w218,w276,w289],[w29,w89,w139,w218,w289],[w139,w178,w218,w277,w320],[w28,w139,w178,w218,w277],[w139,w182,w218,w277,w297],[w139,w146,w182,w218,w277],[w48,w139,w277,w289,w318],[w67,w139,w186,w277,w289],[w186,w201,w240,w277,w289],[w138,w186,w201,w218,w289],[w138,w139,w182,w218,w289]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n78_l4_4 : LevelN true n78_T 4 n78_d4_4 :=
  levelStep_fast (nl := 4) (nx := n78_x3) (hintWords 2 64 []) n78_cfg n78_l3 n78_len3 rfl (by decide +kernel)
def n78_d4_5 : List (List Nat) := [[w175,w198,w201,w218,w289],[w23,w175,w201,w218,w289],[w175,w201,w218,w277,w320],[w28,w175,w201,w218,w277],[w186,w201,w218,w277,w308],[w74,w186,w201,w218,w277],[w34,w198,w201,w218,w289],[w186,w198,w201,w248,w289],[w186,w198,w201,w218,w308],[w74,w186,w198,w201,w218],[w186,w198,w218,w289,w309],[w9,w186,w198,w218,w289]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n78_l4_5 : LevelN true n78_T 4 n78_d4_5 :=
  levelStep_fast (nl := 4) (nx := n78_x3) (hintWords 256 8 [0x97d3d2d3d2]) n78_cfg n78_l3 n78_len3 rfl (by decide +kernel)
def n78_d4_6 : List (List Nat) := [[w186,w201,w218,w274,w289],[w186,w199,w201,w218,w289],[w186,w201,w277,w286,w289],[w97,w139,w182,w277,w289],[w47,w139,w277,w307,w312],[w47,w92,w139,w277,w289],[w139,w186,w221,w277,w289],[w186,w252,w264,w277,w289],[w148,w186,w264,w277,w289],[w139,w218,w265,w277,w307],[w139,w184,w218,w277,w311],[w94,w139,w218,w277,w289]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n78_l4_6 : LevelN true n78_T 4 n78_d4_6 :=
  levelStep_fast (nl := 4) (nx := n78_x3) (hintWords 256 8 [0x862d]) n78_cfg n78_l3 n78_len3 rfl (by decide +kernel)
def n78_d4_7 : List (List Nat) := [[w139,w182,w218,w277,w293],[w139,w182,w218,w224,w277],[w35,w218,w252,w277,w289],[w51,w139,w149,w218,w289],[w49,w139,w277,w289,w312],[w139,w230,w277,w289,w312],[w51,w122,w139,w277,w289],[w68,w139,w182,w277,w289],[w68,w88,w139,w277,w289],[w49,w68,w139,w277,w289],[w30,w68,w139,w277,w289],[w139,w182,w218,w276,w289]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n78_l4_7 : LevelN true n78_T 4 n78_d4_7 :=
  levelStep_fast (nl := 4) (nx := n78_x3) (hintWords 256 8 [0xd0]) n78_cfg n78_l3 n78_len3 rfl (by decide +kernel)
def n78_d4_8 : List (List Nat) := [[w88,w139,w218,w276,w289],[w141,w182,w218,w277,w289],[w139,w182,w204,w218,w289],[w139,w182,w218,w277,w294],[w88,w141,w218,w277,w289]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n78_l4_8 : LevelN true n78_T 4 n78_d4_8 :=
  levelStep_fast (nl := 4) (nx := n78_x3) (hintWords 2 64 []) n78_cfg n78_l3 n78_len3 rfl (by decide +kernel)
def n78_d4 : List (List Nat) := (((n78_d4_0 ++ n78_d4_1) ++ (n78_d4_2 ++ n78_d4_3)) ++ ((n78_d4_4 ++ n78_d4_5) ++ (n78_d4_6 ++ (n78_d4_7 ++ n78_d4_8))))
theorem n78_l4 : LevelN true n78_T 4 n78_d4 := (LevelN_append (LevelN_append (LevelN_append n78_l4_0 n78_l4_1) (LevelN_append n78_l4_2 n78_l4_3)) (LevelN_append (LevelN_append n78_l4_4 n78_l4_5) (LevelN_append n78_l4_6 (LevelN_append n78_l4_7 n78_l4_8))))
def n78_x4 := toC16 n78_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n78_len4 : 101 = n78_d4.length := by decide +kernel
def n78_d5_0 : List (List Nat) := [[w139,w182,w218,w277,w289,w312],[w139,w182,w218,w277,w289],[w186,w218,w236,w277,w289,w300],[w139,w186,w218,w277,w289,w314],[w12,w139,w186,w218,w277,w289],[w139,w186,w218,w277,w289,w290],[w32,w186,w218,w277,w289,w300],[w99,w139,w186,w218,w277,w303],[w99,w102,w139,w186,w218,w277],[w139,w186,w218,w235,w277,w289],[w99,w186,w218,w277,w295,w300],[w47,w139,w218,w277,w289,w295]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n78_l5_0 : LevelN true n78_T 5 n78_d5_0 :=
  levelStep_fast (nl := 101) (nx := n78_x4) (hintWords 64 10 [0xb69a1d01e79d]) n78_cfg n78_l4 n78_len4 rfl (by decide +kernel)
def n78_d5_1 : List (List Nat) := [[w139,w175,w218,w277,w289,w295],[w63,w139,w186,w218,w277,w289],[w139,w186,w218,w219,w277,w289],[w99,w160,w186,w218,w277,w300],[w139,w186,w218,w260,w277,w289],[w47,w99,w218,w277,w289,w300],[w99,w175,w218,w277,w289,w300],[w99,w180,w218,w277,w289,w300],[w99,w139,w218,w229,w277,w289],[w47,w99,w139,w277,w289,w312],[w11,w47,w99,w139,w277,w289],[w99,w139,w218,w265,w277,w289]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n78_l5_1 : LevelN true n78_T 5 n78_d5_1 :=
  levelStep_fast (nl := 101) (nx := n78_x4) (hintWords 256 8 [0x2a33d0000cd01d2f,51]) n78_cfg n78_l4 n78_len4 rfl (by decide +kernel)
def n78_d5_2 : List (List Nat) := [[w139,w186,w218,w233,w277,w289],[w99,w139,w186,w218,w277,w311],[w70,w99,w139,w186,w218,w277],[w103,w139,w186,w218,w277,w289],[w99,w154,w186,w218,w277,w289],[w139,w186,w218,w234,w277,w289],[w99,w186,w218,w252,w277,w289],[w60,w99,w139,w186,w218,w289],[w139,w161,w186,w218,w277,w289],[w100,w139,w186,w218,w277,w289],[w104,w139,w186,w218,w277,w289],[w99,w156,w186,w218,w277,w289]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n78_l5_2 : LevelN true n78_T 5 n78_d5_2 :=
  levelStep_fast (nl := 101) (nx := n78_x4) (hintWords 64 10 [0x640759e4067899f]) n78_cfg n78_l4 n78_len4 rfl (by decide +kernel)
def n78_d5_3 : List (List Nat) := [[w139,w186,w218,w277,w280,w289],[w99,w186,w218,w277,w283,w289],[w99,w139,w186,w277,w286,w289],[w25,w99,w139,w186,w277,w289],[w101,w139,w186,w218,w277,w289],[w186,w218,w253,w277,w289,w297],[w112,w165,w186,w253,w277,w289],[w47,w112,w186,w253,w277,w289],[w112,w186,w215,w253,w277,w289],[w62,w112,w186,w253,w277,w289],[w112,w186,w218,w277,w289,w318],[w15,w112,w186,w218,w277,w289]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n78_l5_3 : LevelN true n78_T 5 n78_d5_3 :=
  levelStep_fast (nl := 101) (nx := n78_x4) (hintWords 256 8 [0x27d3d21bd127193a,0x1ad7d100d63cd5d4,0xd7001a]) n78_cfg n78_l4 n78_len4 rfl (by decide +kernel)
def n78_d5_4 : List (List Nat) := [[w165,w186,w253,w277,w289,w300],[w47,w186,w253,w277,w289,w300],[w170,w186,w218,w277,w289,w300],[w186,w215,w253,w277,w289,w300],[w62,w186,w253,w277,w289,w300],[w186,w217,w253,w277,w289,w300],[w65,w186,w253,w277,w289,w300],[w186,w218,w245,w253,w289,w300],[w186,w218,w245,w289,w300],[w26,w186,w218,w253,w289,w300],[w186,w218,w249,w253,w277,w300],[w15,w186,w218,w253,w277,w300]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n78_l5_4 : LevelN true n78_T 5 n78_d5_4 :=
  levelStep_fast (nl := 101) (nx := n78_x4) (hintWords 256 8 [0x143ddb2727dad9d8,0x28283f0d3edddc11,0xdd400d0d0d]) n78_cfg n78_l4 n78_len4 rfl (by decide +kernel)
def n78_d5_5 : List (List Nat) := [[w186,w218,w252,w277,w289,w300],[w95,w139,w186,w253,w277,w289],[w139,w165,w175,w253,w277,w289],[w139,w165,w186,w245,w253,w289],[w26,w139,w165,w186,w253,w289],[w139,w165,w186,w277,w289,w318],[w15,w139,w165,w186,w277,w289],[w151,w186,w218,w253,w277,w289],[w47,w139,w186,w218,w245,w289],[w47,w151,w186,w253,w277,w289],[w46,w139,w186,w253,w277,w289],[w139,w186,w229,w253,w277,w289]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n78_l5_5 : LevelN true n78_T 5 n78_d5_5 :=
  levelStep_fast (nl := 101) (nx := n78_x4) (hintWords 256 8 [0x4119430f0ddfde41,0x46e045000300dfde,0x3c47d900]) n78_cfg n78_l4 n78_len4 rfl (by decide +kernel)
def n78_d5_6 : List (List Nat) := [[w47,w139,w170,w253,w277,w289],[w47,w139,w172,w253,w277,w289],[w8,w47,w139,w253,w277,w289],[w47,w139,w186,w245,w253,w289],[w26,w47,w139,w186,w253,w289],[w47,w139,w186,w277,w289,w318],[w15,w47,w139,w186,w277,w289],[w139,w170,w186,w218,w245,w289],[w26,w139,w170,w186,w218,w289],[w139,w186,w218,w277,w289,w306],[w139,w186,w218,w253,w258,w289],[w32,w139,w186,w218,w245,w289]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n78_l5_6 : LevelN true n78_T 5 n78_d5_6 :=
  levelStep_fast (nl := 101) (nx := n78_x4) (hintWords 256 8 [0xe4e347e249e14827,0xe4e0334c4c0f4b0d,0x4c0f0d4d4c4c4b]) n78_cfg n78_l4 n78_len4 rfl (by decide +kernel)
def n78_d5_7 : List (List Nat) := [[w26,w32,w139,w186,w218,w289],[w186,w205,w218,w253,w277,w289],[w139,w186,w253,w264,w277,w289],[w139,w186,w218,w269,w277,w289],[w81,w139,w186,w218,w277,w289],[w186,w206,w218,w253,w277,w289],[w139,w186,w218,w270,w277,w289],[w80,w139,w186,w218,w277,w289],[w139,w175,w186,w218,w245,w289],[w15,w139,w175,w186,w218,w277],[w142,w186,w218,w253,w277,w289],[w139,w186,w220,w253,w277,w289]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n78_l5_7 : LevelN true n78_T 5 n78_d5_7 :=
  levelStep_fast (nl := 101) (nx := n78_x4) (hintWords 256 8 [0x5251000550e14f4b,0x4de529e2530f530f,0xdfe00de500541a26,0xe6580057e33b56]) n78_cfg n78_l4 n78_len4 rfl (by decide +kernel)
def n78_d5_8 : List (List Nat) := [[w139,w186,w218,w254,w277,w289],[w139,w186,w218,w251,w277,w289],[w8,w139,w186,w218,w245,w289],[w8,w139,w186,w218,w249,w277],[w8,w15,w139,w186,w218,w277],[w154,w186,w218,w253,w277,w289],[w139,w168,w218,w253,w277,w289],[w51,w139,w186,w253,w277,w289],[w51,w139,w253,w277,w289],[w139,w186,w215,w245,w253,w289],[w26,w139,w186,w215,w253,w289],[w139,w186,w215,w277,w289,w318]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n78_l5_8 : LevelN true n78_T 5 n78_d5_8 :=
  levelStep_fast (nl := 101) (nx := n78_x4) (hintWords 256 8 [0x4600e4e659591a26,0xdbd5471b4747e747,0x5be80debeae9e847,0xecea5de90f5c]) n78_cfg n78_l4 n78_len4 rfl (by decide +kernel)
def n78_d5_9 : List (List Nat) := [[w15,w139,w186,w215,w277,w289],[w122,w186,w218,w253,w277,w289],[w139,w182,w218,w253,w277,w289],[w139,w186,w218,w245,w289,w312],[w139,w186,w218,w249,w277,w312],[w15,w139,w186,w218,w277,w312],[w156,w186,w218,w253,w277,w289],[w62,w139,w186,w218,w245,w289],[w15,w62,w139,w186,w218,w277],[w62,w156,w186,w253,w277,w289],[w139,w166,w186,w253,w277,w289],[w62,w139,w186,w277,w289,w318]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n78_l5_9 : LevelN true n78_T 5 n78_d5_9 :=
  levelStep_fast (nl := 101) (nx := n78_x4) (hintWords 256 8 [0xee1eed5f005eeb00,0x5eef00ee4bedef,0x6000f1000df0f0]) n78_cfg n78_l4 n78_len4 rfl (by decide +kernel)
def n78_d5_10 : List (List Nat) := [[w62,w139,w186,w245,w253,w289],[w26,w62,w139,w186,w253,w289],[w62,w139,w186,w249,w253,w277],[w15,w62,w139,w186,w253,w277],[w15,w62,w139,w186,w277,w289],[w15,w62,w139,w186,w277],[w139,w186,w218,w253,w277,w316],[w40,w139,w186,w218,w253,w277],[w139,w186,w218,w245,w253,w316],[w40,w139,w186,w218,w245,w253],[w139,w186,w218,w245,w249,w289],[w139,w186,w218,w245,w289,w318]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n78_l5_10 : LevelN true n78_T 5 n78_d5_10 :=
  levelStep_fast (nl := 101) (nx := n78_x4) (hintWords 256 8 [0xecf3f260f30ff20d,0x6362d75ef1e0f5f4,0x4bf60d3e65636564,0xf7]) n78_cfg n78_l4 n78_len4 rfl (by decide +kernel)
def n78_d5_11 : List (List Nat) := [[w15,w139,w186,w218,w245,w289],[w38,w139,w186,w218,w245,w289],[w26,w139,w186,w218,w249,w289],[w26,w139,w186,w218,w289,w318],[w15,w26,w139,w186,w218,w289],[w26,w38,w139,w186,w218,w289],[w139,w171,w218,w253,w277,w289],[w139,w186,w218,w249,w277,w318],[w139,w185,w218,w253,w277,w289],[w15,w139,w186,w218,w277,w318],[w139,w186,w218,w253,w276,w289],[w122,w186,w218,w277,w289,w318]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n78_l5_11 : LevelN true n78_T 5 n78_d5_11 :=
  levelStep_fast (nl := 101) (nx := n78_x4) (hintWords 256 8 [0xf840f8f0f2dd0d0d,0xfa67f7f30f4cf95f,0x5efc00fcfaf9f6fb,0x5f000f0d]) n78_cfg n78_l4 n78_len4 rfl (by decide +kernel)
def n78_d5_12 : List (List Nat) := [[w139,w185,w218,w277,w289,w318],[w139,w185,w218,w277,w289],[w89,w139,w218,w277,w289,w318],[w65,w139,w186,w277,w289,w318],[w139,w186,w218,w276,w289,w318],[w29,w139,w186,w218,w289,w318],[w15,w38,w139,w186,w218,w277],[w139,w186,w218,w246,w253,w289],[w186,w218,w253,w277,w283,w289],[w22,w139,w218,w253,w277,w289],[w139,w186,w253,w277,w286,w289],[w139,w186,w218,w277,w288,w289]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n78_l5_12 : LevelN true n78_T 5 n78_d5_12 :=
  levelStep_fast (nl := 101) (nx := n78_x4) (hintWords 512 7 [0x13600ff7e3f9fa1d,0x1a202fd300020501,0x3c1afb813f8be69,0x1e690007c8026]) n78_cfg n78_l4 n78_len4 rfl (by decide +kernel)
def n78_d5_13 : List (List Nat) := [[w27,w139,w186,w218,w277,w289],[w139,w186,w222,w253,w277,w289],[w139,w186,w218,w255,w277,w289],[w139,w186,w218,w250,w277,w289],[w139,w186,w218,w277,w289,w299],[w47,w139,w186,w277,w289,w296],[w139,w178,w218,w277,w289,w296],[w139,w178,w218,w277,w289],[w85,w139,w218,w277,w289,w296],[w62,w139,w186,w277,w289,w296],[w46,w105,w139,w186,w277,w289],[w105,w139,w186,w229,w277,w289]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n78_l5_13 : LevelN true n78_T 5 n78_d5_13 :=
  levelStep_fast (nl := 101) (nx := n78_x4) (hintWords 512 7 [0x1b4800f360001e6b,0x136090326874660f,0x6f238cc001d]) n78_cfg n78_l4 n78_len4 rfl (by decide +kernel)
def n78_d5_14 : List (List Nat) := [[w47,w105,w139,w172,w277,w289],[w8,w47,w105,w139,w277,w289],[w139,w186,w192,w218,w277,w289],[w105,w139,w186,w264,w277,w289],[w139,w186,w193,w218,w277,w289],[w108,w139,w186,w218,w277,w289],[w105,w139,w186,w220,w277,w289],[w62,w127,w139,w186,w277,w289],[w105,w139,w166,w186,w277,w289],[w139,w186,w218,w277,w281,w289],[w22,w105,w139,w218,w277,w289],[w105,w139,w186,w277,w286,w289]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n78_l5_14 : LevelN true n78_T 5 n78_d5_14 :=
  levelStep_fast (nl := 101) (nx := n78_x4) (hintWords 128 9 [0x1d404de71cdc8]) n78_cfg n78_l4 n78_len4 rfl (by decide +kernel)
def n78_d5_15 : List (List Nat) := [[w109,w139,w186,w218,w277,w289],[w105,w144,w186,w218,w277,w289],[w105,w139,w186,w222,w277,w289],[w139,w186,w218,w243,w277,w289],[w139,w186,w218,w277,w289,w298],[w130,w186,w218,w277,w289,w300],[w186,w218,w239,w277,w289,w300],[w139,w186,w239,w277,w289,w312],[w11,w139,w186,w239,w277,w289],[w139,w186,w218,w277,w289,w315],[w13,w139,w186,w218,w277,w289],[w139,w175,w186,w218,w277,w297]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n78_l5_15 : LevelN true n78_T 5 n78_d5_15 :=
  levelStep_fast (nl := 101) (nx := n78_x4) (hintWords 128 9 [0x64ca3ebe7bdf]) n78_cfg n78_l4 n78_len4 rfl (by decide +kernel)
def n78_d5_16 : List (List Nat) := [[w8,w139,w186,w218,w277,w297],[w139,w179,w218,w277,w289,w297],[w139,w179,w218,w277,w289],[w86,w139,w218,w277,w289,w297],[w139,w186,w218,w277,w297,w312],[w62,w139,w186,w218,w277,w297],[w64,w139,w186,w218,w277,w289],[w139,w186,w218,w257,w277,w289],[w8,w139,w146,w186,w218,w277],[w139,w146,w186,w218,w277,w312],[w65,w112,w186,w218,w277,w289],[w139,w186,w190,w218,w277,w289]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n78_l5_16 : LevelN true n78_T 5 n78_d5_16 :=
  levelStep_fast (nl := 101) (nx := n78_x4) (hintWords 512 7 [0x18a0a7d3e9f4f87b,0x1a4008306446d1]) n78_cfg n78_l4 n78_len4 rfl (by decide +kernel)
def n78_d5_17 : List (List Nat) := [[w112,w186,w201,w218,w277,w289],[w123,w139,w186,w218,w277,w289],[w139,w186,w196,w218,w277,w289],[w112,w186,w206,w218,w277,w289],[w113,w139,w186,w218,w277,w289],[w139,w186,w218,w238,w277,w289],[w112,w186,w218,w252,w277,w289],[w51,w112,w139,w218,w277,w289],[w139,w147,w186,w218,w277,w289],[w112,w139,w182,w218,w277,w289],[w114,w139,w186,w218,w277,w289],[w112,w143,w186,w218,w277,w289]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n78_l5_17 : LevelN true n78_T 5 n78_d5_17 :=
  levelStep_fast (nl := 101) (nx := n78_x4) (hintWords 512 7 [0x208fad3242044627,0x41434d50d20c00d4,0x3506]) n78_cfg n78_l4 n78_len4 rfl (by decide +kernel)
def n78_d5_18 : List (List Nat) := [[w125,w139,w186,w218,w277,w289],[w112,w156,w186,w218,w277,w289],[w129,w186,w218,w277,w289,w300],[w186,w218,w240,w277,w289,w300],[w138,w186,w218,w289,w300],[w186,w201,w218,w277,w289,w300],[w139,w186,w218,w277,w289,w309],[w96,w139,w186,w218,w277,w289],[w139,w186,w218,w277,w291,w300],[w139,w186,w218,w229,w277,w300],[w139,w186,w218,w277,w289,w301],[w139,w186,w218,w231,w277,w289]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n78_l5_18 : LevelN true n78_T 5 n78_d5_18 :=
  levelStep_fast (nl := 101) (nx := n78_x4) (hintWords 256 8 [0x171717841ad61923,0x1a264d29282723,0xda8000d9d000d841,0x334729]) n78_cfg n78_l4 n78_len4 rfl (by decide +kernel)
def n78_d5_19 : List (List Nat) := [[w139,w186,w264,w277,w289,w300],[w79,w139,w186,w277,w289,w300],[w139,w186,w218,w277,w300,w307],[w90,w139,w186,w218,w277,w300],[w139,w186,w218,w277,w289,w310],[w91,w139,w186,w218,w277,w289],[w142,w186,w218,w277,w289,w300],[w139,w186,w218,w267,w277,w289],[w186,w218,w247,w277,w289,w300],[w139,w186,w218,w277,w300,w311],[w70,w139,w186,w218,w277,w300],[w139,w186,w218,w277,w289,w317]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n78_l5_19 : LevelN true n78_T 5 n78_d5_19 :=
  levelStep_fast (nl := 101) (nx := n78_x4) (hintWords 256 8 [0x23888726862353,0xd4d002882897d00,0x691923001f6240]) n78_cfg n78_l4 n78_len4 rfl (by decide +kernel)
def n78_d5_20 : List (List Nat) := [[w71,w139,w186,w218,w277,w289],[w139,w168,w218,w277,w289,w300],[w139,w186,w218,w277,w293,w300],[w139,w186,w218,w224,w277,w300],[w139,w186,w218,w277,w289,w302],[w139,w186,w218,w225,w277,w289],[w51,w139,w218,w277,w289,w300],[w60,w139,w186,w218,w289,w300],[w122,w186,w218,w277,w289,w300],[w139,w182,w218,w277,w289,w300],[w65,w139,w186,w277,w289,w312],[w143,w186,w218,w277,w289,w300]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n78_l5_20 : LevelN true n78_T 5 n78_d5_20 :=
  levelStep_fast (nl := 101) (nx := n78_x4) (hintWords 256 8 [0x1beadb40000064,0x2800]) n78_cfg n78_l4 n78_len4 rfl (by decide +kernel)
def n78_d5_21 : List (List Nat) := [[w11,w65,w139,w186,w277,w289],[w48,w139,w218,w277,w289,w300],[w139,w186,w217,w277,w289,w318],[w139,w185,w218,w277,w289,w300],[w139,w186,w218,w276,w289,w300],[w4,w65,w139,w186,w277,w289],[w22,w139,w218,w277,w289,w300],[w139,w186,w277,w286,w289,w300],[w25,w139,w186,w277,w289,w300],[w144,w186,w218,w277,w289,w300],[w21,w139,w218,w277,w289,w300],[w139,w186,w277,w287,w289,w300]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n78_l5_21 : LevelN true n78_T 5 n78_d5_21 :=
  levelStep_fast (nl := 101) (nx := n78_x4) (hintWords 512 7 [0x42211070dc1db8ec,23]) n78_cfg n78_l4 n78_len4 rfl (by decide +kernel)
def n78_d5_22 : List (List Nat) := [[w24,w139,w186,w277,w289,w300],[w129,w139,w186,w218,w282,w289],[w129,w138,w139,w186,w218,w289],[w139,w186,w218,w242,w277,w289],[w139,w186,w218,w240,w282,w289],[w138,w139,w186,w218,w240,w289],[w139,w165,w186,w240,w277,w289],[w47,w139,w186,w240,w277,w289],[w133,w139,w186,w218,w282,w289],[w133,w138,w139,w186,w218,w289],[w138,w139,w165,w186,w218,w289],[w47,w138,w139,w186,w218,w289]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n78_l5_22 : LevelN true n78_T 5 n78_d5_22 :=
  levelStep_fast (nl := 101) (nx := n78_x4) (hintWords 512 7 [0xbc286709]) n78_cfg n78_l4 n78_len4 rfl (by decide +kernel)
def n78_d5_23 : List (List Nat) := [[w8,w138,w139,w186,w218,w289],[w138,w139,w186,w218,w289,w312],[w11,w138,w139,w186,w218,w289],[w139,w186,w191,w218,w277,w289],[w116,w186,w201,w218,w277,w289],[w124,w139,w186,w218,w277,w289],[w116,w139,w186,w218,w277,w291],[w139,w186,w195,w218,w277,w289],[w116,w186,w205,w218,w277,w289],[w116,w139,w186,w264,w277,w289],[w79,w116,w139,w186,w277,w289],[w116,w139,w186,w218,w277,w307]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n78_l5_23 : LevelN true n78_T 5 n78_d5_23 :=
  levelStep_fast (nl := 101) (nx := n78_x4) (hintWords 512 7 [0x42927092b001230b,0x4c26438992816]) n78_cfg n78_l4 n78_len4 rfl (by decide +kernel)
def n78_d5_24 : List (List Nat) := [[w139,w186,w218,w237,w277,w289],[w116,w139,w186,w218,w277,w311],[w126,w139,w186,w218,w277,w289],[w116,w154,w186,w218,w277,w289],[w116,w139,w168,w218,w277,w289],[w116,w139,w186,w218,w277,w293],[w116,w139,w182,w218,w277,w289],[w139,w175,w201,w218,w277,w289],[w139,w186,w198,w201,w218,w289],[w23,w139,w186,w201,w218,w289],[w9,w139,w186,w218,w277,w289],[w175,w201,w218,w277,w289]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n78_l5_24 : LevelN true n78_T 5 n78_d5_24 :=
  levelStep_fast (nl := 101) (nx := n78_x4) (hintWords 512 7 [0x984c5f0b098c416,0xac974b0da161e,0x9c4e93498d46a00,0x87c3a1b0c]) n78_cfg n78_l4 n78_len4 rfl (by decide +kernel)
def n78_d5_25 : List (List Nat) := [[w186,w198,w201,w218,w277,w289],[w186,w198,w201,w218,w289],[w23,w186,w201,w218,w289],[w72,w186,w201,w218,w277,w289],[w186,w200,w201,w218,w277,w289],[w186,w201,w218,w277,w289,w309],[w9,w186,w201,w218,w277,w289],[w73,w186,w201,w218,w277,w289],[w186,w201,w218,w271,w277,w289],[w17,w186,w201,w218,w277,w289],[w119,w139,w186,w218,w277,w289],[w139,w175,w218,w277,w289,w304]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n78_l5_25 : LevelN true n78_T 5 n78_d5_25 :=
  levelStep_fast (nl := 101) (nx := n78_x4) (hintWords 512 7 [0x44620980092c4601,0x12e183e25c489693,0x12e2b141f44c9893,0x198984b49c5e2c97,0x9c464b1189c990d,0x264022300a4e3116,0x8c4f194989e1317,0x9b1189c371a]) n78_cfg n78_l4 n78_len4 rfl (by decide +kernel)
def n78_d5_26 : List (List Nat) := [[w139,w182,w218,w277,w289,w304],[w139,w163,w186,w218,w277,w289],[w139,w165,w175,w277,w289,w312],[w122,w139,w165,w186,w277,w289],[w97,w139,w186,w277,w289,w312],[w139,w165,w182,w277,w289,w312],[w139,w186,w218,w277,w284,w289],[w139,w165,w186,w277,w286,w289],[w139,w167,w186,w218,w277,w289],[w6,w139,w186,w218,w277,w289],[w47,w139,w186,w218,w277,w313],[w47,w54,w139,w186,w218,w277]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n78_l5_26 : LevelN true n78_T 5 n78_d5_26 :=
  levelStep_fast (nl := 101) (nx := n78_x4) (hintWords 512 7 [0x468ea3a0cc6e369b,0x1340075]) n78_cfg n78_l4 n78_len4 rfl (by decide +kernel)
def n78_d5_27 : List (List Nat) := [[w139,w150,w186,w218,w277,w289],[w47,w139,w186,w277,w291,w312],[w117,w139,w186,w218,w277,w289],[w139,w186,w218,w277,w291,w312],[w62,w139,w186,w218,w277,w291],[w139,w140,w186,w218,w277,w289],[w47,w186,w218,w259,w277,w289],[w47,w139,w186,w229,w277,w312],[w45,w47,w139,w186,w218,w289],[w139,w186,w218,w259,w277,w289],[w186,w218,w259,w277,w289],[w139,w172,w218,w229,w277,w289]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n78_l5_27 : LevelN true n78_T 5 n78_d5_27 :=
  levelStep_fast (nl := 101) (nx := n78_x4) (hintWords 256 8 [0x1a19a22d2d00261a]) n78_cfg n78_l4 n78_len4 rfl (by decide +kernel)
def n78_d5_28 : List (List Nat) := [[w139,w186,w218,w229,w277,w312],[w47,w139,w205,w218,w277,w289],[w47,w139,w218,w277,w289,w307],[w47,w139,w172,w277,w289,w312],[w11,w47,w139,w172,w277,w289],[w47,w139,w142,w218,w277,w289],[w8,w47,w139,w277,w289,w312],[w8,w11,w47,w139,w277,w289],[w47,w122,w139,w186,w277,w289],[w47,w139,w182,w277,w289,w312],[w47,w139,w143,w186,w277,w289],[w139,w186,w218,w277,w279,w289]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n78_l5_28 : LevelN true n78_T 5 n78_d5_28 :=
  levelStep_fast (nl := 101) (nx := n78_x4) (hintWords 512 7 [0xb446490db84462d,0x6e3b1c0c87c371c,0x6c32200d8d1c695,0x358e8ac1c]) n78_cfg n78_l4 n78_len4 rfl (by decide +kernel)
def n78_d5_29 : List (List Nat) := [[w47,w139,w186,w277,w286,w289],[w52,w139,w186,w218,w277,w289],[w139,w175,w205,w218,w277,w289],[w55,w139,w186,w218,w277,w289],[w10,w139,w186,w218,w277,w289],[w110,w139,w186,w218,w277,w289],[w139,w186,w215,w264,w277,w289],[w139,w186,w264,w277,w289,w312],[w11,w139,w186,w264,w277,w289],[w62,w139,w186,w264,w277,w289],[w139,w186,w218,w277,w289,w319],[w16,w139,w186,w218,w277,w289]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n78_l5_29 : LevelN true n78_T 5 n78_d5_29 :=
  levelStep_fast (nl := 101) (nx := n78_x4) (hintWords 512 7 [0x478009455aa14e19,0x9846a539c7ce61b,0x2b43a1a28ab558a5]) n78_cfg n78_l4 n78_len4 rfl (by decide +kernel)
def n78_d5_30 : List (List Nat) := [[w139,w186,w264,w269,w277,w289],[w110,w139,w186,w264,w277,w289],[w139,w186,w262,w264,w277,w289],[w139,w186,w264,w277,w289,w319],[w16,w139,w186,w264,w277,w289],[w31,w139,w186,w264,w277,w289],[w79,w139,w175,w277,w289],[w120,w139,w186,w218,w277,w289],[w139,w175,w218,w277,w289,w307],[w139,w175,w218,w277,w307],[w139,w186,w218,w277,w307,w312],[w62,w139,w186,w218,w277,w307]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n78_l5_30 : LevelN true n78_T 5 n78_d5_30 :=
  levelStep_fast (nl := 101) (nx := n78_x4) (hintWords 512 7 [0x4814a5157294a2a5,0x2c06caf1aa94a273,0x5960b0432190e87,0x2d1642390acc6cb2,0x11ad4471c]) n78_cfg n78_l4 n78_len4 rfl (by decide +kernel)
def n78_d5_31 : List (List Nat) := [[w66,w139,w186,w218,w277,w289],[w139,w162,w186,w218,w277,w289],[w162,w186,w218,w277,w289],[w139,w186,w218,w232,w277,w289],[w90,w139,w186,w218,w277,w312],[w139,w172,w218,w265,w277,w289],[w172,w186,w218,w252,w277,w289],[w139,w186,w218,w263,w277,w289],[w92,w139,w186,w218,w277,w289],[w139,w173,w186,w218,w277,w289],[w139,w186,w188,w218,w277,w289],[w56,w139,w186,w218,w277,w289]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n78_l5_31 : LevelN true n78_T 5 n78_d5_31 :=
  levelStep_fast (nl := 101) (nx := n78_x4) (hintWords 512 7 [0x47e42871a88c3a92,0x474a61d419cc721b,0x14c3473]) n78_cfg n78_l4 n78_len4 rfl (by decide +kernel)
def n78_d5_32 : List (List Nat) := [[w139,w142,w175,w218,w277,w289],[w8,w139,w218,w265,w277,w289],[w111,w139,w186,w218,w277,w289],[w139,w182,w218,w265,w277,w289],[w139,w186,w218,w261,w277,w289],[w139,w175,w186,w218,w277,w311],[w139,w186,w189,w218,w277,w289],[w139,w175,w186,w218,w277,w293],[w8,w136,w139,w186,w218,w289],[w43,w139,w186,w218,w277,w289],[w136,w139,w142,w186,w218,w289],[w19,w139,w142,w186,w218,w289]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n78_l5_32 : LevelN true n78_T 5 n78_d5_32 :=
  levelStep_fast (nl := 101) (nx := n78_x4) (hintWords 256 8 [0x363819621e193536,0xbebd]) n78_cfg n78_l4 n78_len4 rfl (by decide +kernel)
def n78_d5_33 : List (List Nat) := [[w106,w139,w186,w218,w277,w289],[w139,w186,w220,w277,w289,w312],[w11,w139,w186,w220,w277,w289],[w139,w186,w212,w218,w277,w289],[w8,w139,w186,w218,w277,w311],[w8,w70,w139,w186,w218,w277],[w59,w139,w186,w218,w277,w289],[w8,w139,w186,w218,w277,w293],[w8,w139,w186,w218,w224,w277],[w8,w186,w218,w252,w277,w289],[w8,w60,w139,w186,w218,w289],[w8,w139,w186,w277,w286,w289]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n78_l5_33 : LevelN true n78_T 5 n78_d5_33 :=
  levelStep_fast (nl := 101) (nx := n78_x4) (hintWords 128 9 [0x197067200]) n78_cfg n78_l4 n78_len4 rfl (by decide +kernel)
def n78_d5_34 : List (List Nat) := [[w8,w25,w139,w186,w277,w289],[w14,w139,w186,w218,w277,w289],[w139,w153,w186,w218,w277,w289],[w139,w186,w218,w277,w289,w292],[w121,w139,w186,w218,w277,w289],[w139,w181,w218,w277,w289,w311],[w139,w181,w218,w277,w289],[w87,w139,w218,w277,w289,w311],[w139,w186,w218,w277,w311,w317],[w121,w139,w186,w218,w277,w311],[w139,w181,w186,w218,w277,w311],[w139,w181,w218,w277,w311]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n78_l5_34 : LevelN true n78_T 5 n78_d5_34 :=
  levelStep_fast (nl := 101) (nx := n78_x4) (hintWords 512 7 [0x786c19310580e00,0x2d6441e0f0796a35,0x783cb55aad43e26]) n78_cfg n78_l4 n78_len4 rfl (by decide +kernel)
def n78_d5_35 : List (List Nat) := [[w1,w139,w186,w218,w277,w311],[w87,w139,w218,w277,w311],[w139,w157,w186,w218,w277,w289],[w70,w139,w157,w186,w218,w277],[w70,w139,w164,w186,w218,w277],[w7,w139,w186,w218,w277,w289],[w139,w186,w203,w218,w277,w289],[w139,w186,w218,w277,w289,w305],[w139,w168,w203,w218,w277,w289],[w139,w168,w218,w277,w289,w305],[w93,w139,w168,w218,w277,w289],[w139,w168,w218,w277,w289,w312]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n78_l5_35 : LevelN true n78_T 5 n78_d5_35 :=
  levelStep_fast (nl := 101) (nx := n78_x4) (hintWords 512 7 [0x17cc81e5aad56a1e,0x780e973b8004619,0x91a49489f]) n78_cfg n78_l4 n78_len4 rfl (by decide +kernel)
def n78_d5_36 : List (List Nat) := [[w62,w139,w168,w218,w277,w289],[w118,w139,w186,w218,w277,w289],[w139,w186,w218,w277,w293,w312],[w62,w139,w186,w218,w277,w293],[w139,w186,w218,w256,w277,w289],[w186,w218,w256,w277,w289],[w139,w186,w218,w224,w277,w312],[w58,w139,w182,w218,w277,w289],[w169,w186,w218,w252,w277,w289],[w33,w186,w218,w252,w277,w289],[w186,w218,w244,w252,w277,w289],[w37,w186,w218,w252,w277,w289]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n78_l5_36 : LevelN true n78_T 5 n78_d5_36 :=
  levelStep_fast (nl := 101) (nx := n78_x4) (hintWords 512 7 [0x2490f25004918816,0x443611930a64b24,32]) n78_cfg n78_l4 n78_len4 rfl (by decide +kernel)
def n78_d5_37 : List (List Nat) := [[w17,w186,w218,w252,w277,w289],[w139,w152,w186,w218,w277,w289],[w51,w139,w186,w277,w289,w312],[w51,w139,w152,w218,w277,w289],[w51,w139,w218,w227,w277,w289],[w51,w139,w277,w289,w312],[w17,w51,w139,w218,w277,w289],[w122,w139,w186,w215,w277,w289],[w139,w182,w215,w277,w289,w312],[w88,w139,w215,w277,w289,w312],[w68,w139,w186,w277,w289,w312],[w68,w139,w186,w277,w289]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n78_l5_37 : LevelN true n78_T 5 n78_d5_37 :=
  levelStep_fast (nl := 101) (nx := n78_x4) (hintWords 512 7 [0x2714f27738684c47,0x6c372a754a65020,0x4ae512c94cae512a,0x4ba5b2c]) n78_cfg n78_l4 n78_len4 rfl (by decide +kernel)
def n78_d5_38 : List (List Nat) := [[w139,w182,w218,w277,w289,w318],[w88,w139,w218,w277,w289,w318],[w139,w185,w218,w277,w289,w312],[w139,w186,w218,w276,w289,w312],[w122,w139,w182,w218,w277,w289],[w88,w122,w139,w218,w277,w289],[w62,w122,w139,w186,w277,w289],[w139,w186,w209,w218,w277,w289],[w46,w139,w182,w277,w289,w312],[w62,w139,w182,w277,w289,w312],[w62,w139,w182,w218,w277,w289],[w139,w182,w218,w275,w277,w289]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n78_l5_38 : LevelN true n78_T 5 n78_d5_38 :=
  levelStep_fast (nl := 101) (nx := n78_x4) (hintWords 512 7 [0x31a604d7787a5e1d,0x684c4d984bc3a4d,0x3c1e0f0789a1c]) n78_cfg n78_l4 n78_len4 rfl (by decide +kernel)
def n78_d5_39 : List (List Nat) := [[w2,w139,w182,w218,w277,w289],[w139,w182,w209,w218,w277,w289],[w83,w139,w182,w218,w277,w289],[w139,w182,w218,w271,w277,w289],[w17,w139,w182,w218,w277,w289],[w62,w88,w139,w277,w289,w312],[w88,w139,w218,w275,w277,w289],[w2,w88,w139,w218,w277,w289],[w139,w166,w186,w277,w289,w312],[w22,w139,w218,w277,w289,w312],[w139,w186,w222,w277,w289,w312],[w141,w186,w218,w277,w289,w312]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n78_l5_39 : LevelN true n78_T 5 n78_d5_39 :=
  levelStep_fast (nl := 101) (nx := n78_x4) (hintWords 512 7 [0x4cc3d32923189b31,0x783c350f31c381c,0x4d03cb5432b03a1e,0x4c400ad5c31d5a1d,0x134]) n78_cfg n78_l4 n78_len4 rfl (by decide +kernel)
def n78_d5_40 : List (List Nat) := [[w139,w183,w218,w277,w289,w312],[w137,w139,w143,w186,w218,w289],[w20,w139,w143,w186,w218,w289],[w62,w139,w143,w186,w277,w289],[w139,w186,w208,w218,w277,w289],[w11,w139,w166,w186,w277,w289],[w11,w22,w139,w218,w277,w289],[w11,w139,w186,w277,w286,w289],[w11,w139,w186,w222,w277,w289],[w139,w186,w202,w218,w277,w289],[w61,w139,w186,w218,w277,w289],[w139,w145,w186,w218,w277,w289]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n78_l5_40 : LevelN true n78_T 5 n78_d5_40 :=
  levelStep_fast (nl := 101) (nx := n78_x4) (hintWords 256 8 [0xcd1a2660c45c1d4d,0x7be]) n78_cfg n78_l4 n78_len4 rfl (by decide +kernel)
def n78_d5_41 : List (List Nat) := [[w139,w186,w218,w223,w277,w289],[w22,w139,w145,w218,w277,w289],[w22,w139,w218,w223,w277,w289],[w22,w139,w214,w218,w277,w289],[w115,w139,w186,w218,w277,w289],[w139,w186,w277,w286,w288,w289],[w115,w139,w186,w277,w286,w289],[w139,w174,w186,w277,w286,w289],[w18,w139,w186,w277,w286,w289],[w44,w139,w186,w218,w277,w289],[w139,w186,w207,w218,w277,w289],[w139,w186,w218,w266,w277,w289]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n78_l5_41 : LevelN true n78_T 5 n78_d5_41 :=
  levelStep_fast (nl := 101) (nx := n78_x4) (hintWords 256 8 [0x1e075f1f2675cc]) n78_cfg n78_l4 n78_len4 rfl (by decide +kernel)
def n78_d5_42 : List (List Nat) := [[w107,w139,w186,w218,w277,w289]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n78_l5_42 : LevelN true n78_T 5 n78_d5_42 :=
  levelStep_fast (nl := 101) (nx := n78_x4) (hintWords 2 64 []) n78_cfg n78_l4 n78_len4 rfl (by decide +kernel)
def n78_d5 : List (List Nat) := (((((n78_d5_0 ++ n78_d5_1) ++ (n78_d5_2 ++ (n78_d5_3 ++ n78_d5_4))) ++ ((n78_d5_5 ++ n78_d5_6) ++ (n78_d5_7 ++ (n78_d5_8 ++ n78_d5_9)))) ++ (((n78_d5_10 ++ n78_d5_11) ++ (n78_d5_12 ++ (n78_d5_13 ++ n78_d5_14))) ++ ((n78_d5_15 ++ (n78_d5_16 ++ n78_d5_17)) ++ (n78_d5_18 ++ (n78_d5_19 ++ n78_d5_20))))) ++ ((((n78_d5_21 ++ n78_d5_22) ++ (n78_d5_23 ++ (n78_d5_24 ++ n78_d5_25))) ++ ((n78_d5_26 ++ (n78_d5_27 ++ n78_d5_28)) ++ (n78_d5_29 ++ (n78_d5_30 ++ n78_d5_31)))) ++ (((n78_d5_32 ++ n78_d5_33) ++ (n78_d5_34 ++ (n78_d5_35 ++ n78_d5_36))) ++ ((n78_d5_37 ++ (n78_d5_38 ++ n78_d5_39)) ++ (n78_d5_40 ++ (n78_d5_41 ++ n78_d5_42))))))
theorem n78_l5 : LevelN true n78_T 5 n78_d5 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append n78_l5_0 n78_l5_1) (LevelN_append n78_l5_2 (LevelN_append n78_l5_3 n78_l5_4))) (LevelN_append (LevelN_append n78_l5_5 n78_l5_6) (LevelN_append n78_l5_7 (LevelN_append n78_l5_8 n78_l5_9)))) (LevelN_append (LevelN_append (LevelN_append n78_l5_10 n78_l5_11) (LevelN_append n78_l5_12 (LevelN_append n78_l5_13 n78_l5_14))) (LevelN_append (LevelN_append n78_l5_15 (LevelN_append n78_l5_16 n78_l5_17)) (LevelN_append n78_l5_18 (LevelN_append n78_l5_19 n78_l5_20))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append n78_l5_21 n78_l5_22) (LevelN_append n78_l5_23 (LevelN_append n78_l5_24 n78_l5_25))) (LevelN_append (LevelN_append n78_l5_26 (LevelN_append n78_l5_27 n78_l5_28)) (LevelN_append n78_l5_29 (LevelN_append n78_l5_30 n78_l5_31)))) (LevelN_append (LevelN_append (LevelN_append n78_l5_32 n78_l5_33) (LevelN_append n78_l5_34 (LevelN_append n78_l5_35 n78_l5_36))) (LevelN_append (LevelN_append n78_l5_37 (LevelN_append n78_l5_38 n78_l5_39)) (LevelN_append n78_l5_40 (LevelN_append n78_l5_41 n78_l5_42))))))
def n78_x5 := toC16 n78_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n78_len5 : 505 = n78_d5.length := by decide +kernel
def n78_d6_0 : List (List Nat) := [[w139,w186,w218,w277,w289,w312],[w62,w139,w186,w218,w277,w289],[w99,w139,w186,w218,w236,w277,w289],[w139,w186,w218,w236,w277,w289],[w32,w139,w186,w218,w277,w289],[w99,w139,w158,w186,w218,w277,w289],[w99,w139,w159,w186,w218,w277,w289],[w98,w139,w186,w218,w277,w289],[w99,w139,w186,w218,w277,w289,w295],[w139,w186,w218,w277,w289,w295],[w3,w139,w186,w218,w277,w289],[w99,w139,w160,w186,w218,w277,w289]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n78_l6_0 : LevelN true n78_T 6 n78_d6_0 :=
  levelStep_fast (nl := 505) (nx := n78_x5) (hintWords 256 8 [0xd01c1c1c12001200,0x1f1f191c191c19d1,0x1f1f2014201b1b1b,0x14001b131a1f1a1f,0x1220211919210014,0x1414111b221a1a22,0x232422221b1b201b,0x202240002230423,0x2402d20200020002,0x2523030400020024,0xd4d320261a1a2625,0x2602230123032320,0x232626231a1a1a23,0x203d603272023d5,0x2a2606230002231b,0x2309232ad8d70006,0x1a23261b23d91b0b,0x200c232626231a1a,0x19da0c23232b2b09,0xa000a0a0c002300,0xdc2c2e2cdb2c0a00,0xc000a000a002c2c,0x261a26dd1bd31b2c,0x1b09230b23230b1a,0x23261a1a261b23de,0x302f23302f232f0a,0xdf001923230a30,0x230c]) n78_cfg n78_l5 n78_len5 rfl (by decide +kernel)
def n78_d6_1 : List (List Nat) := [[w139,w160,w186,w218,w277,w289],[w99,w186,w218,w277,w289,w300],[w47,w99,w139,w218,w277,w289],[w99,w139,w175,w218,w277,w289],[w99,w139,w186,w211,w218,w277,w289],[w58,w99,w139,w186,w218,w277,w289],[w99,w139,w186,w215,w218,w277,w289],[w99,w139,w186,w218,w277,w289,w312],[w11,w99,w139,w186,w218,w277,w289],[w62,w99,w139,w186,w218,w277,w289],[w99,w139,w186,w218,w271,w277,w289],[w17,w99,w139,w186,w218,w277,w289]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n78_l6_1 : LevelN true n78_T 6 n78_d6_1 :=
  levelStep_fast (nl := 505) (nx := n78_x5) (hintWords 256 8 [0xc0c0c0019310c00,0x1b000c0a000c0c20,0x23261a1a261b20e0,0x28d6d20000313109,0x19192020dfda2028,0x2fe2322fe12f192f,0x32322f1919e3,0x323001b00000003,0x19e4232a2a021900,0xdb34341b23231b03,0x19e6e503e1030323,0x3535002300090009,0x23002323dc233636,0x2a2a23e709e20900,0x1b23e81b37370c19,0xeb26eae92319261a,0xed1b231900ec2326,0xef2a231900ee1b23,0x1b1923e5f023d323,0xf223e62319231bf1,0xf426192300f32320,0xf7f6231900f52623,0x261a23192326f826,42]) n78_cfg n78_l5 n78_len5 rfl (by decide +kernel)
def n78_d6_2 : List (List Nat) := [[w112,w186,w218,w253,w277,w289],[w186,w218,w253,w277,w289,w300],[w139,w165,w186,w253,w277,w289],[w47,w139,w186,w218,w253,w277,w289],[w47,w139,w186,w253,w277,w289],[w139,w170,w186,w218,w253,w277,w289],[w139,w170,w186,w218,w277,w289],[w32,w139,w186,w218,w253,w277,w289],[w139,w172,w186,w218,w253,w277,w289],[w139,w175,w186,w218,w253,w277,w289],[w8,w139,w186,w218,w253,w277,w289],[w58,w139,w186,w218,w253,w277,w289]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n78_l6_2 : LevelN true n78_T 6 n78_d6_2 :=
  levelStep_fast (nl := 505) (nx := n78_x5) (hintWords 512 7 [0x6c363b1d86c4e27,0x3e400000d0f0341a,0xf07800003edf43b,0x3f8343c0d0edfafc,0x9c4ed68140600ff,0x6e09031e8f40000,0x426102883c183705,0x4303620858821428,0xec763d1e880361b,0x200138000000,0x401f4010d8040227,0xf078041200c3601,0x43884270c8661a1b,0x2271288c421e27,0x6c36270000c0400,0x45400448a0644627,0xc32000086c0003,0xe2f161e0f00000,0xc36030180c4e27,0x9c32198c00e02fb,0x476391b8d09c4f19,0x100001138004f1e,0x401208f88c4f18,0x9c0201008004e27,0x4062300c080201,0x98341a130100000,0x9c46271008e4223,0xf004028989c464e,0x24b249189c4722,0x4a04d271306e4c05,0x6c4e00948684d19,0x8e1d2b11ca84716,0x25d2d101565819,0x46a62239808c372f,0x9c01359a4ccb532,0x980010070001d36,26]) n78_cfg n78_l5 n78_len5 rfl (by decide +kernel)
def n78_d6_3 : List (List Nat) := [[w139,w186,w215,w253,w277,w289],[w139,w186,w218,w253,w277,w289,w312],[w62,w139,w186,w218,w253,w277,w289],[w62,w139,w186,w253,w277,w289],[w139,w186,w218,w245,w253,w277,w289],[w139,w186,w218,w245,w253,w289],[w139,w186,w218,w245,w289],[w26,w139,w186,w218,w253,w289],[w36,w139,w186,w218,w253,w277,w289],[w139,w186,w218,w249,w253,w277,w289],[w139,w186,w218,w249,w277,w289],[w139,w186,w218,w253,w277,w289,w318]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n78_l6_3 : LevelN true n78_T 6 n78_d6_3 :=
  levelStep_fast (nl := 505) (nx := n78_x5) (hintWords 512 7 [0x22000d8002246,0x6c23037e0443611,0x6c261b9c06e6e1b,0x4e4281b0d8f0783c,0x9e7d3d004f2773a,0x480141a007e7e14,0x502400005082800,0x5104022a186c3600,0x28d16000528a00,0x6c783c000002947,0x3f4281b0a0508a11,0x52e8f4aa4d202904,0x343600309869b4c,0x5381e3c1e03c003b,0x341a4b130f0794f,0xf81a3e068f81a0d,0x48c971f8dc3c1b07,0x522720d068f01a4b,0x54ea551a803c1e3c,0x341a0d06836ab54,0x341a0d068341a0d,0xf81a0d06c201a0d,0x12c4c4b1312e284b,0x341a0d25cc8972c,0x50c7d3f1f034783c,0xf04c26130984c26,0x1301a0d1e03c1e0f,0x1981e660783c1e0f,0x49099208e4401f09,0x55ead499d03c1e4c,0x381d5a13cd6b358,0x4614000d8f04c0d,0x82b756a904e9400,0x4422000d8802200,0x8c3223088444011,0x260008ccc4019,0x804c1a0d0984140,0x55ea61413d727a14,0x3caf052bb5b]) n78_cfg n78_l5 n78_len5 rfl (by decide +kernel)
def n78_d6_4 : List (List Nat) := [[w139,w186,w218,w277,w289,w318],[w15,w139,w186,w218,w253,w277,w289],[w15,w139,w186,w218,w277,w289],[w38,w139,w186,w218,w253,w277,w289],[w38,w139,w186,w218,w277,w289],[w139,w186,w218,w253,w271,w277,w289],[w17,w139,w186,w218,w253,w277,w289],[w131,w139,w186,w218,w277,w289],[w139,w186,w218,w277,w289,w296],[w139,w155,w186,w218,w277,w289],[w47,w105,w139,w186,w277,w289],[w105,w139,w172,w186,w218,w277,w289]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n78_l6_4 : LevelN true n78_T 6 n78_d6_4 :=
  levelStep_fast (nl := 505) (nx := n78_x5) (hintWords 512 7 [0x8e3b11af849fc12,0x66c41911866c360,0x18ec614a3cecc663,0x684c1a135904c63,0x3600ae84c3565,0x576b154a5c2c2211,0x6446000984c0166,0x984c4619,0x5744c1a0d098233c,0x47a241309bfc2612,0x512833c351aa692d,0x59c78120950a9b4c,0x8c2820b3082b355,0x804c121008c3219,0x804c2610068341a,0x2d065328504011,0x5b2d6260ddaad227,0x6eda3b000684c26,0x987817b789adc26,0x436000180c001a,0x6834260000c0400,0xc062011dc04626,0x6c466e3708cdc1b,0x480012000482412,0x8c3373b908ee21b,0x6c367038066e819,0x240009002ea1b,0x983426381c2ea14,0x5000140006c261a,0x46190c88c2814,0x98341a130002812,0x1c8e2710d86c221b,0x1bcde010d8000002,0x1b8321b0186eef76,0x1baf0030186ee219,0x644c1bbd06ef26e,0x2f01bbd8983423]) n78_cfg n78_l5 n78_len5 rfl (by decide +kernel)
def n78_d6_5 : List (List Nat) := [[w105,w139,w175,w186,w218,w277,w289],[w8,w105,w139,w186,w218,w277,w289],[w62,w105,w139,w186,w277,w289],[w105,w139,w186,w218,w271,w277,w289],[w17,w105,w139,w186,w218,w277,w289],[w130,w139,w186,w218,w277,w289],[w139,w186,w218,w239,w277,w289],[w139,w186,w218,w277,w289,w297],[w139,w146,w186,w218,w277,w289],[w112,w186,w218,w277,w289,w300],[w112,w139,w165,w186,w218,w277,w289],[w47,w112,w139,w186,w218,w277,w289]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n78_l6_5 : LevelN true n78_T 6 n78_d6_5 :=
  levelStep_fast (nl := 505) (nx := n78_x5) (hintWords 512 7 [0x6c32351186ef81b,0x5f83623be86c6b76,0x257fbc88c321b,0x44366f37e02ec00,0x6ce8740ddd4281b,0x6f0782370983781,0x61801850d89b081b,0x1c0e0037898341b,0x6c47870d8144c00,0x8f10230001c0c00,0x1f12070381c0e20,0x3846763b1e0ec23,0x3b140e00038000e,0x4032230c88cf279,0x38018cc59e8f426,0x3e4418ec6880000f,0x5800160b0582c16,0x64b2223c863c2c00,0x6572819c98644619,0xfc7ecb06f1a1b,0x6000260b8600016,0x8030180c000347f,0x6c46190c88c3018,0x30160006c4197,0x1fc4199cc0802a26,0x28c5624507f,0x683428100a05028,0xa10080cd3f83480,0x66c360000200341a,0x3e8019c118643626,0x3ec32341308f3a26]) n78_cfg n78_l5 n78_len5 rfl (by decide +kernel)
def n78_d6_6 : List (List Nat) := [[w112,w139,w175,w186,w218,w277,w289],[w8,w112,w139,w186,w218,w277,w289],[w112,w139,w186,w215,w218,w277,w289],[w112,w139,w186,w218,w277,w289,w312],[w11,w112,w139,w186,w218,w277,w289],[w62,w112,w139,w186,w218,w277,w289],[w116,w186,w218,w277,w289,w300],[w139,w165,w186,w218,w277,w289,w300],[w47,w139,w186,w218,w277,w289,w300],[w139,w172,w186,w218,w277,w289,w300],[w139,w175,w186,w218,w277,w289,w300],[w8,w139,w186,w218,w277,w289,w300]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n78_l6_6 : LevelN true n78_T 6 n78_d6_6 :=
  levelStep_fast (nl := 505) (nx := n78_x5) (hintWords 512 7 [0x63c32361189b3c26,0x9847a0130033e20,0x9b421bcc6404619,0x6b46767e003441b,0x6344d99ca06f1626,0x6ceda5003fb4826,0x6f1800d389837a6,0x65401a9130835026,0xa041abd5081fa20,0xd60a04020,0x6b4000042a140000,0x8f5e1bd706e0000,0x6c760d60006e2219,0x6602e1d988f6423,0x6d00a280006e3a23,0x6e44db8136df6db5,0x80001a132003223,0x1ba1186418e2,0x1911800160a]) n78_cfg n78_l5 n78_len5 rfl (by decide +kernel)
def n78_d6_7 : List (List Nat) := [[w139,w180,w186,w218,w277,w289,w300],[w139,w180,w186,w218,w277,w289],[w3,w139,w186,w218,w277,w289,w300],[w139,w186,w211,w218,w277,w289,w300],[w58,w139,w186,w218,w277,w289,w300],[w139,w186,w215,w218,w277,w289,w300],[w139,w186,w218,w277,w289,w300,w312],[w11,w139,w186,w218,w277,w289,w300],[w62,w139,w186,w218,w277,w289,w300],[w139,w186,w217,w218,w277,w289,w300],[w139,w186,w218,w277,w289,w300,w318],[w4,w139,w186,w218,w277,w289,w300]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n78_l6_7 : LevelN true n78_T 6 n78_d6_7 :=
  levelStep_fast (nl := 505) (nx := n78_x5) (hintWords 512 7 [0x462f0638c4000,0x2c4609048240009,0x6834260d88f761b,0xbc460c000001226,0x6e9148a118bc5e23,0x3401bc1788c140a,0x9b801bdf86f7dbd,0x70f85c1178a0001a,0x21880e289b8826,0x4ec29c7407185f03,0x728362fe4f20001b,0x1cb098002400,0x8001cc0d8002612,0x414010c0dd1e0811,0x73f901be70539a2f,0x4c2680e858f9c2f,0x1d10d84825cb]) n78_cfg n78_l5 n78_len5 rfl (by decide +kernel)
def n78_d6_8 : List (List Nat) := [[w65,w139,w186,w218,w277,w289,w300],[w65,w139,w186,w218,w277,w289],[w139,w186,w218,w271,w277,w289,w300],[w17,w139,w186,w218,w277,w289,w300],[w139,w186,w218,w273,w277,w289,w300],[w5,w139,w186,w218,w277,w289,w300],[w116,w129,w139,w186,w218,w277,w289],[w129,w139,w186,w218,w277,w289],[w116,w139,w186,w218,w240,w277,w289],[w139,w186,w218,w240,w277,w289],[w116,w133,w139,w186,w218,w277,w289],[w116,w139,w186,w218,w282,w289]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n78_l6_8 : LevelN true n78_T 6 n78_d6_8 :=
  levelStep_fast (nl := 505) (nx := n78_x5) (hintWords 512 7 [0x3a363830444000,0x8c3219118002814,0x504c1a0d0982563,0x66828140a0440000,0xbc500045a2f99ca,0x3aa180c753a7d2,0x982e000b8580016,0x75fac2f140a0001a,0x9900800c06001d8,0x2900260b8582dd5,0x2c01daeca3047aa,0x8fb61b0488c000b,0x2800260d0684c1b,0x23017aa0582c000b,0x2351a8c11a351823,0x4bbbdc0988041ab,0x4b5612000480012,0x5032230c88fbfde,0x684c20102391c20,0x2380013090004c1a,0x83c3e01006c248e,0x77041d9482404016,0x582c174785fc020,0x2c160b0584016]) n78_cfg n78_l5 n78_len5 rfl (by decide +kernel)
def n78_d6_9 : List (List Nat) := [[w116,w138,w139,w186,w218,w277,w289],[w116,w138,w139,w186,w218,w289],[w138,w139,w186,w218,w289],[w116,w139,w165,w186,w218,w277,w289],[w47,w116,w139,w186,w218,w277,w289],[w116,w139,w172,w186,w218,w277,w289],[w8,w116,w139,w186,w218,w277,w289],[w116,w139,w186,w211,w218,w277,w289],[w58,w116,w139,w186,w218,w277,w289],[w116,w139,w186,w218,w277,w289,w312],[w11,w116,w139,w186,w218,w277,w289],[w17,w116,w139,w186,w218,w277,w289]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n78_l6_9 : LevelN true n78_T 6 n78_d6_9 :=
  levelStep_fast (nl := 505) (nx := n78_x5) (hintWords 512 7 [0x2c8f478985016,0x5c4016478591e8f,0x77441da48a4441ac,0x5c2e8f0b85fc220,0x5c2e170b85c2e20,0x984c26132452226,0x5c2e1747a3c2e26,0x5c2e170b85c2e17,0x5c2e17d605c2e17,0x791222048f8d23e2,0x79c3620f37944091,0x7a3c4920df783620,0x83d42011fa44600,0x9bc6440df7c4619,0x3d8260d09841eb,0x168148f107bfdded,0x98341b107c037e4,0x7cc4026f909841f1,0x983420fafd11800,0x4919f609f943e8f,0x2e1a0b05bcc95]) n78_cfg n78_l5 n78_len5 rfl (by decide +kernel)
def n78_d6_10 : List (List Nat) := [[w139,w186,w201,w218,w277,w289],[w186,w201,w218,w277,w289],[w139,w186,w218,w277,w289,w304],[w95,w139,w186,w218,w277,w289],[w139,w165,w175,w218,w277,w289],[w139,w165,w186,w277,w289,w312],[w139,w165,w186,w218,w271,w277,w289],[w17,w139,w165,w186,w218,w277,w289],[w47,w139,w151,w186,w218,w277,w289],[w139,w151,w186,w218,w277,w289],[w47,w139,w186,w218,w228,w277,w289],[w46,w139,w186,w218,w277,w289]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n78_l6_10 : LevelN true n78_T 6 n78_d6_10 :=
  levelStep_fast (nl := 505) (nx := n78_x5) (hintWords 1024 6 [0x6c0109c0109c01,0x24c0106c0109c01,0x7a0016b40167001,0x6c270000300001,0x109df724c27,0x6826099f801000,0x6b8200981a069f9,0x42709c27081fa,0x9c1b09c2709c27,0x9c9309c2709c27,0x9c2709c277ec27,0x7f5fc09c0109c27,0x806007fdfe24c93,0x6c9324c1b80e02,0x24e0406c1b06c1b,0x818006b80024e05,0x81c1c2681c06c1c,0x28d18201c0701c,0x641b06c1c0301c,0x989a2681406412,0x1b26c1a0981a,0x300a0840008209,0x84140482006421,0x981a0682606419,0x842106d0d2701b,0x2749d06c1b0801b,0x438350d5fb0d5f7,0xd435344230d435,0x81c350d83506419,0xd4350d4230d435,0xd60a0641924892,0x82d1106c1b2789e,0x801b07c1f0701b,0x720a27c1c83021,0x27c19070190660d,0x6c158101b26c9f,0x83c230642606e0e,0x641b09a1006c1b,0xc260681781423,0x6c034542300023,0x1b80308c0300c19,0x4000000300d13,0x68260000300800,0x82116c8200981a,0xd01906c4409886,0x238500084e12,0x68260702308423,0x8c21270230981a,0x8423084355d916,0x280a00802008c21]) n78_cfg n78_l5 n78_len5 rfl (by decide +kernel)
def n78_d6_11 : List (List Nat) := [[w47,w139,w186,w218,w277,w289,w291],[w139,w186,w218,w277,w289,w291],[w0,w139,w186,w218,w277,w289],[w47,w139,w186,w218,w229,w277,w289],[w139,w186,w218,w229,w277,w289],[w47,w139,w172,w218,w277,w289],[w8,w47,w139,w218,w277,w289],[w47,w58,w139,w186,w218,w277,w289],[w47,w139,w186,w218,w277,w289,w312],[w47,w139,w186,w277,w289,w312],[w11,w47,w139,w186,w277,w289],[w47,w62,w139,w186,w218,w277,w289]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n78_l6_11 : LevelN true n78_T 6 n78_d6_11 :=
  levelStep_fast (nl := 505) (nx := n78_x5) (hintWords 1024 6 [0x6c1908c9c08c23,0x1ea6c09b06615,0x26c9b26e16001b2,0x461885c0c26c0a,0x981a0981904c19,0x8e19000230701a,0x84233441c08c00,0x26c230981a06826,0x8c2326c2d284a1,0x642306c1900e1a,0x3909c8704486c9b,0x87820874005dd17,0x81b10800008000,0x2709c0289c2702d,0x2709c87c0c06c20,0x27019044202709c,0x82200642004c19,0x681a0802608020,0x8423098260801a,0x641b0681a06844,0x8c340681a11019,0x12578464348861f,0x6c1b0d03406c49,0x892230d22206419,0x6c1b06c230d044,0x8c2306c2389423,0x6419064340d01b,0x8c2308c5a16819,0x28e278997946820,0x681929419290a3,0x862085c2306426,0x8c1c06c1907019,0x7c1f0701b06c19,0x64200821b85420,0x474e50701907019,0x8a6260701c88e28,0x26ca62981c06419,0x6c1b8a89c06c1b,0x6c1c06c1926c19,0x26c20080952549b,0x862726c9b890e6,0x64208601907019,0x7023]) n78_cfg n78_l5 n78_len5 rfl (by decide +kernel)
def n78_d6_12 : List (List Nat) := [[w47,w139,w186,w218,w271,w277,w289],[w17,w47,w139,w186,w218,w277,w289],[w139,w186,w205,w218,w277,w289],[w139,w186,w218,w264,w277,w289],[w139,w186,w264,w277,w289],[w79,w139,w186,w277,w289],[w139,w186,w218,w277,w289,w307],[w90,w139,w186,w218,w277,w289],[w139,w172,w175,w218,w277,w289],[w139,w172,w186,w215,w218,w277,w289],[w139,w172,w186,w218,w277,w289,w312],[w11,w139,w172,w186,w218,w277,w289]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n78_l6_12 : LevelN true n78_T 6 n78_d6_12 :=
  levelStep_fast (nl := 505) (nx := n78_x5) (hintWords 1024 6 [0x8c19098238ac26,0x8c268b42606e2c,0x14340682606434,0x140549426014a9,0x15ec014aa01405,0x2a6212a40001c00,0x8bd2706ca98b8aa,0x1400014050141b,0x82306e02002000,0x49c005ec7349873,0x294a5294a58c400,0x98a4010a5008a5,0x8ce321445129451,0x640f038198d634,0x9851082378d820,0x8e0732947329473,0x14473144738e473,0x294a57b4736d073,0x294a5294a5294a5,0x294a5294a5294a5,0x8f63c8ee3a29451,0x6c531445114451,0x218862188614c1b,0x2188621c8621c86,0x2185306c1b06c1b,0x14c8714c5321853,0x7b8536d45321c53,0x218872188621886,0x21886218868f886,0x2208821c8721c87,0x8fc006e0007bdb6,0x900b1288b1888b1,0x68a22c4b12c641,0x90e422c40c2c40a,0x288a29101b8d81b,0x98b20601905819,0x802091a4508000,0x2d80c028b600000,0x2dc1906c2091c1b,0x9819064b606016,0x920b62d8206dcb8,0x8b8262dcb72dc20,0x6855068b92e436,0xd4360d83506836,0x906400d8190663e,0x685508e490d836,0x15419064360681a,0x6c05928550d855,0x641b8c81b09a4b,0x9081b8cc2606823,0x88e4c09a3609a48,0x981b9341b06423,0x22406e3408c19]) n78_cfg n78_l5 n78_len5 rfl (by decide +kernel)
def n78_d6_13 : List (List Nat) := [[w62,w139,w172,w186,w218,w277,w289],[w139,w175,w186,w206,w218,w277,w289],[w139,w186,w206,w218,w277,w289],[w8,w139,w175,w218,w277,w289],[w139,w175,w186,w218,w265,w277,w289],[w139,w186,w218,w265,w277,w289],[w78,w139,w175,w186,w218,w277,w289],[w84,w139,w175,w186,w218,w277,w289],[w139,w175,w186,w211,w218,w277,w289],[w58,w139,w175,w186,w218,w277,w289],[w139,w175,w186,w218,w277,w289,w312],[w11,w139,w175,w186,w218,w277,w289]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n78_l6_13 : LevelN true n78_T 6 n78_d6_13 :=
  levelStep_fast (nl := 505) (nx := n78_x5) (hintWords 1024 6 [0x64230982093826,0x824306e350981a,0x8c090002308c09,0x252908c090bc09,0x90800967c09,0x6e4f4a81b0000b,0x90981a06826,0x8e502e8ba03000,0xd8350d4000240b,0x168239441906436,0x944bb2ec190645a,0x642308c9b08c23,0x948004a80039c1c,0x94c1c0701c0d41c,0x9241c0101c008d1,0x2f023086510701c,0x681a09820080bc,0x2f01904c1206426,0x8c1b06435070bc,0x64b1064362c435,0x9501b1543615426,0x82550643506c23,0x8c1908c2695826,0x801b0981a08257,0xd41c064238289b,0xd42006c19]) n78_cfg n78_l5 n78_len5 rfl (by decide +kernel)
def n78_d6_14 : List (List Nat) := [[w17,w139,w175,w186,w218,w277,w289],[w8,w139,w142,w186,w218,w277,w289],[w139,w142,w186,w218,w277,w289],[w8,w139,w186,w218,w220,w277,w289],[w139,w186,w218,w220,w277,w289],[w8,w139,w186,w216,w218,w277,w289],[w8,w139,w186,w218,w272,w277,w289],[w8,w139,w186,w211,w218,w277,w289],[w8,w58,w139,w186,w218,w277,w289],[w8,w139,w186,w215,w218,w277,w289],[w8,w139,w186,w218,w277,w289,w312],[w8,w11,w139,w186,w218,w277,w289]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n78_l6_14 : LevelN true n78_T 6 n78_d6_14 :=
  levelStep_fast (nl := 505) (nx := n78_x5) (hintWords 1024 6 [0x68262c4190d8b1,0x9400008c0b15436,0x2300b08c0b16a58,0x2dba02c5702d2e,0x4c01b024000000b,0x682609a5a06e59,0x28000981a06a5b,0x15c8c8948c0000b,0x8c2315c5723250,0x5f92f08c1908c9c,0x8421970004c000,0x8c1c0102100821,0x682697a5d16058,0x5019064110981a,0x8c1b0843516058,0x98b60d82308c19,0x2d8191685a0645a,0x641b08e5f06c5a,0x8e6209a6198023,0x866498c2306426,0x9985a08c1902e65,0x641c0649b06e5d,0x701926c1908e26,0x89c230641b97819]) n78_cfg n78_l5 n78_len5 rfl (by decide +kernel)
def n78_d6_15 : List (List Nat) := [[w8,w62,w139,w186,w218,w277,w289],[w8,w139,w186,w218,w271,w277,w289],[w8,w17,w139,w186,w218,w277,w289],[w139,w186,w218,w247,w277,w289],[w53,w139,w186,w218,w277,w289],[w139,w186,w218,w277,w289,w311],[w139,w186,w218,w277,w311],[w70,w139,w186,w218,w277,w289],[w70,w139,w186,w218,w277],[w139,w154,w186,w218,w277,w289],[w139,w168,w186,w218,w277,w289],[w139,w168,w218,w277,w289]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n78_l6_15 : LevelN true n78_T 6 n78_d6_15 :=
  levelStep_fast (nl := 505) (nx := n78_x5) (hintWords 1024 6 [0x168192d81908c9c,0x2c4192c8b69a267,0x2c4230642606819,0x341b0340d1405a,0x6f03c0340d0341b,0x341908c1908c0d,0x343c0f00003c00,0x4000034000340d,0x9a800082696fc20,0x8862fc1b00023,0x2fc07018a42fc03,0x8cbf080239ac23,0x2fc442fc1b300c0,0x6f4621886208cbf,0x9b0006fc007c462,0x9b4232d6602d655,0x666f064230666e,0x7c1b06c1f07c1f,0x501a0481a06c1b,0x581f07c1f07c1f,0x2d46206c950601f,0x6c6206c623a462,0x9c06207c6207c62,0x2d41b2d41b9c462,0x9ce722d41f2d41f,0x7c1f9d4b59d0b5,0x6c1f07c1f07c1f,0x9d80007c1f07c1f,0x8c190642300020,0x5822068140481a,0x6f8643041b08818,0x30a613082008064,0x88220881b06c1b,0x190209dc6408822,0x6c229e0c230820,0x88220882208822,0x6c643a86430864,0x88640886406c64,0x308223081b3081b,0x88220882230822,0x41353b01009810,0x64237cc101bc10,0x100380008c19,0x710200340000010,0x9e8001bc6f08279,0x8c772907708c00,0x10a52900129026,0x9ec2329007018bf,0x290232909208023,0x290232909229092,0x9f0770989229023,0x30c774d87708c77,0x704772487724877,0x29092248927d077,0x9f4232489229092,0x24892248929f823,0x24892a00c39fcc3,0x24892]) n78_cfg n78_l5 n78_len5 rfl (by decide +kernel)
def n78_d6_16 : List (List Nat) := [[w139,w186,w218,w277,w289,w293],[w139,w186,w218,w224,w277,w289],[w58,w139,w186,w218,w277,w289,w312],[w58,w62,w139,w186,w218,w277,w289],[w139,w186,w218,w252,w277,w289],[w186,w218,w252,w277,w289],[w51,w139,w186,w218,w277,w289],[w51,w139,w218,w277,w289],[w60,w139,w186,w218,w289],[w139,w186,w215,w277,w289,w312],[w17,w139,w186,w215,w218,w277,w289],[w139,w186,w218,w277,w289,w312,w318]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n78_l6_16 : LevelN true n78_T 6 n78_d6_16 :=
  levelStep_fast (nl := 505) (nx := n78_x5) (hintWords 1024 6 [0xa0400710007d5c2,0x64230642398e57,0x6811a0e8225495,0x58952549506813,0xa10000981f06095,0x800008000a1420,0x642306423081c3,0x68130681199020,0x6016304c108286,0x304220981b30426,0x7e7f07026304c1,0x681f06822a1a82,0x881a0981f29287,0xa0e800841a07c1a,0x44290442606820,0x441b0441b044ee,0x45a2044400441b,0x8c1908c200450c,0x980004c0004419,0x44260681a,0xa202906c2906c14,0x1002992829a2429,0x6c299942908029,0x1004006c1106c1b,0xa281b06c1b06c1b,0x450c0828b10040,0x40a304008020,0x26c9c06c0008e8d,0x681a0989c00c02,0x11c9c02c0a08426,0x6c1b4dc2311c9c,0x29c9c08c9c06c9c,0xa389c08c9c08c9c,0x6c4708e8f11c1b,0x29ca708c1b06c9c,0x11c2008c9c08e90,0x11c1b06c474e01b,0x11dc611da311ca7,0x6c1b29ca706c20,0x801b06c1ba441b,0x9826314a7a48a7,0x6c262a0a8098c5,0x98c10981b06cc1,0x314ef314a831426,0x315c73141b3141b,0x80a806ca806c20,0x6c1b06ca8998a8,0x6e934ec1b06c1b,0xa5694a441ba381b,0x801b06c1f07c1b,0x881b06e97a581b,0x981aa48b205e8c,0x729aa669857c12,0x14107e9b72947]) n78_cfg n78_l5 n78_len5 rfl (by decide +kernel)
def n78_d6_17 : List (List Nat) := [[w122,w139,w186,w218,w277,w289,w312],[w122,w139,w186,w218,w277,w289],[w139,w182,w186,w218,w277,w289,w312],[w139,w182,w186,w218,w277,w289],[w139,w182,w218,w277,w289,w312],[w139,w182,w218,w277,w289],[w0,w139,w186,w218,w277,w289,w312],[w88,w139,w218,w277,w289,w312],[w62,w139,w186,w218,w277,w289,w312],[w62,w139,w186,w277,w289,w312],[w139,w186,w218,w271,w277,w289,w312],[w17,w139,w186,w218,w277,w289,w312]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n78_l6_17 : LevelN true n78_T 6 n78_d6_17 :=
  levelStep_fast (nl := 505) (nx := n78_x5) (hintWords 1024 6 [0xa7a9da701257c00,0x8c19064230495f,0x68260001404800,0x13048000981a,0x49c80485f0493d,0xa7a9317c5f8a20b,0x834190801c17c5f,0xa7c000702307229,0x8c4d0704d08c00,0x10210700107023,0x70090981a06826,0x7023070350309b,0x70230701e07023,0xa604d0781e07023,0x701ca820da704d,0xd6940d41e07819,0xa8c1e07aa1a8aa1,0x134350d41ea901e,0x1353e13423136a5,0x135a51341e13435,0x8e530d5f6135c9,0x8ea60781e08c1c,0x781e0d41c0d608,0xa9ea20d4d00d687,0x3401e07aa80781e,0x701c08c1985e5d,0xa641d344d00701c,0xa542d318c6a741d,0x318c6aa421aa42d,0xb49b31aab31aaa,0x6c1b06c21a881b,0x6c1b07c1fab020,0xa869e51c0004814,0x701b06cc8322a9,0x7c1b07cb8a9ead,0x689507c1bab895,0x981f2caa80681f,26]) n78_cfg n78_l5 n78_len5 rfl (by decide +kernel)
def n78_d6_18 : List (List Nat) := [[w139,w186,w218,w275,w277,w289,w312],[w2,w139,w186,w218,w277,w289,w312],[w139,w143,w186,w218,w277,w289],[w139,w177,w186,w218,w277,w289],[w11,w62,w139,w186,w277,w289],[w11,w139,w186,w218,w271,w277,w289],[w11,w17,w139,w186,w218,w277,w289],[w62,w139,w156,w186,w218,w277,w289],[w139,w156,w186,w218,w277,w289],[w62,w139,w166,w186,w218,w277,w289],[w139,w166,w186,w218,w277,w289],[w62,w139,w186,w213,w218,w277,w289]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n78_l6_18 : LevelN true n78_T 6 n78_d6_18 :=
  levelStep_fast (nl := 505) (nx := n78_x5) (hintWords 1024 6 [0x7c1f07c1faaaa3,0xabc2607c1f0681f,0x6a82abab007012,0x6c1307c26aaea4,0x69c1306c1304c56,0x8c190642304dcb,0x9ab10440000013,0x981a06ab206826,0x8a81b0001304800,0xad000acc1b324c9,0x26c1b08c9b08c00,0x682626c030089c,0x301c26c090981a,0x8c9b26c2326c1b,0x6c1bace970801b,0x6c95256b508020,0x7cca3285e1781b,0x6895256b7ad89b,0x6eb80981a07c1a,0x51475140008014,0x51423cc1408014,0x6423080146a414,0x140480008c19,0x140981a06826,0x8c1932ccb04400,0x8c00ae400ab021,0x84010842360146,0x981a068260101c,0x8c210840b0289c,0xad6ac0842333021,0x88220981a330cc,0x8822]) n78_cfg n78_l5 n78_len5 rfl (by decide +kernel)
def n78_d6_19 : List (List Nat) := [[w17,w62,w139,w186,w218,w277,w289],[w139,w186,w218,w277,w283,w289],[w22,w139,w186,w218,w277,w289],[w22,w139,w218,w277,w289],[w139,w186,w218,w277,w286,w289],[w139,w186,w277,w286,w289],[w25,w139,w186,w277,w289],[w139,w144,w186,w218,w277,w289],[w139,w176,w186,w218,w277,w289],[w139,w186,w218,w222,w277,w289]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n78_l6_19 : LevelN true n78_T 6 n78_d6_19 :=
  levelStep_fast (nl := 505) (nx := n78_x5) (hintWords 1024 6 [0x542206826088c1,0x5480054155a0f5,0x8c1908c2005426,0x56ba06d6b06c19,0x54802000005c00,0x8ebb0001800000,0x8ebc06cb809800,0x2d8b801c062c81b,0x334b8334b802c0a,0x168b808cb808c23,0x168b808cb8168b8,0x3345a0985a168b8,0x8ebe08ccd08ebd,0x1685a168b816abf,0x335693345a168b8,0x3345a3345a33582,0x1685a16820335d2,0x16820adaad0805a,0x1d56a1d45a1685a,0x83ec00016b00183,0x8c1908cac8b0ac,0x881f07c1f07c19,0x7c20adc1f08026,0x981f07c0f07c0e,0x1d41a04c120681f,0x1d41f1d4f61d4ac,0x1d6c21d6c11d41f,0x7cac07c201d5d3,0x80acb10acb0cac,0x7c1f07cac99cac,0x7c1f07c1f07c1f,0x6c1b1ac1fadc1f,0x2541b338ce06c6b,0x2541b2549525495,0x1acf71acce1ac95,0x1add41ac951ac95,0x80ce254ce25420,0x25495254ce9a0ce,0x5c172502605c95,0x7548f05c1705d85,0x6c230641908c17,0x5c1705c1bb156e,0x58000540005c00,0xb180023c8f00017,0x33ccf08cb208c00,0x6c23b1c1b2c826,0x2c8092c807018b8,0x2c8552c823030b1,0x6196d1545508cb2,0x2b4adb20005b800,0x981f0642306423,0x3822ae2ae08822,0x501a068110880f,0x8822]) n78_cfg n78_l5 n78_len5 rfl (by decide +kernel)
def n78_d6 : List (List Nat) := ((((n78_d6_0 ++ n78_d6_1) ++ (n78_d6_2 ++ (n78_d6_3 ++ n78_d6_4))) ++ ((n78_d6_5 ++ n78_d6_6) ++ (n78_d6_7 ++ (n78_d6_8 ++ n78_d6_9)))) ++ (((n78_d6_10 ++ n78_d6_11) ++ (n78_d6_12 ++ (n78_d6_13 ++ n78_d6_14))) ++ ((n78_d6_15 ++ n78_d6_16) ++ (n78_d6_17 ++ (n78_d6_18 ++ n78_d6_19)))))
theorem n78_l6 : LevelN true n78_T 6 n78_d6 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append n78_l6_0 n78_l6_1) (LevelN_append n78_l6_2 (LevelN_append n78_l6_3 n78_l6_4))) (LevelN_append (LevelN_append n78_l6_5 n78_l6_6) (LevelN_append n78_l6_7 (LevelN_append n78_l6_8 n78_l6_9)))) (LevelN_append (LevelN_append (LevelN_append n78_l6_10 n78_l6_11) (LevelN_append n78_l6_12 (LevelN_append n78_l6_13 n78_l6_14))) (LevelN_append (LevelN_append n78_l6_15 n78_l6_16) (LevelN_append n78_l6_17 (LevelN_append n78_l6_18 n78_l6_19)))))
def n78_x6 := toC16 n78_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n78_len6 : 238 = n78_d6.length := by decide +kernel
def n78_d7_0 : List (List Nat) := [[w99,w139,w186,w218,w277,w289],[w139,w186,w218,w253,w277,w289],[w105,w139,w186,w218,w277,w289],[w112,w139,w186,w218,w277,w289],[w139,w186,w218,w277,w289,w300],[w116,w139,w186,w218,w277,w289],[w139,w165,w186,w218,w277,w289],[w47,w139,w186,w218,w277,w289],[w139,w172,w186,w218,w277,w289],[w139,w175,w186,w218,w277,w289],[w8,w139,w186,w218,w277,w289],[w139,w186,w211,w218,w277,w289]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n78_l7_0 : LevelN true n78_T 7 n78_d7_0 :=
  levelStep_fast (nl := 238) (nx := n78_x6) (hintWords 512 7 [0x8c0000000003200,0x6daad411b4da41b,0x358342a0d0a84c23,0x36846d96c35c4626,0x320000001b8db,0,0x1ba00000000000,0x37832190c8640000,0x6454190c8643219,0x38032190c865be19,0x395c8e371384542a,0x9c00001539c54e6,0,0x36000006c0000,0xe8000000000,0x9dd41b0000000e9,0x644eee7689dd8eb,0xf04ef00c89da8ef,0x277909de227,0x3cc783c1e0f03600,0x3e1eef60dbd5e81b,0x3ec781a1e3e84cf9,0x3fdfcfd133f0341a,0xf20b0481c0a0300,0x6c36000d8007906,0x20e1b0c9b8326e,0x1bc346f0d86c0000,0x420361b0d898361a,0x8486c361b,0x1b000000000,0,0x428366e0d86c0000,0x1ba186e379ba166e,0x1bcde6f3786cdd0d,0x438361b0d86c361b,0x340037c40df0f,0x9832760c9d84c26,0x984d121306c4d11,0x984c00000003626,0x228261309a2626,0x1d000000000000,0x3400000000000,0x115000000000,0x1d834768b9da2c00,0x68ed193b460ec1a,0x476391b8d068341a,0xd068341a,0x1d200003740000,0,0x115,0x4805f1f8f000011e,0xbe442f400be422f,0x498322f92c905f23,0x4a10080938645eda,0x4b8372d964ae5529,0x20265319806e5f00,0x2004d34402026680,0x1a4009a6a1a,0x231ae20004780000,0x6c41379b0651819,0x80373a820827338,0x691e1a0d4ed1e26,0x9f09a7b3c,0,0,0x2327e00000023c00,0x81188f465051940,0x5111e8fa1a32848c,0x23d1e201051a8a20,0x520360000a3d1f47,0x6c001b00006921b,0x6c021900864021b,0x524010d86c02ea,0x6c333f00c7c0316,0x248361b0c8643219,0x6c36260d869241a,0x66961b0d86e941b,0x6432190d8643219,0x5303219490643219,0x249241b0c8643219,0x6c361ba686c361b,0x54000034953d254e,0x6c320001b504751,0x1104c230c8643219,0x54c4626a9068881a,0xeb157ab08eab54,0x3ac06de0c80c3219,0xc88038506c06ec,0x6c334001c800717,0x56432190c8643219,0x6432190c8643219,0x56c88440d866b419,0x582bf5e0dd76b81b,0x5884c0002912c244,0x143205130980005,0x140b0b02bc00a19,0x1642050d0140a1a,0x9836260c8683341,0x984c2613592c626,0x984c190c866ca1b,0x66ce261309acc26,0x643219ac8643219,0x5a032190c8683219,0x68341a0c8643219,0x68356cb5daad21a,0x5b400090d098341a,0x6412d711800136e,0x25e2096f8641219,0x488131804954130c,0x6c4619b78644009,0x8c3772a988ee370,0x9ae61a2a868aa26,0x64334c0c8643219,0x643219b40643219,0x66de190c8643219,0x5d841752a956e819,0x156f0552a8804177,0x368477abc8001655,0x6c4619b7864000b,0x8c377dab08ef97b,0x9afc1a2d068b426,0x641619058643219,0x2cb40b8682de40b,0x64334205c8c1719,0x6432190cd683219,0x64336f0c864b419,0x600b45abf8643219,0x168b585c260f0581,0x3801abf06968b586,0x6c000dc386c000d,0x341a1b0686c1a1b,0x364e0d0d0341a1a,0x62036195f86c3743,0x697e1b5f86c32bf,0x2fefebfba2fc34bf,0x6c341b0d068341a,0x6c378ac486c361b,0x68341ac662c361b,0x6c361b0d868341a,0x1a0d068341b]) n78_cfg n78_l6 n78_len6 rfl (by decide +kernel)
def n78_d7_1 : List (List Nat) := [[w58,w139,w186,w218,w277,w289],[w139,w186,w215,w218,w277,w289],[w139,w186,w218,w277,w289,w312],[w11,w139,w186,w218,w277,w289],[w62,w139,w186,w218,w277,w289],[w139,w186,w218,w271,w277,w289],[w17,w139,w186,w218,w277,w289]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n78_l7_1 : LevelN true n78_T 7 n78_d7_1 :=
  levelStep_fast (nl := 238) (nx := n78_x6) (hintWords 512 7 [0x404c26c68980010,0x643226520984c00,0x6b1f8e1309832a4,0x984c1a0d868341a,0x4322261309b2026,0x6c20f30838420a4,0x4250100d0403410,0x29034a4ada903744,0x694980525d5481a,0x6c341a0d068341b,0x68341a0d64c3792,0x45c4114e0443426,0x23950de503600,0x3d036110d86c001b,0x46822c10886c3611,0x270361b100465211,0x65c37960d8643619,0x5a5381b4e06c329c,0x273029c10271829c,0x6d821b0d86c361b,0x98361b0d304341a,0x305821b6886c3798,0x6c361bcc86c361b,0x7024c1cd304401b,0x4836127a849c612,0x514252a0946c241f,0x67000128066c0012,0x72bb5c0e534379d,0x60839760e07c396a,0x6439a1d067f3c1c,0x6c33a30c872ada2,0x6c37920f87c3e1f,0x34749a5d206c3799,0x7c3fa70f87f4da5,0x7c4da90d07c4da8,0x6c00130d86c361a,0x6c36000986c37aa,0x6f561b0ca6c329b,0x25434950d86c361b,0x4da01b0d898361a,0x6c261b09b90269b,0x4e56138e04d2a13,0x26ebc1b4d86c3746,0x60d37774da55376b,0x6d2a954aa54369b,0x6b0361b0d86c361b,0x6bc00144aeb92bad,0x54c40000a41041b0,0x69365b10c8843221,0x88342213081a1a5,0x50361b0d89b661a,0x51eef60a3942821,0x523a14110521c1b,0x86be210d880292c,0x610422010888436c,0x6c3793110883621,0x8841ac0d86f4ba4,0x5570151108b6822,0x2b0f0ac142ae6,0x544c26000576a26,0x802b320a8682a1a,0x2e04c265c581714e,0x6dc4db6130644c19,0x81701a5c06832b8,0x6e04c1b132e30ab8,0x9b74260d89b7226,0x698401a0d0683426,0x68341a1306841ad,0x684c1a0d068341a,0x984dbb130002e1a,0x2c832b2130980017,0x6f44c1b136f04c19,0x684c1a0d8984c26,0x39c2eb20b868341a,0x682e178805e0c17,0x51c2f330b8682e17,0x2c84c1a59585654f,0x2cb0cb2bc2c8341a,0x6684c1a0d068341a,0x6834260d6d35da7,0x68341a]) n78_cfg n78_l6 n78_len6 rfl (by decide +kernel)
def n78_d7 : List (List Nat) := (n78_d7_0 ++ n78_d7_1)
theorem n78_l7 : LevelN true n78_T 7 n78_d7 := (LevelN_append n78_l7_0 n78_l7_1)
def n78_x7 := toC16 n78_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n78_len7 : 19 = n78_d7.length := by decide +kernel
def n78_d8_0 : List (List Nat) := [[w139,w186,w218,w277,w289]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n78_l8_0 : LevelN true n78_T 8 n78_d8_0 :=
  levelStep_fast (nl := 19) (nx := n78_x7) (hintWords 256 8 [0xd200d100d0001900,0xd500d400d3001a00,0x191a19d819d719d6,0xdc1a1adb19da19d9,0x1ae21ae1e0dfdedd]) n78_cfg n78_l7 n78_len7 rfl (by decide +kernel)
def n78_d8 : List (List Nat) := n78_d8_0
theorem n78_l8 : LevelN true n78_T 8 n78_d8 := n78_l8_0
def n78_x8 := toC16 n78_d8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n78_len8 : 1 = n78_d8.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n78_L : LowN true n78_R n78_T 9 :=
  lowSearch n78_B n78_l8 (by decide +kernel)

def n80_T : Nat := 0x153f10fa040c10fa
def n80_R : List Nat := [0,1,2,3,4,5]
def n80_E : List (Nat × Nat × Nat) := [(0,0,1),(1,12,14),(2,0,4),(3,1,9),(4,1,17),(5,16,48)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n80_B : baseOK n80_T n80_R n80_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n80_s0 : SliceProp true n80_R n80_T (0xffffffff,9,[0,1,2,3,4],false) :=
  mkSlice (w := 0) n80_B n78_B n78_L (by decide +kernel)
def n80_Z : List SliceD := [(0xffffffff,9,[0,1,2,3,4],false)]
theorem n80_Z_ok : ∀ s ∈ n80_Z, SliceProp true n80_R n80_T s := by
  simp only [n80_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n80_s0
def n80_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,0,4)]),(0,[(2,0,4)]),(0,[]),(0,[(1,2,3)]),(0,[(2,2,3)]),(0,[(1,3,4)]),(0,[(2,3,4)]),(0,[(3,3,4)]),(0,[(0,0,1)]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(3,0,1)]),(0,[(0,0,2)]),(0,[(1,0,2)]),(0,[(2,0,2)]),(0,[(3,0,2)]),(0,[(0,0,3)]),(0,[(1,0,3)]),(0,[(2,0,3)]),(0,[(3,0,3)]),(0,[(0,0,4)]),(0,[(3,0,4)]),(0,[(0,1,2)]),(0,[(1,1,2)]),(0,[(2,1,2)]),(0,[(3,1,2)]),(0,[(0,1,3)]),(0,[(1,1,3)]),(0,[(2,1,3)]),(0,[(3,1,3)]),(0,[(0,1,4)]),(0,[(1,1,4)]),(0,[(2,1,4)]),(0,[(3,1,4)]),(0,[(0,2,3)]),(0,[(3,2,3)]),(0,[(0,2,4)]),(0,[(1,2,4)]),(0,[(2,2,4)]),(0,[(3,2,4)]),(0,[(0,3,4)])]
def n80_t : Tabs := (n80_C.map (mkCut true n80_Z),[],[],[1,3,4,5,6,12,18,19,26,38,44,48,53,56,58,60],[0,2,9,13,14,16,17,20,21,22,23,24,32,34,54,55])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n80_tp : TabsP true n80_R n80_T n80_t :=
  mkTabsP (cutsGood n80_Z_ok (by decide +kernel)) (by decide +kernel)
def n80_PM : List Nat := [2,8,16,32,64,0x1000,0x40000,0x80000,0x4000000,0x4000000000,0x100000000000,0x1000000000000,0x20000000000000,0x100000000000000,0x400000000000000,0x1000000000000000]
def n80_QM : List Nat := [1,4,0x200,0x2000,0x4000,0x10000,0x20000,0x100000,0x200000,0x400000,0x800000,0x1000000,0x100000000,0x400000000,0x40000000000000,0x80000000000000]
def n80_C16 := toC16 n80_t.cuts
def n80_K16 := toC16 (n80_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n80_cfg : DagCfg true n80_R n80_T n80_E n80_t 41 41 65535 16 16 65536 0x1000100010001000100010001000100010001000100010001000100010001 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n80_PM n80_QM n80_C16 n80_K16 := mkDagCfg n80_B n80_tp (by decide +kernel)
def n80_d9_0 : List (List Nat) := [[w139,w186,w218,w277,w289,w321]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n80_l9_0 : LevelN true n80_T 9 n80_d9_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 64 10 [0x4503ce34c2ca248,0x825410400144d2,0x6da6585d6082082,0x820828607de75c,0x9648c41030e2082,0x1451680820829e6,0x820820821c7186,0x82082082]) n80_cfg (LevelN_nil true n80_T 8) rfl rfl (by decide +kernel)
def n80_d9 : List (List Nat) := n80_d9_0
theorem n80_l9 : LevelN true n80_T 9 n80_d9 := n80_l9_0
def n80_x9 := toC16 n80_d9
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n80_len9 : 1 = n80_d9.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n80_L : LowN true n80_R n80_T 10 :=
  lowSearch n80_B n80_l9 (by decide +kernel)


def raw : Nat := 16915783009384525573
def wit : Circuit := ⟨[⟨.and, [2, 1]⟩, ⟨.or, [5, 1]⟩, ⟨.or, [0, 2]⟩, ⟨.not, [8]⟩, ⟨.or, [4, 9]⟩, ⟨.and, [4, 7]⟩, ⟨.or, [0, 6]⟩, ⟨.not, [11]⟩, ⟨.and, [12, 3]⟩, ⟨.or, [13, 6]⟩, ⟨.and, [10, 15]⟩, ⟨.or, [16, 14]⟩], 17⟩
theorem legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) 12 :=
  ⟨wit, legal, by decide, witOK_sound legal (by decide +kernel)⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) t) : 12 ≤ t := by
  by_contra! hlt
  exact tooSmall_two_not (T := raw) (Tp := n80_T) (V := 12) (p0 := 0) (p1 := 1) (p2 := 17) (p3 := 19)
    (by decide +kernel) (by decide +kernel) n80_B n80_L h hlt

end PEqualNP.Outside.V_meta_127480__k12

theorem PEqualNP.Outside.V_meta_127480__k12 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16915783009384525573 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16915783009384525573 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127480__k12.upper, PEqualNP.Outside.V_meta_127480__k12.lower⟩
