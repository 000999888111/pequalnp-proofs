import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_127459__k13

theorem engine_credit_bchase_V_meta_127349_k13_Apache2 : True := trivial

open PEqualNP.CircuitLowerBounds
abbrev Sig := BitVec 128
def zero : Sig := 0
def one : Sig := BitVec.allOnes 128
def neg (a : Sig) : Sig := ~~~a
def bin (d : Nat) (a b : Sig) : Sig :=
  if d=0 then a &&& b else if d=1 then a ||| b else if d=2 then a &&& ~~~b else ~~~a &&& b
def proper (a : Sig) : Prop := a ≠ zero ∧ a ≠ one
def allowed (u : Bool) (d : Nat) : Prop := d<2 ∨ (u=true ∧ d<4)
def flipOp (d : Nat) := if d=2 then 3 else if d=3 then 2 else d
theorem allowed_four {u d} (h : allowed u d) : d=0 ∨ d=1 ∨ (u=true ∧ d=2) ∨ (u=true ∧ d=3) := by
  rcases h with h | ⟨h,j⟩
  · omega
  · have : d=0 ∨ d=1 ∨ d=2 ∨ d=3 := by omega
    rcases this with h1 | h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl ⟨h,h1⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h,h1⟩))
theorem bin_flip {u d} (h : allowed u d) (a b : Sig) : bin d a b = bin (flipOp d) b a := by
  rcases allowed_four h with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> simp [bin,flipOp,BitVec.and_comm,BitVec.or_comm]
theorem flip_flip {u d} (h : allowed u d) : allowed u (flipOp d) ∧ flipOp (flipOp d)=d := by
  rcases allowed_four h with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
  all_goals simp_all [flipOp,allowed]
def Live (u : Bool) (target : Sig) : Nat → Finset Sig → Prop
  | 0,S => S={target} ∧ proper target
  | k+1,S => ∃ (U : Finset Sig) (a b : Sig) (d : Nat), allowed u d ∧ S=insert a (insert b U) ∧
      proper a ∧ proper b ∧ a ≠ b ∧
      bin d a b ∉ insert a (insert b U) ∧ Live u target k (insert (bin d a b) U)
theorem Live.stop {u} {target : Sig} (hp : proper target) : Live u target 0 {target} := ⟨rfl,hp⟩
theorem Live.binary {u} {target : Sig} {k : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : allowed u d)
    (ha : proper a) (hb : proper b) (hab : a ≠ b)
    (hfresh : bin d a b ∉ insert a (insert b U)) (tail : Live u target k (insert (bin d a b) U)) :
    Live u target (k+1) (insert a (insert b U)) :=
  ⟨U,a,b,d,hd,rfl,ha,hb,hab,hfresh,tail⟩
theorem Live.ind {u} {target : Sig} {motive : ∀ (k : Nat) (S : Finset Sig), Live u target k S → Prop}
    (stop : ∀ (hp : proper target), motive 0 {target} (Live.stop hp))
    (binary : ∀ {k : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : allowed u d)
      (ha : proper a) (hb : proper b) (hab : a ≠ b)
      (hfresh : bin d a b ∉ insert a (insert b U)) (tail : Live u target k (insert (bin d a b) U)),
      motive k (insert (bin d a b) U) tail →
      motive (k+1) (insert a (insert b U)) (Live.binary hd ha hb hab hfresh tail))
    {k : Nat} {S : Finset Sig} (h : Live u target k S) : motive k S h := by
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl,hp⟩ := h
    exact stop hp
  | succ k ih =>
    obtain ⟨U,a,b,d,hd,rfl,ha,hb,hab,hf,tail⟩ := h
    exact binary hd ha hb hab hf tail (ih tail)
private lemma live_proper {u target k S} (h : Live u target k S) : ∀ a ∈ S, proper a := by
  induction h using Live.ind with
  | stop hp => simpa using hp
  | binary hd ha hb hab hf _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha,hb,fun a h => ih a (Finset.mem_insert_of_mem h)⟩
private lemma live_size {u target k S} (h : Live u target k S) : S.card ≤ k+1 := by
  induction h using Live.ind with
  | stop hp => simp
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have hu : bin d a b ∉ U := fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1 := Finset.card_insert_le (a := a) (s := insert b U)
    have h2 := Finset.card_insert_le (a := b) (s := U)
    omega
def bit (i : Fin 128) (a : Sig) : Bool := a.getLsbD i.val
private lemma bit_zero (i) : bit i zero = false := by simp [bit,zero]
private lemma bit_one (i) : bit i one = true := by unfold bit one; rw [BitVec.getLsbD_allOnes]; simp
private lemma bit_neg (i) (a : Sig) : bit i (neg a) = !(bit i a) := by simp [bit,neg,i.isLt]
private lemma bit_bin (i d) (a b : Sig) : bit i (bin d a b) =
    (if d=0 then bit i a && bit i b else if d=1 then bit i a || bit i b else
      if d=2 then bit i a && !(bit i b) else !(bit i a) && bit i b) := by
  unfold bin
  split_ifs <;> simp [bit]
theorem bit_ext {a b : Sig} (h : ∀ i, bit i a = bit i b) : a=b :=
  BitVec.eq_of_getLsbD_eq fun j hj => h ⟨j,hj⟩
def nrm (u : Bool) (a : Sig) : Sig := if u && bit 0 a then neg a else a
theorem nrm_false (a : Sig) : nrm false a = a := rfl
theorem nrm_bit (a : Sig) : bit 0 (nrm true a) = false := by
  cases h : bit 0 a <;> simp [nrm,h,bit_neg]
theorem nrm_id {u} {a : Sig} (h : bit 0 a = false) : nrm u a = a := by simp [nrm,h]
theorem neg_neg' (a : Sig) : neg (neg a) = a := by simp [neg]
theorem nrm_neg (a : Sig) : nrm true (neg a) = nrm true a := by
  cases h : bit 0 a <;> simp [nrm,h,bit_neg,neg_neg']
theorem proper_neg {a : Sig} (h : proper (neg a)) : proper a := by
  refine ⟨?_,?_⟩
  · rintro rfl
    exact h.2 (by simp [neg,zero,one])
  · rintro rfl
    exact h.1 (by simp [neg,zero,one])
theorem proper_nrm {u} {a : Sig} (h : proper (nrm u a)) : proper a := by
  unfold nrm at h
  split at h
  · exact proper_neg h
  · exact h
def prime (d : Bool) (a b : Sig) := if d then a ||| b else a &&& b
theorem bit_prime (i) (d : Bool) (a b : Sig) : bit i (prime d a b) =
    (if d then bit i a || bit i b else bit i a && bit i b) := by cases d <;> simp [prime,bit]
theorem nrm_prime (d : Bool) (a b : Sig) :
    ∃ e, e<4 ∧ nrm true (prime d a b) = bin e (nrm true a) (nrm true b) := by
  refine ⟨if d then (if bit 0 a then (if bit 0 b then 0 else 2) else (if bit 0 b then 3 else 1))
    else (if bit 0 a then (if bit 0 b then 1 else 3) else (if bit 0 b then 2 else 0)),?_,?_⟩
  · split_ifs <;> omega
  · apply bit_ext
    intro i
    cases d <;> cases ha : bit 0 a <;> cases hb : bit 0 b <;>
      simp only [nrm,bit_prime,ha,hb,bit_bin,bit_neg,Bool.true_and,Bool.false_and,Bool.and_true,Bool.and_false,Bool.false_or,
        Bool.or_false,Bool.true_or,Bool.or_true,Bool.false_eq_true,ite_true,ite_false] <;>
      cases hx : bit i a <;> cases hy : bit i b <;> simp [hx,hy,bit_neg,bit_prime]
def gv (w : List Sig) (g : Gate) : Sig :=
  let xs := g.inputs.map (fun i => w.getD i zero)
  match g.op with
  | .and => xs.foldr (prime false) one
  | .or => xs.foldr (prime true) zero
  | .not => neg (xs.headD zero)
  | _ => zero
def execute (gs : List Gate) (w : List Sig) : List Sig :=
  gs.foldl (fun l g => l ++ [gv l g]) w
def represented (w : List Sig) (v : Sig) : Prop := v ∈ w ∨ ¬proper v
def Repr (u : Bool) (w : List Sig) (v : Sig) : Prop := represented w (nrm u v)
private lemma bin_laws (a : Sig) :
    bin 0 a one = a ∧ bin 1 a zero = a ∧
    bin 0 a zero = zero ∧ bin 1 a one = one ∧
    bin 0 a a = a ∧ bin 1 a a = a ∧ bin 2 a a = zero ∧ bin 3 a a = zero ∧ bin 2 a zero = a ∧
    bin 3 zero a = a ∧ bin 2 zero a = zero ∧ bin 3 a zero = zero ∧ bin 0 zero a = zero ∧ bin 1 zero a = a ∧
    bin 0 one a = a ∧ bin 1 one a = one := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> apply bit_ext <;> intro i <;>
    simp [bit_bin,bit_zero,bit_one]
private lemma neg_laws : neg zero = one ∧ neg one = zero := by simp [neg,zero,one]
private lemma operand_cases {w : List Sig} {a : Sig} (h : represented w a) :
    a = zero ∨ a = one ∨ a ∈ w ∧ proper a := by
  by_cases hz : a = zero
  · exact Or.inl hz
  by_cases ho : a = one
  · exact Or.inr (Or.inl ho)
  exact Or.inr (Or.inr ⟨h.resolve_right (fun x => x ⟨hz,ho⟩),hz,ho⟩)
def witness (u : Bool) (w : List Sig) (z : Sig) : Prop :=
  ∃ d a b, allowed u d ∧ a ∈ w ∧ b ∈ w ∧ proper a ∧ proper b ∧ a ≠ b ∧ z = bin d a b
private lemma bin_rep {u w a b} (d : Nat) (hd : allowed u d) (ha : represented w a) (hb : represented w b)
    (no : u=true → a ≠ one ∧ b ≠ one) :
    represented w (bin d a b) ∨ witness u w (bin d a b) := by
  have rz : represented w zero := Or.inr (fun h => h.1 rfl)
  have ro : represented w one := Or.inr (fun h => h.2 rfl)
  obtain ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16⟩ := bin_laws a
  obtain ⟨b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15,b16⟩ := bin_laws b
  by_cases he : a=b
  · subst b
    left
    rcases allowed_four hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact a5.symm ▸ ha
    · exact a6.symm ▸ ha
    · exact a7.symm ▸ rz
    · exact a8.symm ▸ rz
  rcases operand_cases ha with rfl | rfl | ⟨ham,hap⟩
  · left
    rcases allowed_four hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact b13.symm ▸ rz
    · exact b14.symm ▸ hb
    · exact b11.symm ▸ rz
    · exact b10.symm ▸ hb
  · left
    rcases allowed_four hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
    · exact b15.symm ▸ hb
    · exact b16.symm ▸ ro
    · exact absurd rfl (no hu).1
    · exact absurd rfl (no hu).1
  rcases operand_cases hb with rfl | rfl | ⟨hbm,hbp⟩
  · left
    rcases allowed_four hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact a3.symm ▸ rz
    · exact a2.symm ▸ ha
    · exact a9.symm ▸ ha
    · exact a12.symm ▸ rz
  · left
    rcases allowed_four hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
    · exact a1.symm ▸ ha
    · exact a4.symm ▸ ro
    · exact absurd rfl (no hu).2
    · exact absurd rfl (no hu).2
  exact Or.inr ⟨d,a,b,hd,ham,hbm,hap,hbp,he,rfl⟩
theorem norm_ne_one (a : Sig) : nrm true a ≠ one := by
  intro h
  have := nrm_bit a
  rw [h,bit_one] at this
  exact Bool.noConfusion this
theorem prime_rep {u w a b} (d : Bool) (ha : Repr u w a) (hb : Repr u w b) :
    Repr u w (prime d a b) ∨ witness u w (nrm u (prime d a b)) := by
  cases u
  · have e : prime d a b = bin (if d then 1 else 0) a b := by cases d <;> rfl
    have h := bin_rep (u:=false) (if d then 1 else 0) (Or.inl (by split <;> omega)) ha hb (by simp)
    unfold Repr
    simp only [nrm_false] at h ⊢
    rwa [e]
  · obtain ⟨e,he,eq⟩ := nrm_prime d a b
    unfold Repr
    rw [eq]
    exact bin_rep e (Or.inr ⟨rfl,he⟩) ha hb (fun _ => ⟨norm_ne_one a,norm_ne_one b⟩)
theorem repr_const {u w} {v : Sig} (h : v=zero ∨ v=one) : Repr u w v := by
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
    (h : g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ g.inputs.length≤2)
    (mono : u=false → isNot g=false) :
    Repr u (w.map (nrm u)) (gv w g) ∨ (isNot g=false ∧ witness u (w.map (nrm u)) (nrm u (gv w g))) := by
  obtain ⟨o,l⟩ := g
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h
  obtain ⟨ho,hl⟩ := h
  have prim (d : Bool) : Repr u (w.map (nrm u)) ((l.map (fun i => w.getD i zero)).foldr (prime d) (if d then zero else one)) ∨
      witness u (w.map (nrm u)) (nrm u ((l.map (fun i => w.getD i zero)).foldr (prime d) (if d then zero else one))) := by
    have unit (v : Sig) : prime d v (if d then zero else one) = v := by
      apply bit_ext
      intro i
      cases d <;> simp [bit_prime,bit_zero,bit_one]
    cases l with
    | nil => exact Or.inl (repr_const (by cases d <;> simp))
    | cons i l =>
      cases l with
      | nil =>
        simp only [List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil,unit]
        exact Or.inl (get_rep w i)
      | cons j l =>
        cases l with
        | cons a l => simp at hl
        | nil =>
          simp only [List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil,unit]
          exact prime_rep d (get_rep w i) (get_rep w j)
  rcases ho with rfl | rfl | rfl
  · exact (prim false).imp id (fun h => ⟨rfl,h⟩)
  · exact (prim true).imp id (fun h => ⟨rfl,h⟩)
  · cases u
    · exact absurd (mono rfl) (by simp [isNot])
    left
    cases l with
    | nil => exact repr_const (Or.inr (by simp [gv,neg_laws]))
    | cons i l => exact repr_neg (get_rep w i)
private lemma pull_gate {u target} {w : List Sig} {z : Sig} {k S c} (h : Live u target k S)
    (hz : represented w z ∨ (c=1 ∧ witness u w z)) (sub : ∀ a ∈ S, a ∈ w++[z]) :
    ∃ k' S', k' ≤ k+c ∧ Live u target k' S' ∧ ∀ a ∈ S', a ∈ w := by
  by_cases hm : z ∈ S
  · by_cases hw : z ∈ w
    · refine ⟨k,S,by omega,h,?_⟩
      intro a ha
      have hu : a ∈ w ∨ a = z := by simpa using sub a ha
      rcases hu with hu | rfl
      · exact hu
      · exact hw
    · have hp := live_proper h z hm
      rcases hz with hr | ⟨rfl,d,a,b,hd,ha,hb,pa,pb,hab,eq⟩
      · exact False.elim ((hr.resolve_left hw) hp)
      · subst z
        let U := S.erase (bin d a b)
        have ht : Live u target k (insert (bin d a b) U) := by simpa [U,Finset.insert_erase hm] using h
        have hu : ∀ v ∈ U, v ∈ w := by
          intro v hv
          obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hv
          simpa [hne] using sub v hm
        have hf : bin d a b ∉ insert a (insert b U) := by
          intro hh
          rcases Finset.mem_insert.mp hh with eq | u
          · exact hw (eq.symm ▸ ha)
          rcases Finset.mem_insert.mp u with eq | u
          · exact hw (eq.symm ▸ hb)
          · exact hw (hu _ u)
        exact ⟨_,_,Nat.le_refl _,Live.binary hd pa pb hab hf ht,by simpa using And.intro ha (And.intro hb hu)⟩
  · refine ⟨k,S,by omega,h,?_⟩
    intro a ha
    have hn : a ≠ z := fun hh => hm (hh ▸ ha)
    simpa [hn] using sub a ha
private lemma extract {u target} (gs : List Gate) (w : List Sig)
    (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ g.inputs.length≤2)
    (mono : u=false → ∀ g ∈ gs, isNot g=false)
    (hp : proper target) (hout : target ∈ (execute gs w).map (nrm u)) :
    ∃ k S, k ≤ gs.countP (fun g => !isNot g) ∧ Live u target k S ∧ ∀ a ∈ S, a ∈ w.map (nrm u) := by
  induction gs generalizing w with
  | nil => exact ⟨0,{target},by simp,Live.stop hp,by simpa [execute] using hout⟩
  | cons g gs ih =>
    obtain ⟨k,S,hk,ht,hs⟩ := ih (w++[gv w g]) (fun a ha => legal a (by simp [ha]))
      (fun hu a ha => mono hu a (by simp [ha])) hout
    have rep := gate_rep u w g (legal g (by simp)) (fun hu => mono hu g (by simp))
    rw [List.map_append] at hs
    have rep' : represented (w.map (nrm u)) (nrm u (gv w g)) ∨
        ((if isNot g then 0 else 1)=1 ∧ witness u (w.map (nrm u)) (nrm u (gv w g))) :=
      rep.imp id (fun h => ⟨by simp [h.1],h.2⟩)
    obtain ⟨l,T,hl,hu,hT⟩ := pull_gate ht rep' hs
    refine ⟨l,T,?_,hu,hT⟩
    rw [List.countP_cons]
    cases hn : isNot g <;> simp [hn] at hl ⊢ <;> omega
private lemma b_read (i) (w : List Sig) (j : Nat) :
    (w.map (bit i)).getD j false = bit i (w.getD j zero) := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
  cases w[j]? with
  | none => exact (bit_zero _).symm
  | some a => rfl
private lemma run_bit (i) (g : Gate) (w : List Sig)
    (hg : g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp)) :
    bit i (gv w g) = g.op.eval (g.inputs.map fun j => (w.map (bit i)).getD j false) := by
  obtain ⟨o,l⟩ := g
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hg
  simp only [b_read]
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
      rw [bit_neg,bit_zero]
    | cons a l => exact bit_neg _ _
private lemma execute_bits (gs : List Gate) (i) (w : List Sig)
    (hg : ∀ g ∈ gs, g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp)) :
    (execute gs w).map (bit i) =
    gs.foldl (fun (l : List Bool) g => l++[g.op.eval (g.inputs.map fun j => l.getD j false)]) (w.map (bit i)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    change (execute gs (w++[gv w g])).map _ = _
    rw [ih _ (fun a ha => hg a (by simp [ha]))]
    simp only [List.foldl_cons,List.map_append,List.map_singleton,run_bit i g w (hg g (by simp))]
abbrev Wire (R : Type) := R → Bool
def inv {R} (a : Wire R) : Wire R := fun r => !(a r)
def combine {R} (isOr : Bool) (a b : Wire R) : Wire R :=
  if isOr then fun r => a r || b r else fun r => a r && b r
def comb {R} (d : Nat) (a b : Wire R) : Wire R :=
  if d=0 then combine false a b else if d=1 then combine true a b else
    if d=2 then combine false a (inv b) else combine false (inv a) b
def Constant {R} (a : Wire R) : Prop := ∃ b : Bool, a = fun _ => b
noncomputable def cost {R} (a : Wire R) : Nat := by
  classical exact if Constant a then 1 else 0
noncomputable def mass {R} (xs : List (Wire R)) : Nat := (xs.map cost).sum
def Available {R} (u : Bool) (pool : List (Wire R)) (v : Wire R) : Prop :=
  v ∈ pool ∨ Constant v ∨ (u=true ∧ inv v ∈ pool)
def supply {R} (u : Bool) (pool xs : List (Wire R)) := ∀ a ∈ xs, Available u pool a
def Reach {R} (u : Bool) (roots : List (Wire R)) : Nat → List (Wire R) → Prop
  | 0,b => b=roots
  | p+1,c => ∃ (op : Bool) (bank : List (Wire R)) (a b : Wire R), Reach u roots p bank ∧ Available u bank a ∧
      Available u bank b ∧ c=combine op a b :: bank
theorem Reach.start {R u} {roots : List (Wire R)} : Reach u roots 0 roots := rfl
theorem Reach.two {R u} {roots : List (Wire R)} {p bank a b} (op : Bool) (h : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) : Reach u roots (p+1) (combine op a b :: bank) :=
  ⟨op,bank,a,b,h,ha,hb,rfl⟩
theorem Reach.ind {R u} {roots : List (Wire R)} {motive : ∀ p bank, Reach u roots p bank → Prop}
    (start : motive 0 roots Reach.start)
    (two : ∀ {p bank a b} (op : Bool) (h : Reach u roots p bank) (ha : Available u bank a)
      (hb : Available u bank b), motive p bank h →
      motive (p+1) (combine op a b :: bank) (Reach.two op h ha hb))
    {p bank} (h : Reach u roots p bank) : motive p bank h := by
  induction p generalizing bank with
  | zero =>
    obtain rfl := h
    exact start
  | succ p ih =>
    obtain ⟨op,bank,a,b,h,ha,hb,rfl⟩ := h
    exact two op h ha hb (ih h)
def kept {α : Type} (save : Bool) (x : α) (xs : List α) := if save then x::xs else xs
def Run {R} (u : Bool) (goal : Wire R) : Nat → List (Wire R) → Prop
  | 0,zs => List.Perm [goal] zs
  | s+1,zs => ∃ (op : Nat) (ka kb : Bool) (a b : Wire R) (rest : List (Wire R)), allowed u op ∧ (a::b::rest).Perm zs ∧
      Run u goal s (comb op a b :: kept ka a (kept kb b rest))
theorem Run.stop {R u} {goal : Wire R} : Run u goal 0 [goal] := List.Perm.refl _
theorem Run.perm {R u} {goal : Wire R} {s : Nat} {xs zs : List (Wire R)} (p : xs.Perm zs)
    (h : Run u goal s xs) : Run u goal s zs := by
  cases s with
  | zero => exact List.Perm.trans h p
  | succ s =>
    obtain ⟨op,ka,kb,a,b,rest,hd,q,h⟩ := h
    exact ⟨op,ka,kb,a,b,rest,hd,q.trans p,h⟩
theorem Run.two {R u} {goal : Wire R} {s : Nat} {a b : Wire R} {rest : List (Wire R)} (op : Nat) (hd : allowed u op) (ka kb : Bool)
    (h : Run u goal s (comb op a b :: kept ka a (kept kb b rest))) : Run u goal (s+1) (a::b::rest) :=
  ⟨op,ka,kb,a,b,rest,hd,List.Perm.refl _,h⟩
theorem Run.ind {R u} {goal : Wire R} {motive : ∀ s ws, Run u goal s ws → Prop}
    (stop : motive 0 [goal] Run.stop)
    (perm : ∀ {s xs zs} (p : List.Perm xs zs) (h : Run u goal s xs), motive s xs h → motive s zs (Run.perm p h))
    (two : ∀ {s a b rest} (op : Nat) (hd : allowed u op) (ka kb : Bool) (h : Run u goal s (comb op a b :: kept ka a (kept kb b rest))),
      motive s _ h → motive (s+1) (a::b::rest) (Run.two op hd ka kb h))
    {s ws} (h : Run u goal s ws) : motive s ws h := by
  induction s generalizing ws with
  | zero => exact perm h Run.stop stop
  | succ s ih =>
    obtain ⟨op,ka,kb,a,b,rest,hd,p,h⟩ := h
    exact perm p (Run.two op hd ka kb h) (two op hd ka kb h (ih h))
theorem mass_cons {R} (a : Wire R) (xs) : mass (a::xs)=cost a + mass xs := by
  simp [mass]
theorem mass_kept {R} (a : Wire R) (xs) (k : Bool) : mass xs ≤ mass (kept k a xs) := by
  cases k <;> simp [kept,mass_cons]
theorem inv_constant {R} {a : Wire R} (h : Constant a) : Constant (inv a) := by
  obtain ⟨v,rfl⟩ := h
  exact ⟨!v,rfl⟩
theorem inv_inv' {R} (a : Wire R) : inv (inv a)=a := by
  funext r
  simp [inv]
theorem cost_inv {R} (a : Wire R) : cost (inv a)=cost a := by
  have : Constant (inv a) ↔ Constant a := ⟨fun h => inv_inv' a ▸ inv_constant h,inv_constant⟩
  by_cases h : Constant a
  · simp only [cost,ite_eq_left h,ite_eq_left (this.mpr h)]
  · simp only [cost,ite_eq_right h,ite_eq_right (fun x => h (this.mp x))]
theorem avail_inv {R u} {bank : List (Wire R)} {a} (hu : u=true) (h : Available u bank a) : Available u bank (inv a) := by
  rcases h with h | h | ⟨_,h⟩
  · exact Or.inr (Or.inr ⟨hu,(inv_inv' a).symm ▸ h⟩)
  · exact Or.inr (Or.inl (inv_constant h))
  · exact Or.inl h
theorem both_constant {R} {a b : Wire R} (op) (h : Constant a) (g : Constant b) :
    Constant (combine op a b) := by
  obtain ⟨v,rfl⟩ := h
  obtain ⟨w,rfl⟩ := g
  cases op <;> exact ⟨_,rfl⟩
theorem from_constant {R u} (op) {a b : Wire R} {bank}
    (h : Constant a ∨ Constant b) (ha : Available u bank a) (hb : Available u bank b) :
    Available u bank (combine op a b) := by
  rcases h with ⟨v,rfl⟩ | ⟨v,rfl⟩
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false, by funext x; simp [combine]⟩)
    · simpa [combine] using hb
    · simpa [combine] using hb
    · exact Or.inr (Or.inl ⟨true, by funext x; simp [combine]⟩)
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false, by funext x; simp [combine]⟩)
    · simpa [combine] using ha
    · simpa [combine] using ha
    · exact Or.inr (Or.inl ⟨true, by funext x; simp [combine]⟩)
theorem available_cons {R u} {bank v} (w : Wire R) (h : Available u bank v) :
    Available u (w::bank) v :=
  h.imp (List.mem_cons_of_mem _) (Or.imp id (And.imp id (List.mem_cons_of_mem _)))
theorem extend_two {R u} (roots : List (Wire R)) {p bank a b} (op) (hp : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) :
    ∃ q next, Reach u roots q next ∧ Available u next (combine op a b) ∧
        (∀ v, Available u bank v → Available u next v) ∧
        q+cost a+cost b ≤ p+1+cost (combine op a b) := by
  classical
  by_cases c : Constant a ∨ Constant b
  · refine ⟨p,bank,hp,from_constant op c ha hb,fun _ h => h,?_⟩
    by_cases ca : Constant a <;> by_cases cb : Constant b
    · simp [cost,ca,cb,both_constant op ca cb]
    · simp [cost,ca,cb]
    · simp [cost,ca,cb]
    · exact False.elim (c.elim ca cb)
  · have ca : ¬Constant a := fun h => c (Or.inl h)
    have cb : ¬Constant b := fun h => c (Or.inr h)
    exact ⟨p+1,_,Reach.two op hp ha hb,Or.inl (by simp),fun _ h => available_cons _ h,
      by simp [cost,ca,cb]⟩
theorem comb_prime {R u} {bank : List (Wire R)} {d a b} (hd : allowed u d) (ha : Available u bank a) (hb : Available u bank b) :
    ∃ op x y, comb d a b=combine op x y ∧ Available u bank x ∧ Available u bank y ∧ cost x=cost a ∧ cost y=cost b := by
  rcases allowed_four hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
  · exact ⟨false,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨true,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨false,a,inv b,rfl,ha,avail_inv hu hb,rfl,cost_inv b⟩
  · exact ⟨false,inv a,b,rfl,avail_inv hu ha,hb,cost_inv a,rfl⟩
theorem extend_comb {R u} (roots : List (Wire R)) {p bank a b} (d) (hd : allowed u d) (hp : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) :
    ∃ q next, Reach u roots q next ∧ Available u next (comb d a b) ∧
        (∀ v, Available u bank v → Available u next v) ∧
        q+cost a+cost b ≤ p+1+cost (comb d a b) := by
  obtain ⟨op,x,y,e,hx,hy,cx,cy⟩ := comb_prime hd ha hb
  rw [e,←cx,←cy]
  exact extend_two roots op hp hx hy
theorem mem_kept {α : Type} {k : Bool} {x a : α} {xs} (h : x ∈ kept k a xs) :
    x=a ∨ x∈xs := by cases k <;> simp_all [kept]
theorem contraction {R u} {goal : Wire R} (nc : ¬Constant goal) {s ws}
    (h : Run u goal s ws) (roots : List (Wire R)) {p bank}
    (hp : Reach u roots p bank) (hs : supply u bank ws) :
    ∃ q next, Reach u roots q next ∧ Available u next goal ∧ q+mass ws ≤ p+s := by
  classical
  induction h using Run.ind generalizing p bank with
  | stop =>
    exact ⟨p,bank,hp,hs _ (by simp),by simp [mass,cost,nc]⟩
  | perm eq _ ih =>
    have hsub : supply u bank _ := fun v hv => hs v (eq.mem_iff.mp hv)
    obtain ⟨q,W,hW,hv,hl⟩ := ih hp hsub
    exact ⟨q,W,hW,hv,by simpa only [mass,←(eq.map cost).sum_eq] using hl⟩
  | @two s a b rest op hd ka kb _ ih =>
    obtain ⟨r,T,hT,hz,inc,le⟩ := extend_comb roots op hd hp (hs a (by simp)) (hs b (by simp))
    have ht : supply u T (comb op a b :: kept ka a (kept kb b rest)) := by
      intro v h
      rcases List.mem_cons.mp h with rfl | hh
      · exact hz
      · apply inc v
        apply hs
        rcases mem_kept hh with rfl | hh
        · simp
        · exact List.mem_cons_of_mem _ (List.mem_cons.mpr (mem_kept hh))
    obtain ⟨q,W,hW,hv,hl⟩ := ih hT ht
    have hlen := mass_kept a (kept kb b rest) ka
    have hlen' := mass_kept b rest kb
    rw [mass_cons] at hl
    refine ⟨q,W,hW,hv,?_⟩
    rw [mass_cons,mass_cons]
    omega
def restrictRows {R S : Type} (rows : S → R) (a : Wire R) : Wire S :=
  fun r => a (rows r)
theorem restrict_kept {R S : Type} (rows : S → R) (k : Bool) (a : Wire R) (ws) :
    (kept k a ws).map (restrictRows rows) =
    kept k (restrictRows rows a) (ws.map (restrictRows rows)) := by
  cases k <;> simp [kept]
theorem restrict_comb {R S : Type} (rows : S → R) (d) (a b : Wire R) :
    restrictRows rows (comb d a b) = comb d (restrictRows rows a) (restrictRows rows b) := by
  unfold comb
  split_ifs <;> rfl
theorem restrict_run {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws) :
    Run u (restrictRows rows goal) s (ws.map (restrictRows rows)) := by
  induction h using Run.ind with
  | stop => exact Run.stop
  | perm p _ ih => exact Run.perm (p.map _) ih
  | two op hd ka kb _ ih =>
    simp only [List.map_cons,restrict_kept,restrict_comb] at ih ⊢
    exact Run.two op hd ka kb ih
theorem projected_bound {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws)
    (nc : ¬Constant (restrictRows rows goal)) {roots : List (Wire S)} {p bank L}
    (hp : Reach u roots p bank) (hs : supply u bank (ws.map (restrictRows rows)))
    (hl : ∀ q bs, Reach u roots q bs → Available u bs (restrictRows rows goal) → L ≤ q) :
    L + mass (ws.map (restrictRows rows)) ≤ p+s := by
  obtain ⟨q,bs,hq,ht,hle⟩ := contraction nc (restrict_run rows h) roots hp hs
  have hqle := hl q bs hq ht
  omega
abbrev Row := Fin 128
def observe (a : Sig) : Wire Row := fun r => bit r a
def table (f : Wire Row) : Sig :=
  (BitVec.ofBoolListLE (List.ofFn f)).cast (List.length_ofFn)
theorem bit_table (f : Wire Row) (r : Row) : bit r (table f) = f r := by
  simp only [bit,table,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,List.getElem?_ofFn]; simp [r.isLt]
theorem table_observe (v : Sig) : table (observe v) = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  exact bit_table (observe v) ⟨j,hj⟩
theorem observe_table (f : Wire Row) : observe (table f) = f := by
  funext r
  exact bit_table f r
theorem obs_neg (a : Sig) : observe (neg a) = inv (observe a) := by
  funext r
  exact bit_neg _ _
theorem obs_bin (d : Nat) (a b : Sig) :
    observe (bin d a b) = comb d (observe a) (observe b) := by
  funext r
  simp only [observe,bit_bin,comb]
  split_ifs <;> rfl
theorem map_kept {α β : Type} (f : α → β) (d : Bool) (a : α) (l : List α) :
    (kept d a l).map f = kept d (f a) (l.map f) := by cases d <;> rfl
theorem kept_nd {α : Type} (k : Bool) (a : α) (l : List α)
    (hn : l.Nodup) (ha : a ∉ l) : (kept k a l).Nodup := by cases k <;> simp [kept,hn,ha]
theorem kept_fin (k : Bool) (a : Sig) (l : List Sig) :
    (kept k a l).toFinset = if k then insert a l.toFinset else l.toFinset := by
  cases k <;> simp [kept]
theorem list_run {u} {T : Sig} {k S} (h : Live u T k S) (v : List Sig)
    (hv : v.Nodup) (eqv : v.toFinset = S) : Run u (observe T) k (v.map observe) := by
  classical
  induction h using Live.ind generalizing v with
  | stop hp =>
    have eq : [T].Perm v := by
      apply List.perm_of_nodup_nodup_toFinset_eq (by simp) hv
      simp [eqv]
    exact Run.perm (eq.map _) Run.stop
  | @binary k U a b d hd ha hb hab fresh _ ih =>
    let rest := ((U.erase a).erase b).toList
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let mid := kept kb b rest
    let tail := kept ka a mid
    have er : rest.toFinset = (U.erase a).erase b := by simp [rest]
    have ar : a ∉ rest := by simp [rest]
    have br : b ∉ rest := by simp [rest]
    have hr : rest.Nodup := Finset.nodup_toList _
    have bm := kept_nd kb b rest hr br
    have am : a ∉ mid := by cases h : kb <;> simp [mid,kept,h,hab,ar]
    have nd := kept_nd ka a mid bm am
    have ht : tail.toFinset = U := by
      change (kept ka a (kept kb b rest)).toFinset = U
      rw [kept_fin,kept_fin,er]
      ext j
      by_cases aa : a ∈ U <;> by_cases bb : b ∈ U <;> by_cases aj : j=a <;>
        by_cases bj : j=b <;> simp_all [ka,kb]
    have hf : bin d a b ∉ tail := by
      intro hz
      exact fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ht ▸ List.mem_toFinset.mpr hz)))
    have progress := ih (bin d a b::tail) (List.nodup_cons.mpr ⟨hf,nd⟩) (by simp [ht])
    change Run _ _ _ ((bin d a b::kept ka a (kept kb b rest)).map observe) at progress
    rw [List.map_cons,map_kept,map_kept,obs_bin] at progress
    have perm : (a::b::rest).Perm v := by
      apply List.perm_of_nodup_nodup_toFinset_eq (by simp [hab,ar,br,hr]) hv
      ext j
      by_cases ja : j=a <;> by_cases jb : j=b <;> simp_all
    exact Run.perm (perm.map _) (Run.two d hd ka kb progress)
theorem table_inv (f : Wire Row) : table (inv f) = neg (table f) := by
  rw [←table_observe (neg (table f)),obs_neg,observe_table]
theorem table_prime (d : Bool) (f g : Wire Row) :
    table (combine d f g) = prime d (table f) (table g) := by
  apply bit_ext
  intro r
  rw [bit_table,bit_prime,bit_table,bit_table]
  cases d <;> rfl
theorem available_rep {u} {bank : List (Wire Row)} {a} (h : Available u bank a) :
    Repr u ((bank.map table).map (nrm u)) (table a) := by
  rcases h with hm | ⟨b,rfl⟩ | ⟨rfl,hm⟩
  · exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hm))
  · apply repr_const
    cases b
    · exact Or.inl (bit_ext fun i => (bit_table _ i).trans (bit_zero i).symm)
    · exact Or.inr (bit_ext fun i => (bit_table _ i).trans (bit_one i).symm)
  · have := table_inv a
    refine Or.inl ?_
    rw [←nrm_neg,←this]
    exact List.mem_map_of_mem (List.mem_map_of_mem hm)
theorem reach_live_sub {u} {roots : List (Wire Row)} {p bank}
    (h : Reach u roots p bank) {T k S} (run : Live u T k S)
    (sub : ∀ a ∈ S, a ∈ (bank.map table).map (nrm u)) :
    ∃ l V, l ≤ p+k ∧ Live u T l V ∧ ∀ a ∈ V, a ∈ (roots.map table).map (nrm u) := by
  induction h using Reach.ind generalizing k S with
  | start => exact ⟨k,S,by omega,run,sub⟩
  | @two p bank a b d h ha hb ih =>
    rw [List.map_cons,List.map_cons,table_prime] at sub
    have rep := prime_rep d (available_rep ha) (available_rep hb)
    obtain ⟨k',S',hk,run',sub'⟩ := pull_gate (c:=1) run (rep.imp id (fun h => ⟨rfl,h⟩))
      (fun a hm => by simpa [or_comm] using sub a hm)
    obtain ⟨l,V,hl,hr,hs⟩ := ih run' sub'
    exact ⟨l,V,by omega,hr,hs⟩
def plainWord (a : Sig) : Bool := !(bit 0 a)
theorem nrm_map {u} {w : List Sig} (h : w.all plainWord=true) : w.map (nrm u)=w := by
  have e : w.map (nrm u) = w.map id := by
    apply List.map_congr_left
    intro a ha
    exact nrm_id (by simpa [plainWord] using List.all_eq_true.mp h a ha)
  rw [e,List.map_id]
theorem reach_live {u} {roots : List Sig} {p bank T} (hp : proper T) (nT : plainWord T=true) (nR : roots.all plainWord=true)
    (h : Reach u (roots.map observe) p bank) (hit : Available u bank (observe T)) :
    ∃ k S, k ≤ p ∧ Live u T k S ∧ ∀ a ∈ S, a ∈ roots := by
  have hm := available_rep hit
  rw [table_observe] at hm
  unfold Repr at hm
  rw [nrm_id (by simpa [plainWord] using nT)] at hm
  have mem := hm.resolve_right (fun hn => hn hp)
  obtain ⟨l,V,hl,hr,hs⟩ := reach_live_sub h (Live.stop hp) (by simpa using mem)
  refine ⟨l,V,by omega,hr,?_⟩
  have e : (roots.map observe).map table = roots := by simp [List.map_map,Function.comp_def,table_observe]
  rw [e,nrm_map nR] at hs
  exact hs
theorem live_row_difference {u T k S} (h : Live u T k S) {r s : Row}
    (diff : bit r T ≠ bit s T) : ∃ a ∈ S, bit r a ≠ bit s a := by
  induction h using Live.ind with
  | stop hp => exact ⟨_,by simp,diff⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v,hv,hd⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · by_cases aeq : bit r a = bit s a
      · refine ⟨b,by simp,?_⟩
        intro beq
        exact hd (by rw [bit_bin,bit_bin,aeq,beq])
      · exact ⟨a,by simp,aeq⟩
    · exact ⟨v,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu),hd⟩
theorem raw_required {u T k S} (h : Live u T k S) (roots : List Sig) (a : Sig)
    (sub : ∀ v ∈ S, v ∈ roots) (r s : Row) (diff : bit r T ≠ bit s T)
    (isolated : ∀ v ∈ roots, v ≠ a → bit r v = bit s v) : a ∈ S := by
  obtain ⟨v,hv,hd⟩ := live_row_difference h diff
  by_cases veq : v=a
  · simpa [veq] using hv
  · exact False.elim (hd (isolated v (sub v hv) veq))
theorem mono_row_difference {u T k S} (h : Live u T k S) (none : u=false) {r s : Row}
    (pos : bit r T = true) (negRow : bit s T = false) :
    ∃ a ∈ S, bit r a = true ∧ bit s a = false := by
  induction h using Live.ind with
  | stop hp => exact ⟨_,by simp,pos,negRow⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v,hv,hp,hn⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · rw [bit_bin] at hp hn
      subst none
      rcases allowed_four hd with rfl | rfl | ⟨h,_⟩ | ⟨h,_⟩
      · cases p : bit r a <;> cases q : bit s a <;> cases u : bit r b <;> cases z : bit s b <;> simp_all
      · cases p : bit r a <;> cases q : bit s a <;> cases u : bit r b <;> cases z : bit s b <;> simp_all
      · exact Bool.noConfusion h
      · exact Bool.noConfusion h
    · exact ⟨v,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu),hp,hn⟩
def Lower (u : Bool) (roots : List Sig) (T : Sig) (L : Nat) : Prop :=
  ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (observe T) → L ≤ p
def Impossible (u : Bool) (T : Sig) (cap : Nat) (S : Finset Sig) : Prop :=
  ∀ k, k ≤ cap → ¬Live u T k S
def Essential (T : Sig) (roots : List Sig) (a : Sig) : Prop :=
  ∃ r s : Row, bit r T ≠ bit s T ∧ ∀ v ∈ roots, v ≠ a → bit r v = bit s v
theorem lower_impossible {u roots T L} (hp : proper T) (nT : plainWord T=true) (nR : roots.all plainWord=true)
    (essential : ∀ a ∈ roots, Essential T roots a)
    (noRun : Impossible u T L roots.toFinset) : Lower u roots T (L+1) := by
  intro p bank h ha
  obtain ⟨k,S,hk,run,hs⟩ := reach_live hp nT nR h ha
  have he : roots.toFinset = S := by
    ext a
    rw [List.mem_toFinset]
    refine ⟨fun hm => ?_,hs a⟩
    obtain ⟨r,s,hd,iso⟩ := essential _ hm
    exact raw_required run roots a hs r s hd iso
  by_contra! small
  exact noRun k (by omega) (he.symm ▸ run)
theorem observe_proper {v : Sig} (hv : proper v) : ¬Constant (observe v) := by
  rintro ⟨b,h⟩
  have hr : Repr false [] v := by
    apply repr_const
    cases b
    · exact Or.inl (bit_ext fun i => (congrFun h i).trans (bit_zero i).symm)
    · exact Or.inr (bit_ext fun i => (congrFun h i).trans (bit_one i).symm)
  have hr' : represented [] v := hr
  exact (hr'.resolve_left (by simp)) hv
def childTwo (ws : List Sig) (a b : Sig) (d : Nat) (ka kb : Bool) : List Sig :=
  bin d a b :: kept ka a (kept kb b ((ws.erase a).erase b))
theorem erase_fin {l : List Sig} (h : l.Nodup) (a : Sig) : (l.erase a).toFinset = l.toFinset.erase a := by
  ext x
  simp [h.mem_erase_iff]
theorem enum_step {u} {T : Sig} {cap : Nat} {ws : List Sig} (hn : ws.Nodup) (out : T ∉ ws)
    (twoStep : ∀ a ∈ ws, ∀ b ∈ ws, ∀ d, allowed u d → ∀ ka kb, a ≠ b → bin d a b ∉ ws →
      proper (bin d a b) → (childTwo ws a b d ka kb).length ≤ cap →
      Impossible u T (cap-1) (childTwo ws a b d ka kb).toFinset) :
    Impossible u T cap ws.toFinset := by
  classical
  intro k hk h
  generalize he : ws.toFinset = S at h
  induction h using Live.ind with
  | stop hp =>
    have mem : T ∈ ws.toFinset := he.symm ▸ Finset.mem_singleton_self _
    exact out (List.mem_toFinset.mp mem)
  | @binary k U a b d hd ha hb hab hf tail _ =>
    have am : a ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_self _ _)
    have bm : b ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have fresh : bin d a b ∉ ws := fun h => hf (he ▸ List.mem_toFinset.mpr h)
    have hz := live_proper tail _ (Finset.mem_insert_self _ _)
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let rest := (ws.erase a).erase b
    have er : rest.toFinset = (ws.toFinset.erase a).erase b := by
      rw [show rest=(ws.erase a).erase b by rfl,erase_fin (hn.erase _) b,
        erase_fin hn a]
    have ke : (kept ka a (kept kb b rest)).toFinset = U := by
      rw [kept_fin,kept_fin,er,he]
      ext j
      by_cases aa : a ∈ U <;> by_cases bb : b ∈ U <;> by_cases ja : j=a <;>
        by_cases jb : j=b <;> simp_all [ka,kb]
    have rn : rest.Nodup := (hn.erase _).erase _
    have ar : a ∉ rest := fun h => (hn.not_mem_erase) (List.mem_of_mem_erase h)
    have br : b ∉ rest := (hn.erase a).not_mem_erase
    have nk := kept_nd kb b rest rn br
    have ax : a ∉ kept kb b rest := by cases kb <;> simp [kept,ar,hab]
    have nd : (childTwo ws a b d ka kb).Nodup := by
      refine List.nodup_cons.mpr ⟨?_,kept_nd ka a _ nk ax⟩
      intro h
      exact hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ke ▸ List.mem_toFinset.mpr h)))
    have eq : (childTwo ws a b d ka kb).toFinset = insert (bin d a b) U := by
      change (bin d a b::kept ka a (kept kb b rest)).toFinset = _
      simp [ke]
    have sc := live_size tail
    have len : (childTwo ws a b d ka kb).length ≤ cap := by
      rw [←List.toFinset_card_of_nodup nd,eq]
      omega
    exact twoStep a am b bm d hd ka kb hab fresh hz len k (by omega) (eq.symm ▸ tail)
def column {n} (oriented : Bool) (s : BitVec n × BitVec n) : BitVec n :=
  if oriented then s.1 &&& ~~~s.2 else s.1 ^^^ s.2
def covered {n} (oriented : Bool) (sig : Sig → BitVec n × BitVec n) : List Sig → BitVec n
  | [] => 0
  | a::ws => column oriented (sig a) ||| covered oriented sig ws
def Slice (u : Bool) (raw : List Sig) (T d : Sig) (L : Nat) : Prop :=
  ∃ (f : Row → Row) (roots : List Sig), (∀ r, bit (f r) d = true) ∧
    (∀ a ∈ raw, Available u (roots.map observe) (restrictRows f (observe a))) ∧
    ¬Constant (restrictRows f (observe T)) ∧
    ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (restrictRows f (observe T)) → L ≤ p
def W (a : Nat) : Sig := BitVec.ofNat 128 a
def full : Nat := 0xffffffffffffffffffffffffffffffff
def xN : Nat → Nat
  | 0 => 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
  | 1 => 0xcccccccccccccccccccccccccccccccc
  | 2 => 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
  | 3 => 0xff00ff00ff00ff00ff00ff00ff00ff00
  | 4 => 0xffff0000ffff0000ffff0000ffff0000
  | 5 => 0xffffffff00000000ffffffff00000000
  | _ => 0xffffffffffffffff0000000000000000
def nb (o a b : Nat) : Nat :=
  bif Nat.beq o 0 then Nat.land a b else bif Nat.beq o 1 then Nat.lor a b else
    bif Nat.beq o 2 then Nat.xor a (Nat.land a b) else Nat.xor b (Nat.land a b)
theorem bit_W (r : Row) (a : Nat) : bit r (W a) = a.testBit r.val := by
  unfold bit W
  rw [BitVec.getLsbD_ofNat]
  simp [r.isLt]
theorem tb_land (a b i : Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := Nat.testBit_and ..
theorem tb_lor (a b i : Nat) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) := Nat.testBit_or ..
theorem tb_xor (a b i : Nat) : (Nat.xor a b).testBit i = (a.testBit i ^^ b.testBit i) := Nat.testBit_xor ..
theorem nbeq {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases e : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true e) h
theorem W_nb (o a b : Nat) : W (nb o a b) = bin o (W a) (W b) := by
  apply bit_ext
  intro r
  rw [bit_bin,bit_W,bit_W,bit_W]
  by_cases h0 : o = 0
  · subst h0
    exact tb_land a b _
  by_cases h1 : o = 1
  · subst h1
    exact tb_lor a b _
  by_cases h2 : o = 2
  · subst h2
    change (Nat.xor a (Nat.land a b)).testBit r.val = _
    rw [tb_xor,tb_land]
    cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
  · unfold nb
    rw [nbeq h0,nbeq h1,nbeq h2,ite_eq_right h0,ite_eq_right h1,ite_eq_right h2]
    change (Nat.xor b (Nat.land a b)).testBit r.val = _
    rw [tb_xor,tb_land]
    cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
theorem bin_four (u : Bool) (o : Nat) (h : (u || Nat.blt o 2) = true) : ∃ e, allowed u e ∧ ∀ a b, bin o a b = bin e a b := by
  cases u
  · refine ⟨o,Or.inl ?_,fun _ _ => rfl⟩
    simpa only [Bool.false_or,Nat.blt_eq] using h
  · by_cases h : o < 4
    · exact ⟨o,Or.inr ⟨rfl,h⟩,fun _ _ => rfl⟩
    · refine ⟨3,Or.inr ⟨rfl,by omega⟩,fun a b => ?_⟩
      have h0 : o ≠ 0 := by omega
      have h1 : o ≠ 1 := by omega
      have h2 : o ≠ 2 := by omega
      simp [bin,h0,h1,h2]
theorem W_full : W full = one := by
  apply bit_ext
  intro r
  rw [bit_W,bit_one]
  revert r
  decide +kernel
theorem W_inj {a b : Nat} (ha : a < 2^128) (hb : b < 2^128) (h : W a = W b) : a = b := by
  have := congrArg BitVec.toNat h
  simpa only [W,BitVec.toNat_ofNat,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] using this
def rootsW (R : List Nat) : List Sig := R.map fun i => W (xN i)
def LowN (u : Bool) (R : List Nat) (T L : Nat) : Prop := Lower u (rootsW R) (W T) L
abbrev SliceD := Nat × Nat × List Nat
def SliceN (u : Bool) (R : List Nat) (T : Nat) (s : SliceD) : Prop :=
  Slice u (rootsW R) (W T) (W s.1) s.2.1 ∧ ∀ v ∈ s.2.2, v ∈ R
def baseOK (T : Nat) (R : List Nat) (E : List (Nat × Nat × Nat)) : Bool :=
  decide (T < 2^128) && !(T.testBit 0) && (E.map Prod.fst == R) && !R.isEmpty && decide (rootsW R).Nodup &&
  R.all (fun i => !((xN i).testBit 0)) &&
  E.all (fun e => decide (e.2.1 < 128) && decide (e.2.2 < 128) && (T.testBit e.2.1 != T.testBit e.2.2) &&
    R.all (fun i => i == e.1 || (xN i).testBit e.2.1 == (xN i).testBit e.2.2))
abbrev BaseP (T : Nat) (R : List Nat) : Prop :=
  T < 2^128 ∧ plainWord (W T) = true ∧ (rootsW R).Nodup ∧ (rootsW R).all plainWord = true ∧
  (∀ a ∈ rootsW R, Essential (W T) (rootsW R) a) ∧ proper (W T)
theorem BaseP.lt {T R} (h : BaseP T R) : T < 2^128 := h.1
theorem BaseP.plain {T R} (h : BaseP T R) : plainWord (W T) = true := h.2.1
theorem BaseP.nodup {T R} (h : BaseP T R) : (rootsW R).Nodup := h.2.2.1
theorem BaseP.plainR {T R} (h : BaseP T R) : (rootsW R).all plainWord = true := h.2.2.2.1
theorem BaseP.ess {T R} (h : BaseP T R) : ∀ a ∈ rootsW R, Essential (W T) (rootsW R) a := h.2.2.2.2.1
theorem BaseP.prop {T R} (h : BaseP T R) : proper (W T) := h.2.2.2.2.2
theorem baseOK_ok {T R E} (h : baseOK T R E = true) : BaseP T R := by
  simp only [baseOK,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,Bool.not_eq_true',List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hT,h0⟩,hE⟩,hne⟩,nd⟩,pr⟩,he⟩ := h
  have ess : ∀ a ∈ rootsW R, Essential (W T) (rootsW R) a := by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    rw [←hE] at hi
    obtain ⟨e,hem,rfl⟩ := List.mem_map.mp hi
    obtain ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩ := he e hem
    refine ⟨⟨e.2.1,h1⟩,⟨e.2.2,h2⟩,?_,?_⟩
    · rw [bit_W,bit_W]
      simpa using h3
    · intro v hv hne
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hv
      rw [bit_W,bit_W]
      have := h4 j hj
      simp only [Bool.or_eq_true,beq_iff_eq] at this
      rcases this with rfl | this
      · exact absurd rfl hne
      · exact this
  refine ⟨hT,?_,nd,?_,ess,?_⟩
  · have : bit 0 (W T) = false := (bit_W 0 T).trans h0
    simp [plainWord,this]
  · rw [List.all_eq_true]
    intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    have : bit 0 (W (xN i)) = false := (bit_W 0 _).trans (by simpa using pr i hi)
    simp [plainWord,this]
  · cases R with
    | nil => simp at hne
    | cons i R =>
      obtain ⟨r,s,hd,_⟩ := ess (W (xN i)) (by simp [rootsW])
      constructor
      · intro hh
        rw [hh,bit_zero,bit_zero] at hd
        exact hd rfl
      · intro hh
        rw [hh,bit_one,bit_one] at hd
        exact hd rfl
theorem lowOf {u T R E K} (hB : baseOK T R E = true) (h : Impossible u (W T) K (rootsW R).toFinset) :
    LowN u R T (K+1) := by
  have b := baseOK_ok hB
  exact lower_impossible b.prop b.plain b.plainR b.ess h
theorem lowCount {u T R E K} (hB : baseOK T R E = true) (h : K + 2 ≤ R.length) : LowN u R T (K+1) := by
  apply lowOf hB
  intro k hk run
  have b := baseOK_ok hB
  have := live_size run
  rw [List.toFinset_card_of_nodup b.nodup,rootsW,List.length_map] at this
  omega
def rowOf : List Nat → Nat → Nat → Nat
  | [],w,_ => w
  | v::vs,w,r => rowOf vs (w + ((r % 2) <<< v)) (r / 2)
def sliceChk (R : List Nat) (T : Nat) (R' : List Nat) (G d : Nat) (vs : List Nat) (w : Nat) : Bool :=
  vs.all (fun v => R.contains v) &&
  (List.range 128).all (fun r => let q := rowOf vs w r
    Nat.blt q 128 && d.testBit q && (T.testBit q == G.testBit r)) &&
  R.all (fun i => (List.range 128).all (fun r => !((xN i).testBit (rowOf vs w r))) ||
    (List.range 128).all (fun r => (xN i).testBit (rowOf vs w r)) ||
    R'.any (fun j => (List.range 128).all (fun r => (xN i).testBit (rowOf vs w r) == (xN j).testBit r)))
theorem mkSlice {u R T E R' G E' d L vs w} (_hB : baseOK T R E = true) (hB' : baseOK G R' E' = true)
    (hL : LowN u R' G L) (h : sliceChk R T R' G d vs w = true) : SliceN u R T (d,L,vs) := by
  have b' := baseOK_ok hB'
  simp only [sliceChk,Bool.and_eq_true,List.all_eq_true,List.mem_range,Bool.or_eq_true,beq_iff_eq,
    Bool.not_eq_true',List.any_eq_true,Nat.blt_eq,List.contains_eq_mem,decide_eq_true_eq] at h
  obtain ⟨⟨hv,hr⟩,hR⟩ := h
  let f : Row → Row := fun r => ⟨rowOf vs w r.val,(hr r.val r.isLt).1.1⟩
  have fe (r : Row) (a : Nat) : bit (f r) (W a) = a.testBit (rowOf vs w r.val) := bit_W _ _
  have obs : restrictRows f (observe (W T)) = observe (W G) := by
    funext r
    change bit (f r) (W T) = bit r (W G)
    rw [fe,bit_W]
    exact (hr r.val r.isLt).2
  refine ⟨⟨f,rootsW R',?_,?_,?_,?_⟩,hv⟩
  · intro r
    rw [fe]
    exact (hr r.val r.isLt).1.2
  · intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    rcases hR i hi with (h | h) | ⟨j,hj,h⟩
    · refine Or.inr (Or.inl ⟨false,funext fun r => ?_⟩)
      exact (fe r _).trans (h r.val r.isLt)
    · refine Or.inr (Or.inl ⟨true,funext fun r => ?_⟩)
      exact (fe r _).trans (h r.val r.isLt)
    · have e : restrictRows f (observe (W (xN i))) = observe (W (xN j)) := by
        funext r
        exact (fe r _).trans ((h r.val r.isLt).trans (bit_W r _).symm)
      rw [e]
      exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hj))
  · rw [obs]
    exact observe_proper b'.prop
  · rw [obs]
    exact hL
def sliceChkN (R : List Nat) (T : Nat) (R' : List Nat) (G d : Nat) (vs : List Nat) (w : Nat) : Bool :=
  vs.all (fun v => R.contains v) &&
  (List.range 128).all (fun r => let q := rowOf vs w r
    Nat.blt q 128 && d.testBit q && (T.testBit q == !(G.testBit r))) &&
  R.all (fun i => (List.range 128).all (fun r => !((xN i).testBit (rowOf vs w r))) ||
    (List.range 128).all (fun r => (xN i).testBit (rowOf vs w r)) ||
    R'.any (fun j => (List.range 128).all (fun r => (xN i).testBit (rowOf vs w r) == (xN j).testBit r)))
theorem available_of_inv {S : Type} {bank : List (Wire S)} {a : Wire S} (h : Available true bank (inv a)) :
    Available true bank a := by
  rcases h with h | h | ⟨_,h⟩
  · exact Or.inr (Or.inr ⟨rfl,h⟩)
  · exact Or.inr (Or.inl (inv_inv' a ▸ inv_constant h))
  · rw [inv_inv'] at h
    exact Or.inl h
theorem mkSliceN {R T E R' G E' d L vs w} (_hB : baseOK T R E = true) (hB' : baseOK G R' E' = true)
    (hL : LowN true R' G L) (h : sliceChkN R T R' G d vs w = true) : SliceN true R T (d,L,vs) := by
  have b' := baseOK_ok hB'
  simp only [sliceChkN,Bool.and_eq_true,List.all_eq_true,List.mem_range,Bool.or_eq_true,beq_iff_eq,
    Bool.not_eq_true',List.any_eq_true,Nat.blt_eq,List.contains_eq_mem,decide_eq_true_eq] at h
  obtain ⟨⟨hv,hr⟩,hR⟩ := h
  let f : Row → Row := fun r => ⟨rowOf vs w r.val,(hr r.val r.isLt).1.1⟩
  have fe (r : Row) (a : Nat) : bit (f r) (W a) = a.testBit (rowOf vs w r.val) := bit_W _ _
  have obs : restrictRows f (observe (W T)) = inv (observe (W G)) := by
    funext r
    change bit (f r) (W T) = !(bit r (W G))
    rw [fe,bit_W]
    exact (hr r.val r.isLt).2
  refine ⟨⟨f,rootsW R',?_,?_,?_,?_⟩,hv⟩
  · intro r
    rw [fe]
    exact (hr r.val r.isLt).1.2
  · intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    rcases hR i hi with (h | h) | ⟨j,hj,h⟩
    · refine Or.inr (Or.inl ⟨false,funext fun r => ?_⟩)
      exact (fe r _).trans (h r.val r.isLt)
    · refine Or.inr (Or.inl ⟨true,funext fun r => ?_⟩)
      exact (fe r _).trans (h r.val r.isLt)
    · have e : restrictRows f (observe (W (xN i))) = observe (W (xN j)) := by
        funext r
        exact (fe r _).trans ((h r.val r.isLt).trans (bit_W r _).symm)
      rw [e]
      exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hj))
  · rw [obs]
    intro hc
    exact observe_proper b'.prop (inv_inv' (observe (W G)) ▸ inv_constant hc)
  · rw [obs]
    intro p bank hp ha
    exact hL p bank hp (available_of_inv ha)
def opOK (u : Bool) (o : Nat) : Bool := u || Nat.blt o 2
def av (u : Bool) (d : Nat) (P : List Nat) (v : Nat) : Bool :=
  let m := Nat.land v d
  Nat.beq m 0 || Nat.beq m d || (bif u then P.any (fun x => Nat.beq x m || Nat.beq x (Nat.xor d m)) else P.any (Nat.beq m))
def cn (d v : Nat) : Nat :=
  let m := Nat.land v d
  bif Nat.beq m 0 || Nat.beq m d then 1 else 0
def sumc (d : Nat) : List Nat → Nat
  | [] => 0
  | v::l => Nat.add (cn d v) (sumc d l)
def mkPool (u : Bool) (P : List Nat) : List (Nat × Nat × Nat) → List Nat
  | [] => P
  | c::cs => mkPool u (bif opOK u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) cs
def initPool (d : Nat) (vs : List Nat) : List Nat := vs.map fun v => Nat.land (xN v) d
abbrev RF (f : Row → Row) (v : Nat) : Wire Row := restrictRows f (observe (W v))
def PS (u : Bool) (f : Row → Row) (bank : List (Wire Row)) (P : List Nat) : Prop :=
  ∀ v ∈ P, Available u bank (RF f v)
theorem rf_apply (f : Row → Row) (v : Nat) (r : Row) : RF f v r = v.testBit (f r).val := bit_W _ _
theorem rf_land {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (v : Nat) :
    RF f (Nat.land v d) = RF f v := by
  funext r
  have h := dom r
  rw [bit_W] at h
  rw [rf_apply,rf_apply]
  have : (Nat.land v d).testBit (f r).val = (v.testBit (f r).val && d.testBit (f r).val) := Nat.testBit_and ..
  rw [this,h,Bool.and_true]
theorem rf_zero {f : Row → Row} : RF f 0 = fun _ => false := by
  funext r
  rw [rf_apply]
  exact Nat.zero_testBit _
theorem rf_dom {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) : RF f d = fun _ => true := by
  funext r
  exact dom r
theorem rf_xor {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (m : Nat) :
    RF f (Nat.xor d m) = inv (RF f m) := by
  funext r
  have h := dom r
  rw [bit_W] at h
  change RF f (Nat.xor d m) r = !(RF f m r)
  rw [rf_apply,rf_apply]
  have : (Nat.xor d m).testBit (f r).val = ((d.testBit (f r).val) ^^ (m.testBit (f r).val)) := Nat.testBit_xor ..
  rw [this,h,Bool.true_xor]
theorem cn_ok {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (v : Nat) : cn d v ≤ cost (RF f v) := by
  change (bif (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d) then 1 else 0) ≤ _
  cases h : (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d)
  · exact Nat.zero_le _
  · have c : Constant (RF f v) := by
      rw [←rf_land dom v]
      rw [Bool.or_eq_true] at h
      rcases h with h | h
      · rw [Nat.eq_of_beq_eq_true h,rf_zero]
        exact ⟨false,rfl⟩
      · rw [Nat.eq_of_beq_eq_true h,rf_dom dom]
        exact ⟨true,rfl⟩
    rw [cost,ite_eq_left c]
    exact Nat.le_refl 1
theorem av_ok {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P v} (hP : PS u f bank P)
    (h : av u d P v = true) : Available u bank (RF f v) := by
  rw [←rf_land dom v]
  cases u
  · simp only [av,Bool.cond_false,Bool.or_eq_true,List.any_eq_true] at h
    rcases h with (h | h) | ⟨x,hx,h⟩
    · rw [Nat.eq_of_beq_eq_true h,rf_zero]; exact Or.inr (Or.inl ⟨false,rfl⟩)
    · rw [Nat.eq_of_beq_eq_true h,rf_dom dom]; exact Or.inr (Or.inl ⟨true,rfl⟩)
    · rw [Nat.eq_of_beq_eq_true h]; exact hP x hx
  · simp only [av,Bool.cond_true,Bool.or_eq_true,List.any_eq_true] at h
    rcases h with (h | h) | ⟨x,hx,h | h⟩
    · rw [Nat.eq_of_beq_eq_true h,rf_zero]; exact Or.inr (Or.inl ⟨false,rfl⟩)
    · rw [Nat.eq_of_beq_eq_true h,rf_dom dom]; exact Or.inr (Or.inl ⟨true,rfl⟩)
    · rw [←Nat.eq_of_beq_eq_true h]; exact hP x hx
    · have e := hP x hx
      rw [Nat.eq_of_beq_eq_true h,rf_xor dom] at e
      have e' := avail_inv rfl e
      rwa [inv_inv'] at e'
theorem pay_nb {u} {f : Row → Row} {roots bank p P} (o a b : Nat) (ho : opOK u o = true) (hr : Reach u roots p bank) (hP : PS u f bank P)
    (ha : Available u bank (RF f a)) (hb : Available u bank (RF f b)) :
    ∃ next, Reach u roots (p+1) next ∧ PS u f next P ∧ Available u next (RF f (nb o a b)) ∧
      ∀ v, Available u bank v → Available u next v := by
  obtain ⟨e,he,heq⟩ := bin_four u o ho
  have hn : RF f (nb o a b) = comb e (RF f a) (RF f b) := by
    unfold RF
    rw [W_nb,heq,obs_bin,restrict_comb]
  obtain ⟨op,x,y,e1,hx,hy,_,_⟩ := comb_prime (d:=e) he ha hb
  refine ⟨_,Reach.two op hr hx hy,fun v hv => available_cons _ (hP v hv),?_,fun v hv => available_cons _ hv⟩
  rw [hn,e1]
  exact Or.inl (by simp)
theorem getD_ps {u} {f : Row → Row} {bank P} (hP : PS u f bank P) (i : Nat) : Available u bank (RF f (P.getD i 0)) := by
  rw [List.getD_eq_getElem?_getD]
  cases h : P[i]? with
  | none => exact Or.inr (Or.inl ⟨false,rf_zero⟩)
  | some a => exact hP a (List.mem_of_getElem? h)
theorem mkPool_ok {u} {f : Row → Row} {roots} (cs : List (Nat × Nat × Nat)) {bank p P} (hr : Reach u roots p bank)
    (hP : PS u f bank P) : ∃ next, Reach u roots (p+cs.length) next ∧ PS u f next (mkPool u P cs) := by
  induction cs generalizing bank p P with
  | nil => exact ⟨bank,hr,hP⟩
  | cons c cs ih =>
    have big : ∃ next, Reach u roots (p+1) next ∧ PS u f next (bif opOK u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) := by
      cases ho : opOK u c.1
      · refine ⟨_,Reach.two false hr (Or.inr (Or.inl ⟨false,rfl⟩)) (Or.inr (Or.inl ⟨false,rfl⟩)),fun v hv => available_cons _ (hP v hv)⟩
      · obtain ⟨next,h1,h2,h3,_⟩ := pay_nb c.1 _ _ ho hr hP (getD_ps hP c.2.1) (getD_ps hP c.2.2)
        refine ⟨next,h1,?_⟩
        intro v hv
        rw [Bool.cond_true] at hv
        rcases List.mem_append.mp hv with hv | hv
        · exact h2 v hv
        · rw [List.mem_singleton.mp hv]
          exact h3
    obtain ⟨next,h1,this⟩ := big
    obtain ⟨out,o1,o2⟩ := ih h1 this
    exact ⟨out,by rw [List.length_cons,show p+(cs.length+1) = p+1+cs.length by omega]; exact o1,o2⟩
abbrev CutV := Nat × Nat × Nat × List Nat
def keepB (u : Bool) (d : Nat) (P : List Nat) (ka : Bool) (a : Nat) : Bool := bif ka then av u d P a else true
def keepC (d : Nat) (ka : Bool) (a : Nat) : Nat := bif ka then cn d a else 0
def cutEval (u : Bool) (k : Nat) (rest : List Nat) (a b z : Nat) (ka kb : Bool) : CutV → Bool
  | (d, L, p, P) =>
    let kp := Nat.add k p
    Nat.blt kp (Nat.add L (Nat.add rest.length 3)) &&
    let sc := Nat.add L (Nat.add (Nat.add (sumc d rest) (cn d z)) (Nat.add (keepC d ka a) (keepC d kb b)))
    Nat.blt kp sc &&
    (bif av u d P z then true else Nat.blt (Nat.add kp 1) sc && av u d P a && av u d P b) &&
    keepB u d P ka a && keepB u d P kb b && rest.all (av u d P)
def same (u : Bool) (p : Nat × Nat) (v : Nat) : Bool :=
  bif u then Nat.testBit v p.1 == Nat.testBit v p.2 else !(Nat.testBit v p.1) || Nat.testBit v p.2
def sepEval (u : Bool) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (p : Nat × Nat) : Bool :=
  same u p z && (!ka || same u p a) && (!kb || same u p b) && rest.all (same u p)
def sepOK (T : Nat) (p : Nat × Nat) : Bool := Nat.blt p.1 128 && Nat.blt p.2 128 && T.testBit p.1 && !(T.testBit p.2)
def kidW (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Sig :=
  W z :: kept ka (W a) (kept kb (W b) (rest.map W))
theorem sumc_ok {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (l : List Nat) :
    sumc d l ≤ mass (l.map (RF f)) := by
  induction l with
  | nil => simp [sumc]
  | cons v l ih =>
    rw [List.map_cons,mass_cons]
    exact Nat.add_le_add (cn_ok dom v) ih
theorem mass_keep {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (ka : Bool) (a : Nat) (l : List (Wire Row)) :
    keepC d ka a + mass l ≤ mass (kept ka (RF f a) l) := by
  cases ka
  · simp [keepC,kept]
  · rw [kept,ite_eq_left rfl,mass_cons]
    exact Nat.add_le_add_right (cn_ok dom a) _
theorem kid_map (f : Row → Row) (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((kidW rest a b z ka kb).map observe).map (restrictRows f) =
      RF f z :: kept ka (RF f a) (kept kb (RF f b) (rest.map (RF f))) := by
  cases ka <;> cases kb <;> simp [kidW,kept,List.map_map,Function.comp_def,RF]
def CutP (u : Bool) (_R : List Nat) (T : Nat) (c : CutV) : Prop :=
  ∃ (f : Row → Row) (roots : List Sig) (bank : List (Wire Row)), (∀ r, bit (f r) (W c.1) = true) ∧
    ¬Constant (restrictRows f (observe (W T))) ∧ Reach u (roots.map observe) c.2.2.1 bank ∧ PS u f bank c.2.2.2 ∧
    ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (restrictRows f (observe (W T))) → c.2.1 ≤ p
theorem cut_sound {u R T c k rest a b o ka kb} (hc : CutP u R T c) (ho : opOK u o = true)
    (nd : (kidW rest a b (nb o a b) ka kb).Nodup)
    (h : cutEval u k rest a b (nb o a b) ka kb c = true) :
    Impossible u (W T) k (kidW rest a b (nb o a b) ka kb).toFinset := by
  rcases c with ⟨d,L,p,P⟩
  obtain ⟨f,roots,bank,dom,nc,hr,hP,lo⟩ := hc
  simp only [cutEval,Bool.and_eq_true,List.all_eq_true] at h
  obtain ⟨_,⟨⟨⟨⟨hkp,hzb⟩,h2⟩,h3⟩,h1⟩⟩ := h
  have key : ∃ q bank', Reach u (roots.map observe) q bank' ∧ PS u f bank' P ∧ Available u bank' (RF f (nb o a b)) ∧
      k + q < L + ((sumc d rest + cn d (nb o a b)) + (keepC d ka a + keepC d kb b)) := by
    cases hz : av u d P (nb o a b)
    · rw [hz,Bool.cond_false,Bool.and_eq_true,Bool.and_eq_true,Nat.blt_eq] at hzb
      obtain ⟨next,n1,n2,n3,_⟩ := pay_nb o a b ho hr hP (av_ok dom hP hzb.1.2) (av_ok dom hP hzb.2)
      exact ⟨_,next,n1,n2,n3,hzb.1.1⟩
    · exact ⟨_,bank,hr,hP,av_ok dom hP hz,Nat.blt_eq.mp hkp⟩
  obtain ⟨q,bank',r1,r2,r3,r4⟩ := key
  intro k' hk run
  have supp : supply u bank' (((kidW rest a b (nb o a b) ka kb).map observe).map (restrictRows f)) := by
    rw [kid_map]
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact r3
    have kb' : ∀ v ∈ kept kb (RF f b) (rest.map (RF f)), Available u bank' v := by
      intro v hv
      cases kb
      · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hv
        exact av_ok dom r2 (h1 x hx)
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact av_ok dom r2 h3
        · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hv
          exact av_ok dom r2 (h1 x hx)
    cases ka
    · exact kb' v hv
    · rcases List.mem_cons.mp hv with rfl | hv
      · exact av_ok dom r2 h2
      · exact kb' v hv
  have bound := projected_bound f (list_run run _ nd rfl) nc r1 supp lo
  rw [kid_map,mass_cons] at bound
  have m1 := mass_keep dom ka a (kept kb (RF f b) (rest.map (RF f)))
  have m2 := mass_keep dom kb b (rest.map (RF f))
  have m3 := sumc_ok dom rest
  have m4 := cn_ok dom (nb o a b)
  dsimp at *; omega
theorem kid_mem {rest : List Nat} {a b z : Nat} {ka kb : Bool} {v : Sig} (hv : v ∈ kidW rest a b z ka kb) :
    ∃ x, v = W x ∧ (x = z ∨ (ka = true ∧ x = a) ∨ (kb = true ∧ x = b) ∨ x ∈ rest) := by
  rcases List.mem_cons.mp hv with rfl | hv
  · exact ⟨z,rfl,Or.inl rfl⟩
  have low : ∀ v ∈ kept kb (W b) (rest.map W), ∃ x, v = W x ∧ ((kb = true ∧ x = b) ∨ x ∈ rest) := by
    intro v hv
    cases kb
    · obtain ⟨x,hx,e⟩ := List.mem_map.mp hv
      exact ⟨x,e.symm,Or.inr hx⟩
    · rcases List.mem_cons.mp hv with e | hv
      · exact ⟨b,e,Or.inl ⟨rfl,rfl⟩⟩
      · obtain ⟨x,hx,e⟩ := List.mem_map.mp hv
        exact ⟨x,e.symm,Or.inr hx⟩
  cases ka
  · obtain ⟨x,h1,h2⟩ := low v hv
    exact ⟨x,h1,Or.inr (Or.inr h2)⟩
  · rcases List.mem_cons.mp hv with e | hv
    · exact ⟨a,e,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩
    · obtain ⟨x,h1,h2⟩ := low v hv
      exact ⟨x,h1,Or.inr (Or.inr h2)⟩
theorem sep_sound {u T k rest a b o ka kb p} (hT : sepOK T p = true)
    (h : sepEval u rest a b (nb o a b) ka kb p = true) :
    Impossible u (W T) k (kidW rest a b (nb o a b) ka kb).toFinset := by
  simp only [sepOK,Bool.and_eq_true,Nat.blt_eq,Bool.not_eq_true'] at hT
  obtain ⟨⟨⟨p1,p2⟩,t1⟩,t2⟩ := hT
  simp only [sepEval,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',List.all_eq_true] at h
  obtain ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩ := h
  have all : ∀ v ∈ kidW rest a b (nb o a b) ka kb, ∃ x, v = W x ∧ same u p x = true := by
    intro v hv
    obtain ⟨x,rfl,hx⟩ := kid_mem hv
    refine ⟨x,rfl,?_⟩
    rcases hx with rfl | ⟨q,rfl⟩ | ⟨q,rfl⟩ | hx
    · exact h1
    · subst q; exact h2.resolve_left (by simp)
    · subst q; exact h3.resolve_left (by simp)
    · exact h4 x hx
  intro k' _ run
  cases u
  · obtain ⟨v,hv,hp,hn⟩ := mono_row_difference run rfl (r:=⟨p.1,p1⟩) (s:=⟨p.2,p2⟩) (by rw [bit_W]; exact t1) (by rw [bit_W]; exact t2)
    obtain ⟨x,rfl,hx⟩ := all v (List.mem_toFinset.mp hv)
    rw [bit_W] at hp hn
    simp only [same,Bool.cond_false,Bool.or_eq_true,Bool.not_eq_true'] at hx
    rcases hx with hx | hx
    · rw [hx] at hp; exact Bool.noConfusion hp
    · rw [hx] at hn; exact Bool.noConfusion hn
  · obtain ⟨v,hv,hne⟩ := live_row_difference run (r:=⟨p.1,p1⟩) (s:=⟨p.2,p2⟩) (by rw [bit_W,bit_W,t1,t2]; simp)
    obtain ⟨x,rfl,hx⟩ := all v (List.mem_toFinset.mp hv)
    apply hne
    rw [bit_W,bit_W]
    simpa only [same,Bool.cond_true,beq_iff_eq] using hx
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
  refine ⟨⟨fun v p n => v = T ∧ bit p T = true ∧ bit n T = false,?_,?_,?_,?_⟩⟩
  · intro p n hp hn
    exact ⟨T,rfl,hp,hn⟩
  · rintro v p n ⟨rfl,hp,hn⟩
    exact ⟨by simp,hp,hn⟩
  · rintro v w p n ⟨rfl,_⟩ ⟨rfl,_⟩
    rfl
  · rintro v p n p' n' ⟨rfl,hp,_⟩ ⟨_,_,hn⟩
    exact ⟨rfl,hp,hn⟩
theorem kwFork {T : Sig} {U : Finset Sig} {a b : Sig} {d : Nat} (d01 : d=0 ∨ d=1) (hab : a ≠ b) (ha : a ∉ U) (hb : b ∉ U)
    (hz : bin d a b ∉ U) (H : KWRooms (insert (bin d a b) U) T) : Nonempty (KWRooms (insert a (insert b U)) T) := by
  classical
  let z := bin d a b
  let own : Sig → Row → Row → Prop := fun v p n => (v ∈ U ∧ H.owns v p n) ∨
    (H.owns z p n ∧ v = (if d=0 then (if bit n a = false then a else b) else (if bit p a = true then a else b)))
  have pickU : ∀ (p n : Row), (if d=0 then (if bit n a = false then a else b) else (if bit p a = true then a else b)) ∉ U := by
    intro p n
    split <;> split <;> assumption
  refine ⟨⟨own,?_,?_,?_,?_⟩⟩
  · intro p n hp hn
    obtain ⟨v,hv⟩ := H.total p n hp hn
    rcases Finset.mem_insert.mp (H.valid hv).1 with e | hm
    · refine ⟨_,Or.inr ⟨?_,rfl⟩⟩
      rw [show v = z from e] at hv
      exact hv
    · exact ⟨v,Or.inl ⟨hm,hv⟩⟩
  · intro v p n h
    rcases h with ⟨hm,hv⟩ | ⟨hv,rfl⟩
    · exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm),(H.valid hv).2⟩
    · obtain ⟨_,hp,hn⟩ := H.valid hv
      change bit p (bin d a b) = true at hp
      change bit n (bin d a b) = false at hn
      rw [bit_bin] at hp hn
      rcases d01 with rfl | rfl
      · cases pa : bit p a <;> cases na : bit n a <;> cases pb : bit p b <;> cases nb' : bit n b <;> simp_all
      · cases pa : bit p a <;> cases na : bit n a <;> cases pb : bit p b <;> cases nb' : bit n b <;> simp_all
  · intro v w p n h1 h2
    rcases h1 with ⟨vU,hv⟩ | ⟨hv,rfl⟩ <;> rcases h2 with ⟨wU,hw⟩ | ⟨hw,rfl⟩
    · exact H.unique hv hw
    · exact absurd (show z ∈ U by rw [←H.unique hv hw]; exact vU) hz
    · exact absurd (show z ∈ U by rw [←H.unique hw hv]; exact wU) hz
    · rfl
  · intro v p n p' n' h1 h2
    rcases h1 with ⟨vU,hv⟩ | ⟨hv,e1⟩ <;> rcases h2 with ⟨wU,hw⟩ | ⟨hw,e2⟩
    · exact Or.inl ⟨vU,H.rect hv hw⟩
    · exact absurd (e2 ▸ vU) (pickU p' n')
    · exact absurd (e1 ▸ wU) (pickU p n)
    · refine Or.inr ⟨H.rect hv hw,?_⟩
      by_cases h : d=0
      · rw [ite_eq_left h] at e2 ⊢
        exact e2
      · rw [ite_eq_right h] at e1 ⊢
        exact e1
theorem kwTight {T : Sig} {k : Nat} {S : Finset Sig} (run : Live false T k S) (tight : S.card=k+1) :
    Nonempty (KWRooms S T) := by
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl,_⟩ := run
    exact kwLeaf T
  | succ k ih =>
    obtain ⟨U,a,b,d,hd,rfl,_,_,hab,hfresh,tail⟩ := run
    have fresh : bin d a b ∉ U := fun h => hfresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    have li := live_size tail
    rw [Finset.card_insert_of_notMem fresh] at li
    have le1 := Finset.card_insert_le a (insert b U)
    have le2 := Finset.card_insert_le b U
    have ha : a ∉ U := by
      intro h
      rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem h : a ∈ insert b U)] at tight
      omega
    have hb : b ∉ U := by
      intro h
      rw [Finset.insert_eq_of_mem h] at tight le1
      omega
    have eq : (insert (bin d a b) U).card=k+1 := by
      rw [Finset.card_insert_of_notMem fresh]
      omega
    obtain ⟨H⟩ := ih tail eq
    have d01 : d=0 ∨ d=1 := by
      rcases hd with h | ⟨h,_⟩
      · omega
      · exact Bool.noConfusion h
    exact kwFork d01 hab ha hb fresh H
def only (l : List Nat) (p n a : Nat) : Bool :=
  Nat.blt p 128 && Nat.blt n 128 && l.all (fun x => !(Nat.testBit x p) || Nat.testBit x n || Nat.beq x a)
abbrev KwD := Nat × Nat × Nat × Nat × Nat × Nat
def findW (l : List Nat) (p n : Nat) : Nat := (l.find? (fun x => Nat.testBit x p && !(Nat.testBit x n))).getD 0
def kwOK (T : Nat) (q : KwD) : Bool :=
  T.testBit q.1 && T.testBit q.2.2.2.1 && T.testBit q.2.2.2.2.2 && !(T.testBit q.2.1) && !(T.testBit q.2.2.1) && !(T.testBit q.2.2.2.2.1)
def kwList (l : List Nat) (q : KwD) : Bool :=
  let a := findW l q.1 q.2.2.1
  let b := findW l q.1 q.2.2.2.2.1
  only l q.1 q.2.2.1 a && only l q.2.2.2.1 q.2.1 a &&
  (bif Nat.beq q.1 q.2.2.2.2.2 && Nat.beq q.2.1 q.2.2.2.2.1 then !(Nat.testBit a q.1 && !(Nat.testBit a q.2.1))
   else only l q.1 q.2.2.2.2.1 b && only l q.2.2.2.2.2 q.2.1 b && !(Nat.beq a b))
theorem only_own {l : List Nat} {T p n a : Nat} (H : KWRooms ((l.map W).toFinset) (W T))
    (h : only l p n a = true) (tp : T.testBit p = true) (tn : T.testBit n = false) :
    ∃ (hp : p < 128) (hn : n < 128), H.owns (W a) ⟨p,hp⟩ ⟨n,hn⟩ := by
  simp only [only,Bool.and_eq_true,Nat.blt_eq,List.all_eq_true,Bool.or_eq_true,Bool.not_eq_true'] at h
  obtain ⟨⟨hp,hn⟩,hl⟩ := h
  refine ⟨hp,hn,?_⟩
  obtain ⟨v,hv⟩ := H.total ⟨p,hp⟩ ⟨n,hn⟩ (by rw [bit_W]; exact tp) (by rw [bit_W]; exact tn)
  obtain ⟨hm,h1,h2⟩ := H.valid hv
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
  rw [bit_W] at h1 h2
  rcases hl x hx with (h | h) | h
  · rw [h] at h1; exact Bool.noConfusion h1
  · rw [h] at h2; exact Bool.noConfusion h2
  · rw [Nat.eq_of_beq_eq_true h] at hv
    exact hv
theorem kw_sound {T k : Nat} {l : List Nat} (nd : (l.map W).Nodup) (size : l.length = k+1) (lt : ∀ x ∈ l, x < 2^128) (q : KwD)
    (hT : kwOK T q = true) (h : kwList l q = true) : Impossible false (W T) k (l.map W).toFinset := by
  intro k' hk run
  have lb := live_size run
  rw [List.toFinset_card_of_nodup nd,List.length_map] at lb
  obtain ⟨H⟩ := kwTight run (by rw [List.toFinset_card_of_nodup nd,List.length_map]; omega)
  simp only [kwOK,Bool.and_eq_true,Bool.not_eq_true'] at hT
  obtain ⟨⟨⟨⟨⟨t1,t2⟩,t3⟩,t4⟩,t5⟩,t6⟩ := hT
  simp only [kwList,Bool.and_eq_true] at h
  obtain ⟨⟨h1,h2⟩,h3⟩ := h
  obtain ⟨hp,hna,o1⟩ := only_own H h1 t1 t5
  obtain ⟨hpa,hn,o2⟩ := only_own H h2 t2 t4
  have own := H.rect o1 o2
  cases hc : (Nat.beq q.1 q.2.2.2.2.2 && Nat.beq q.2.1 q.2.2.2.2.1)
  · rw [hc,Bool.cond_false] at h3
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at h3
    obtain ⟨⟨h4,h5⟩,h6⟩ := h3
    obtain ⟨_,hnb,o3⟩ := only_own H h4 t1 t6
    obtain ⟨hpb,_,o4⟩ := only_own H h5 t3 t4
    have own' := H.rect o3 o4
    have ee := H.unique own own'
    have mem : ∀ {a : Nat}, W a ∈ (l.map W).toFinset → ∃ x ∈ l, W x = W a := by
      intro a ha
      obtain ⟨x,hx,e⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
      exact ⟨x,hx,e⟩
    have fw : ∀ p n, findW l p n < 2^128 := by
      intro p n
      unfold findW
      cases hf : l.find? (fun x => Nat.testBit x p && !(Nat.testBit x n)) with
      | none => exact Nat.two_pow_pos 128
      | some x => exact lt x (List.mem_of_find?_eq_some hf)
    have := W_inj (fw _ _) (fw _ _) ee
    rw [this,Nat.beq_refl] at h6
    exact Bool.noConfusion h6
  · rw [hc,Bool.cond_true] at h3
    have v := (H.valid own).2
    rw [bit_W,bit_W] at v
    rw [v.1,v.2] at h3
    exact Bool.noConfusion h3
def picks : List Nat → List (Nat × List Nat)
  | [] => []
  | x::xs => (x,xs) :: (picks xs).map fun p => (p.1,x::p.2)
def pairs : List Nat → List (Nat × Nat × List Nat)
  | [] => []
  | x::xs => ((picks xs).map fun p => (x,p.1,p.2)) ++ (pairs xs).map fun p => (p.1,p.2.1,x::p.2.2)
theorem picks_ok {l : List Nat} {a : Nat} (h : a ∈ l) : ∃ p ∈ picks l, p.1 = a ∧ (a::p.2).Perm l := by
  induction l with
  | nil => cases h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨(a,xs),by simp [picks],rfl,List.Perm.refl _⟩
    · obtain ⟨p,hp,rfl,q⟩ := ih h
      refine ⟨(p.1,x::p.2),?_,rfl,?_⟩
      · simp only [picks,List.mem_cons,List.mem_map]
        exact Or.inr ⟨p,hp,rfl⟩
      · exact (List.Perm.swap x p.1 p.2).trans (q.cons x)
theorem pairs_ok {l : List Nat} {a b : Nat} (ha : a ∈ l) (hb : b ∈ l) (hab : a ≠ b) :
    ∃ p ∈ pairs l, (p.1::p.2.1::p.2.2).Perm l ∧ ((p.1 = a ∧ p.2.1 = b) ∨ (p.1 = b ∧ p.2.1 = a)) := by
  induction l with
  | nil => cases ha
  | cons x xs ih =>
    have first (c : Nat) (hc : c ∈ xs) : ∃ p ∈ pairs (x::xs), (p.1::p.2.1::p.2.2).Perm (x::xs) ∧ p.1 = x ∧ p.2.1 = c := by
      obtain ⟨p,hp,rfl,q⟩ := picks_ok hc
      refine ⟨(x,p.1,p.2),?_,q.cons x,rfl,rfl⟩
      simp only [pairs,List.mem_append,List.mem_map]
      exact Or.inl ⟨p,hp,rfl⟩
    rcases List.mem_cons.mp ha with rfl | ha2
    · rcases List.mem_cons.mp hb with rfl | hb
      · exact absurd rfl hab
      · obtain ⟨p,h1,h2,h3,h4⟩ := first b hb
        exact ⟨p,h1,h2,Or.inl ⟨h3,h4⟩⟩
    · rcases List.mem_cons.mp hb with e | hb
      · subst e
        obtain ⟨p,h1,h2,h3,h4⟩ := first a ha2
        exact ⟨p,h1,h2,Or.inr ⟨h3,h4⟩⟩
      · obtain ⟨p,hp,q,e⟩ := ih ha2 hb
        refine ⟨(p.1,p.2.1,x::p.2.2),?_,?_,e⟩
        · simp only [pairs,List.mem_append,List.mem_map]
          exact Or.inr ⟨p,hp,rfl⟩
        · exact ((List.Perm.swap x p.2.1 p.2.2).cons p.1).trans ((List.Perm.swap x p.1 _).trans (q.cons x))
def mem1 (z : Nat) (l : List Nat) : Bool := l.any fun x => Nat.beq x z
def beqL : List Nat → List Nat → Bool
  | [],[] => true
  | x::xs,y::ys => Nat.beq x y && beqL xs ys
  | _,_ => false
theorem beqL_ok {a b : List Nat} (h : beqL a b = true) : a = b := by
  induction a generalizing b with
  | nil => cases b with
    | nil => rfl
    | cons => simp [beqL] at h
  | cons x xs ih => cases b with
    | nil => simp [beqL] at h
    | cons y ys =>
      simp only [beqL,Bool.and_eq_true] at h
      rw [Nat.eq_of_beq_eq_true h.1,ih h.2]
def ins (z : Nat) : List Nat → List Nat
  | [] => [z]
  | x::xs => bif Nat.ble z x then z::x::xs else x :: ins z xs
theorem mem_ins {z v : Nat} {l : List Nat} : v ∈ ins z l ↔ v = z ∨ v ∈ l := by
  induction l with
  | nil => simp [ins]
  | cons x xs ih =>
    unfold ins
    cases Nat.ble z x
    · simp only [Bool.cond_false,List.mem_cons,ih]
      tauto
    · simp
def kidN (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Nat :=
  ins z (bif ka then ins a (bif kb then ins b rest else rest) else bif kb then ins b rest else rest)
theorem kid_fin (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((kidN rest a b z ka kb).map W).toFinset = (kidW rest a b z ka kb).toFinset := by
  ext v
  cases ka <;> cases kb <;> simp [kidN,kidW,kept,mem_ins] <;> aesop
def keeps : List (Bool × Bool) := [(true,true),(true,false),(false,true),(false,false)]
def bl (b : Bool) : Nat := bif b then 1 else 0
def mkCut (u : Bool) (Z : List SliceD) (c : Nat × List (Nat × Nat × Nat)) : CutV :=
  let s := Z.getD c.1 (0,0,[])
  (s.1,s.2.1,c.2.length,mkPool u (initPool s.1 s.2.2) c.2)
inductive RTree (α : Type)
  | empty
  | leaf (v : α)
  | node (l r : RTree α)
def RTree.get? {α : Type} : RTree α → Nat → Option α
  | .empty, _ => none
  | .leaf v, _ => some v
  | .node l r, i => bif Nat.beq (Nat.land i 1) 0 then l.get? (Nat.shiftRight i 1) else r.get? (Nat.shiftRight i 1)
def RTree.All {α : Type} (P : α → Prop) : RTree α → Prop
  | .empty => True
  | .leaf v => P v
  | .node l r => l.All P ∧ r.All P
theorem RTree.get_all {α : Type} {P : α → Prop} {t : RTree α} (h : t.All P) {i : Nat} {v : α}
    (hg : t.get? i = some v) : P v := by
  induction t generalizing i with
  | empty => cases hg
  | leaf x => cases hg; exact h
  | node l r ihl ihr =>
    unfold RTree.get? at hg
    cases hb : Nat.beq (Nat.land i 1) 0
    · rw [hb, Bool.cond_false] at hg; exact ihr h.2 hg
    · rw [hb, Bool.cond_true] at hg; exact ihl h.1 hg
def RTree.allB {α : Type} (p : α → Bool) : RTree α → Bool
  | .empty => true
  | .leaf v => p v
  | .node l r => l.allB p && r.allB p
theorem RTree.allB_ok {α : Type} {p : α → Bool} {t : RTree α} (h : t.allB p = true) :
    t.All (fun v => p v = true) := by
  induction t with
  | empty => trivial
  | leaf v => exact h
  | node l r ihl ihr =>
    simp only [RTree.allB, Bool.and_eq_true] at h
    exact ⟨ihl h.1, ihr h.2⟩
def RTree.map {α β : Type} (f : α → β) : RTree α → RTree β
  | .empty => .empty
  | .leaf v => .leaf (f v)
  | .node l r => .node (l.map f) (r.map f)
theorem RTree.all_map {α β : Type} {f : α → β} {P : α → Prop} {Q : β → Prop} {t : RTree α}
    (ht : t.All P) (hf : ∀ x, P x → Q (f x)) : (t.map f).All Q := by
  induction t with
  | empty => trivial
  | leaf v => exact hf v ht
  | node l r ihl ihr => exact ⟨ihl ht.1, ihr ht.2⟩
inductive BTree (α : Type)
  | leaf (xs : List α)
  | node (l r : BTree α)
def BTree.get {α : Type} : BTree α → Nat → List α
  | .leaf xs, _ => xs
  | .node l r, i => bif Nat.beq (Nat.land i 1) 0 then l.get (Nat.shiftRight i 1) else r.get (Nat.shiftRight i 1)
def h6Aux (acc : Nat) : List Nat → Nat
  | [] => Nat.land acc 63
  | x :: xs =>
    let v := Nat.land (Nat.xor (Nat.shiftRight x 29) (Nat.xor (Nat.shiftRight x 61) (Nat.xor (Nat.shiftRight x 97) (Nat.shiftRight x 117)))) 63
    h6Aux (Nat.land (Nat.xor (Nat.mul acc 3) v) 63) xs
def h6 (s : List Nat) : Nat := h6Aux 0 s
abbrev Tabs := Nat × Nat × RTree CutV × RTree (Nat × Nat) × RTree KwD
def Tabs.nc (t : Tabs) : Nat := t.1
def Tabs.ns (t : Tabs) : Nat := t.2.1
def Tabs.cuts (t : Tabs) : RTree CutV := t.2.2.1
def Tabs.seps (t : Tabs) : RTree (Nat × Nat) := t.2.2.2.1
def Tabs.kws (t : Tabs) : RTree KwD := t.2.2.2.2
abbrev StP := List Nat × List Nat
def hintOK (u : Bool) (k : Nat) (next : BTree StP) (t : Tabs) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (i : Nat) : Bool :=
  bif Nat.beq i 0 then
    let kid := kidN rest a b z ka kb
    (next.get (h6 kid)).any (fun p => beqL kid p.1)
  else bif Nat.blt (i - 1) t.ns then (match t.seps.get? (i - 1) with
    | some q => sepEval u rest a b z ka kb q
    | none => false)
  else bif Nat.blt (i - 1 - t.ns) t.nc then (match t.cuts.get? (i - 1 - t.ns) with
    | some c => cutEval u k rest a b z ka kb c
    | none => false)
  else (match t.kws.get? (i - 1 - t.ns - t.nc) with
    | some q => !u && Nat.beq (kidN rest a b z ka kb).length (k+1) && kwList (kidN rest a b z ka kb) q
    | none => false)
def kidOK (u : Bool) (k : Nat) (next : BTree StP) (t : Tabs) (rest : List Nat) (hints : List Nat)
    (a b z : Nat) (kk : Bool × Bool) : Bool :=
  Nat.blt k (Nat.add (Nat.add rest.length (Nat.add (bl kk.1) (bl kk.2))) 0) ||
  hints.any (hintOK u k next t rest a b z kk.1 kk.2)
def opsOf (u : Bool) : List Nat := bif u then [0,1,2,3] else [0,1]
def pairOK (u : Bool) (k : Nat) (next : BTree StP) (t : Tabs) (s : List Nat)
    (p : Nat × Nat × List Nat) (hints : List Nat) : Bool :=
  (opsOf u).all fun o =>
    let z := nb o p.1 p.2.1
    mem1 z s || Nat.beq z 0 || Nat.beq z full ||
      keeps.all (kidOK u k next t p.2.2 hints p.1 p.2.1 z)
def asc : List Nat → Bool
  | [] => true
  | [x] => Nat.blt x (2^128)
  | x::y::l => Nat.blt x y && asc (y::l)
theorem asc_ok {l : List Nat} (h : asc l = true) : l.Pairwise (· < ·) ∧ ∀ x ∈ l, x < 2^128 := by
  induction l with
  | nil => simp
  | cons x l ih =>
    cases l with
    | nil =>
      simp only [asc,Nat.blt_eq] at h
      simpa using h
    | cons y l =>
      simp only [asc,Bool.and_eq_true,Nat.blt_eq] at h
      obtain ⟨i1,i2⟩ := ih h.2
      have hy := List.pairwise_cons.mp i1
      refine ⟨List.pairwise_cons.mpr ⟨?_,i1⟩,?_⟩
      · intro v hv
        rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1
        · exact h.1.trans (hy.1 v hv)
      · intro v hv
        rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1.trans (i2 y (by simp))
        · exact i2 v hv
theorem asc_nodup {l : List Nat} (h : asc l = true) : l.Nodup ∧ (l.map W).Nodup := by
  obtain ⟨h1,h2⟩ := asc_ok h
  have nd : l.Nodup := h1.imp (fun h => Nat.ne_of_lt h)
  refine ⟨nd,?_⟩
  refine nd.map_on ?_
  intro x hx y hy e
  exact W_inj (h2 x hx) (h2 y hy) e
def stOK (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : BTree StP) (st : List Nat × List Nat) : Bool :=
  asc st.1 && !(mem1 T st.1) &&
  (pairs st.1).all (fun pr => pairOK u k next t st.1 pr st.2)
abbrev TabsP (u : Bool) (R : List Nat) (T : Nat) (t : Tabs) : Prop :=
  t.cuts.All (CutP u R T) ∧ t.seps.All (fun q => sepOK T q = true) ∧ t.kws.All (fun q => kwOK T q = true)
theorem TabsP.c {u R T t} (h : TabsP u R T t) : t.cuts.All (CutP u R T) := h.1
theorem TabsP.s {u R T t} (h : TabsP u R T t) : t.seps.All (fun q => sepOK T q = true) := h.2.1
theorem TabsP.k {u R T t} (h : TabsP u R T t) : t.kws.All (fun q => kwOK T q = true) := h.2.2
theorem cutsGoodT {u R T} {Z : List SliceD} {C : RTree (Nat × List (Nat × Nat × Nat))}
    (hZ : ∀ s ∈ Z, SliceN u R T s)
    (hC : C.allB (fun c => Nat.blt c.1 Z.length) = true) : (C.map (mkCut u Z)).All (CutP u R T) := by
  refine RTree.all_map (RTree.allB_ok hC) ?_
  intro q hq
  have hi : q.1 < Z.length := by simpa only [Nat.blt_eq] using hq
  have hm : Z.getD q.1 (0,0,[]) ∈ Z := by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi]
    exact List.getElem_mem hi
  obtain ⟨⟨f,roots,dom,base,nc,lo⟩,hv⟩ := hZ _ hm
  have ps : PS u f (roots.map observe) (initPool (Z.getD q.1 (0,0,[])).1 (Z.getD q.1 (0,0,[])).2.2) := by
    intro v hv'
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hv'
    rw [rf_land dom]
    exact base _ (List.mem_map_of_mem (hv j hj))
  obtain ⟨bank,b1,b2⟩ := mkPool_ok q.2 (Reach.start (u:=u) (roots:=roots.map observe)) ps
  refine ⟨f,roots,bank,dom,nc,?_,b2,lo⟩
  simpa [mkCut] using b1
def LevelNT (u : Bool) (T k : Nat) (D : BTree StP) : Prop :=
  ∀ b, ∀ p ∈ D.get b, Impossible u (W T) k ((p.1).map W).toFinset
theorem stStep {u R T E t k next st} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hn : LevelNT u T k next)
    (h : stOK u T t k next st = true) : Impossible u (W T) (k+1) (st.1.map W).toFinset := by
  have b := baseOK_ok hB
  simp only [stOK,Bool.and_eq_true,Bool.not_eq_true'] at h
  obtain ⟨⟨ha,hT⟩,hz⟩ := h
  obtain ⟨nd,ndW⟩ := asc_nodup ha
  have lt := (asc_ok ha).2
  have hTm : W T ∉ st.1.map W := by
    intro hm
    obtain ⟨x,hx,e⟩ := List.mem_map.mp hm
    have := W_inj (lt x hx) b.lt e
    subst this
    have : mem1 x st.1 = true := List.any_eq_true.mpr ⟨x,hx,Nat.beq_refl x⟩
    rw [hT] at this
    exact Bool.noConfusion this
  apply enum_step ndW hTm
  intro a' ha' b' hb' d hd ka kb hab fresh hprop hlen
  obtain ⟨a,ham,rfl⟩ := List.mem_map.mp ha'
  obtain ⟨c,hcm,rfl⟩ := List.mem_map.mp hb'
  have hac : a ≠ c := fun h => hab (by rw [h])
  have inOps : ∀ {o : Nat}, allowed u o → o ∈ opsOf u := by
    intro o h
    cases u
    · rcases h with h | ⟨h,_⟩
      · have : o = 0 ∨ o = 1 := by omega
        simpa [opsOf] using this
      · exact Bool.noConfusion h
    · have : o = 0 ∨ o = 1 ∨ o = 2 ∨ o = 3 := by rcases h with h | ⟨_,h⟩ <;> omega
      simpa [opsOf] using this
  have opk : ∀ {o : Nat}, allowed u o → opOK u o = true := by
    intro o h
    cases u
    · rcases h with h | ⟨h,_⟩
      · simpa only [opOK,Bool.false_or,Nat.blt_eq] using h
      · exact Bool.noConfusion h
    · rfl
  obtain ⟨p,hp,perm,ho⟩ := pairs_ok ham hcm hac
  have hx : pairOK u k next t st.1 p st.2 = true := List.all_eq_true.mp hz p hp
  have core : ∀ (o : Nat) (ja jb : Bool), allowed u o → W (nb o p.1 p.2.1) = bin d (W a) (W c) →
      (p.2.2.length + (bl ja + bl jb) ≤ k) →
      Impossible u (W T) k (kidW p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).toFinset := by
    intro o ja jb ho4 hW hl
    have hf := List.all_eq_true.mp hx o (inOps ho4)
    simp only [Bool.or_eq_true] at hf
    have pm (v : Nat) : v ∈ st.1 ↔ v = p.1 ∨ v = p.2.1 ∨ v ∈ p.2.2 := by
      rw [←perm.mem_iff]
      simp
    rcases hf with ((hf | hf) | hf) | hf
    · exfalso
      obtain ⟨y,hy,e⟩ := List.any_eq_true.mp hf
      apply fresh
      rw [←hW,←Nat.eq_of_beq_eq_true e]
      exact List.mem_map_of_mem hy
    · exfalso
      apply hprop.1
      rw [←hW,Nat.eq_of_beq_eq_true hf]
      rfl
    · exfalso
      apply hprop.2
      rw [←hW,Nat.eq_of_beq_eq_true hf]
      exact W_full
    have hk := List.all_eq_true.mp hf (ja,jb) (by cases ja <;> cases jb <;> simp [keeps])
    simp only [kidOK,Bool.or_eq_true] at hk
    have ndp : ((p.1::p.2.1::p.2.2).map W).Nodup := (perm.map W).nodup_iff.mpr ndW
    simp only [List.map_cons,List.nodup_cons,List.mem_cons,not_or] at ndp
    have nk : (kidW p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).Nodup := by
      have n1 := kept_nd jb (W p.2.1) _ ndp.2.2 ndp.2.1
      have n2 : W p.1 ∉ kept jb (W p.2.1) (p.2.2.map W) := by
        cases jb
        · exact ndp.1.2
        · simp only [kept,ite_true,List.mem_cons,not_or]
          exact ndp.1
      refine List.nodup_cons.mpr ⟨?_,kept_nd ja _ _ n1 n2⟩
      intro hm
      apply fresh
      rw [←hW]
      have sub : W (nb o p.1 p.2.1) ∈ (p.1::p.2.1::p.2.2).map W := by
        rcases mem_kept hm with h | h
        · rw [h]; simp
        · rcases mem_kept h with h | h
          · rw [h]; simp
          · simp [h]
      exact (perm.map W).mem_iff.mp sub
    rcases hk with hk | hk
    · exfalso
      rw [Nat.blt_eq] at hk
      have : k < p.2.2.length + (bl ja + bl jb) + 0 := hk
      omega
    · obtain ⟨i,_,hi⟩ := List.any_eq_true.mp hk
      unfold hintOK at hi
      have sub : ∀ x ∈ kidN p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb, x < 2^128 := by
        intro x hx
        have hx' : x = nb o p.1 p.2.1 ∨ x ∈ st.1 := by
          unfold kidN at hx
          rw [mem_ins] at hx
          rcases hx with hx | hx
          · exact Or.inl hx
          · right
            rw [pm]
            cases ja <;> cases jb <;> simp only [Bool.cond_true,Bool.cond_false,mem_ins] at hx <;> tauto
        rcases hx' with rfl | hx'
        · have l1 : p.1 < 2^128 := lt _ ((pm _).mpr (Or.inl rfl))
          have l2 : p.2.1 < 2^128 := lt _ ((pm _).mpr (Or.inr (Or.inl rfl)))
          have la : Nat.land p.1 p.2.1 < 2^128 := Nat.lt_of_le_of_lt (Nat.and_le_left) l1
          unfold nb
          cases Nat.beq o 0 <;> cases Nat.beq o 1 <;> cases Nat.beq o 2 <;>
            first | exact la | exact Nat.or_lt_two_pow l1 l2 | exact Nat.xor_lt_two_pow l1 la | exact Nat.xor_lt_two_pow l2 la
        · exact lt x hx'
      cases h0 : Nat.beq i 0
      · rw [h0,Bool.cond_false] at hi
        cases h1 : Nat.blt (i - 1) t.ns
        · rw [h1,Bool.cond_false] at hi
          cases h2 : Nat.blt (i - 1 - t.ns) t.nc
          · rw [h2,Bool.cond_false] at hi
            cases hg : t.kws.get? (i - 1 - t.ns - t.nc) with
            | none => rw [hg] at hi; exact Bool.noConfusion hi
            | some q =>
              rw [hg] at hi
              simp only [Bool.and_eq_true,Bool.not_eq_true'] at hi
              obtain ⟨⟨hu,hlen⟩,hkw⟩ := hi
              rw [←kid_fin]
              have sz := Nat.eq_of_beq_eq_true hlen
              have nd' : ((kidN p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).map W).Nodup := by
                apply List.dedup_eq_self.mp
                apply (List.dedup_sublist _).eq_of_length
                have c1 : ((kidN p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).map W).toFinset.card = (kidW p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).length := by
                  rw [kid_fin,List.toFinset_card_of_nodup nk]
                rw [List.card_toFinset] at c1
                rw [c1,List.length_map]
                have il : ∀ (z : Nat) (l : List Nat), (ins z l).length = l.length + 1 := by
                  intro z l
                  induction l with
                  | nil => rfl
                  | cons x xs ih =>
                    unfold ins
                    cases Nat.ble z x
                    · rw [Bool.cond_false,List.length_cons,ih,List.length_cons]
                    · rfl
                unfold kidN kidW
                cases ja <;> cases jb <;> simp [kept,il]
              subst hu
              exact kw_sound nd' sz sub q (RTree.get_all ht.k hg) hkw
          · rw [h2,Bool.cond_true] at hi
            cases hg : t.cuts.get? (i - 1 - t.ns) with
            | none => rw [hg] at hi; exact Bool.noConfusion hi
            | some c =>
              rw [hg] at hi
              exact cut_sound (RTree.get_all ht.c hg) (opk ho4) nk hi
        · rw [h1,Bool.cond_true] at hi
          cases hg : t.seps.get? (i - 1) with
          | none => rw [hg] at hi; exact Bool.noConfusion hi
          | some q =>
            rw [hg] at hi
            exact sep_sound (RTree.get_all ht.s hg) hi
      · rw [h0,Bool.cond_true] at hi
        obtain ⟨q, hq, e⟩ := List.any_eq_true.mp hi
        rw [←kid_fin, beqL_ok e]
        exact hn _ q hq
  have rp : (((st.1.map W).erase (W a)).erase (W c)).Perm (p.2.2.map W) := by
    have e : (W a :: W c :: p.2.2.map W).Perm (st.1.map W) := by
      rcases ho with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact perm.map W
      · exact (List.Perm.swap _ _ _).trans (perm.map W)
    have e1 := e.erase (W a)
    rw [List.erase_cons_head] at e1
    have e2 := e1.erase (W c)
    rw [List.erase_cons_head] at e2
    exact e2.symm
  have lenr : (((st.1.map W).erase (W a)).erase (W c)).length = p.2.2.length := by
    rw [rp.length_eq,List.length_map]
  have fits : p.2.2.length + (bl ka + bl kb) ≤ k := by
    have h := hlen
    unfold childTwo at h
    cases ka <;> cases kb <;> simp [kept,lenr] at h <;> simp [bl] <;> omega
  rw [Nat.add_sub_cancel]
  rcases ho with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · have r := core d ka kb hd (W_nb _ _ _) fits
    have e : (childTwo (st.1.map W) (W p.1) (W p.2.1) d ka kb).toFinset = (kidW p.2.2 p.1 p.2.1 (nb d p.1 p.2.1) ka kb).toFinset := by
      unfold childTwo kidW
      rw [W_nb]
      ext v
      cases ka <;> cases kb <;> simp [kept,rp.mem_iff]
    rw [e]
    exact r
  · have hfl := flip_flip hd
    have r := core (flipOp d) kb ka hfl.1 (by rw [W_nb]; exact (bin_flip hd _ _).symm) (by omega)
    have e : (childTwo (st.1.map W) (W p.2.1) (W p.1) d ka kb).toFinset = (kidW p.2.2 p.1 p.2.1 (nb (flipOp d) p.1 p.2.1) kb ka).toFinset := by
      unfold childTwo kidW
      rw [W_nb,bin_flip hd]
      ext v
      cases ka <;> cases kb <;> simp [kept,rp.mem_iff] <;> tauto
    rw [e]
    exact r
def bad2 (f : Nat → Bool) : List Nat → Option (List Nat)
  | [] => some []
  | x :: xs =>
    match bad2 f xs with
    | none => none
    | some bs =>
      bif f x then some bs
      else match bs with
        | [] => some [x]
        | [y] => some [x, y]
        | _ => none
theorem bad2_ok {f : Nat → Bool} {l bs : List Nat} (h : bad2 f l = some bs) :
    ∀ x ∈ l, x ∉ bs → f x = true := by
  induction l generalizing bs with
  | nil => intro x hx; cases hx
  | cons a xs ih =>
    unfold bad2 at h
    cases hb : bad2 f xs with
    | none => rw [hb] at h; cases h
    | some bs' =>
      rw [hb] at h; dsimp at h
      cases hfa : f a
      · rw [hfa, Bool.cond_false] at h
        cases bs' with
        | nil =>
          injection h with h; subst h; intro x hx hnx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact False.elim (hnx (by simp))
          · exact ih hb x hx (by simp)
        | cons y ys =>
          cases ys with
          | nil =>
            injection h with h; subst h; intro x hx hnx
            rcases List.mem_cons.mp hx with rfl | hx
            · exact False.elim (hnx (by simp))
            · exact ih hb x hx (fun hxy => hnx (by simp at hxy ⊢; right; exact hxy))
          | cons _ _ => cases h
      · rw [hfa, Bool.cond_true] at h
        injection h with h; subst h; intro x hx hnx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hfa
        · exact ih hb x hx hnx
def allIn2 (a b : Nat) : List Nat → Bool
  | [] => true
  | x :: xs => (Nat.beq x a || Nat.beq x b) && allIn2 a b xs
theorem allIn2_ok {a b : Nat} {bs : List Nat} (h : allIn2 a b bs = true) :
    ∀ x ∈ bs, x = a ∨ x = b := by
  induction bs with
  | nil => intro x hx; cases hx
  | cons y ys ih =>
    simp only [allIn2, Bool.and_eq_true, Bool.or_eq_true] at h
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h.1.imp Nat.eq_of_beq_eq_true Nat.eq_of_beq_eq_true
    · exact ih h.2 x hx
theorem not_mem1_ok {x : Nat} {l : List Nat} (h : !(mem1 x l) = true) : x ∉ l := by
  intro hm
  have : mem1 x l = true := List.any_eq_true.mpr ⟨x, hm, Nat.beq_refl x⟩
  rw [this] at h; exact Bool.noConfusion h
theorem sumc_perm {d : Nat} {l1 l2 : List Nat} (hp : l1.Perm l2) : sumc d l1 = sumc d l2 := by
  induction hp with
  | nil => rfl
  | cons x _ ih => simp only [sumc, ih]
  | swap x y l => simp only [sumc, Nat.add_eq]; omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
def splitHints (t : Tabs) : List Nat → Bool × List (Nat × Nat) × List CutV × List KwD
  | [] => (false, [], [], [])
  | i :: hs =>
    let r := splitHints t hs
    bif Nat.beq i 0 then (true, r.2.1, r.2.2.1, r.2.2.2)
    else bif Nat.blt (i - 1) t.ns then
      match t.seps.get? (i - 1) with
      | some q => (r.1, q :: r.2.1, r.2.2.1, r.2.2.2)
      | none => r
    else bif Nat.blt (i - 1 - t.ns) t.nc then
      match t.cuts.get? (i - 1 - t.ns) with
      | some c => (r.1, r.2.1, c :: r.2.2.1, r.2.2.2)
      | none => r
    else
      match t.kws.get? (i - 1 - t.ns - t.nc) with
      | some q => (r.1, r.2.1, r.2.2.1, q :: r.2.2.2)
      | none => r
theorem splitHints_ok {t : Tabs} {hs : List Nat} :
    ((splitHints t hs).1 = true → ∃ i ∈ hs, Nat.beq i 0 = true) ∧
    (∀ q ∈ (splitHints t hs).2.1, ∃ i ∈ hs, Nat.beq i 0 = false ∧ Nat.blt (i - 1) t.ns = true ∧ t.seps.get? (i - 1) = some q) ∧
    (∀ c ∈ (splitHints t hs).2.2.1, ∃ i ∈ hs, Nat.beq i 0 = false ∧ Nat.blt (i - 1) t.ns = false ∧ Nat.blt (i - 1 - t.ns) t.nc = true ∧ t.cuts.get? (i - 1 - t.ns) = some c) ∧
    (∀ q ∈ (splitHints t hs).2.2.2, ∃ i ∈ hs, Nat.beq i 0 = false ∧ Nat.blt (i - 1) t.ns = false ∧ Nat.blt (i - 1 - t.ns) t.nc = false ∧ t.kws.get? (i - 1 - t.ns - t.nc) = some q) := by
  induction hs with
  | nil => simp [splitHints]
  | cons i hs ih =>
    obtain ⟨h0, h1, h2, h3⟩ := ih
    have lift0 : (splitHints t hs).1 = true → ∃ j ∈ i :: hs, Nat.beq j 0 = true :=
      fun h => let ⟨j, hj, e⟩ := h0 h; ⟨j, List.mem_cons_of_mem _ hj, e⟩
    have lift1 : ∀ q ∈ (splitHints t hs).2.1, ∃ j ∈ i :: hs, Nat.beq j 0 = false ∧ Nat.blt (j - 1) t.ns = true ∧ t.seps.get? (j - 1) = some q :=
      fun q hq => let ⟨j, hj, e⟩ := h1 q hq; ⟨j, List.mem_cons_of_mem _ hj, e⟩
    have lift2 : ∀ c ∈ (splitHints t hs).2.2.1, ∃ j ∈ i :: hs, Nat.beq j 0 = false ∧ Nat.blt (j - 1) t.ns = false ∧ Nat.blt (j - 1 - t.ns) t.nc = true ∧ t.cuts.get? (j - 1 - t.ns) = some c :=
      fun c hc => let ⟨j, hj, e⟩ := h2 c hc; ⟨j, List.mem_cons_of_mem _ hj, e⟩
    have lift3 : ∀ q ∈ (splitHints t hs).2.2.2, ∃ j ∈ i :: hs, Nat.beq j 0 = false ∧ Nat.blt (j - 1) t.ns = false ∧ Nat.blt (j - 1 - t.ns) t.nc = false ∧ t.kws.get? (j - 1 - t.ns - t.nc) = some q :=
      fun q hq => let ⟨j, hj, e⟩ := h3 q hq; ⟨j, List.mem_cons_of_mem _ hj, e⟩
    unfold splitHints
    cases hi0 : Nat.beq i 0
    · simp only [Bool.cond_false]
      cases hi1 : Nat.blt (i - 1) t.ns
      · simp only [Bool.cond_false]
        cases hi2 : Nat.blt (i - 1 - t.ns) t.nc
        · simp only [Bool.cond_false]
          cases hg : t.kws.get? (i - 1 - t.ns - t.nc) with
          | none => exact ⟨lift0, lift1, lift2, lift3⟩
          | some q0 =>
            refine ⟨lift0, lift1, lift2, fun q hq => ?_⟩
            rcases List.mem_cons.mp hq with rfl | hq
            · exact ⟨i, List.mem_cons_self .., hi0, hi1, hi2, hg⟩
            · exact lift3 q hq
        · simp only [Bool.cond_true]
          cases hg : t.cuts.get? (i - 1 - t.ns) with
          | none => exact ⟨lift0, lift1, lift2, lift3⟩
          | some c0 =>
            refine ⟨lift0, lift1, fun c hc => ?_, lift3⟩
            rcases List.mem_cons.mp hc with rfl | hc
            · exact ⟨i, List.mem_cons_self .., hi0, hi1, hi2, hg⟩
            · exact lift2 c hc
      · simp only [Bool.cond_true]
        cases hg : t.seps.get? (i - 1) with
        | none => exact ⟨lift0, lift1, lift2, lift3⟩
        | some q0 =>
          refine ⟨lift0, fun q hq => ?_, lift2, lift3⟩
          rcases List.mem_cons.mp hq with rfl | hq
          · exact ⟨i, List.mem_cons_self .., hi0, hi1, hg⟩
          · exact lift1 q hq
    · simp only [Bool.cond_true]
      exact ⟨fun _ => ⟨i, List.mem_cons_self .., hi0⟩, lift1, lift2, lift3⟩
abbrev SepS := (Nat × Nat) × List Nat
abbrev CutS := Nat × Nat × Nat × List Nat × List Nat × Nat
abbrev SepP := (Nat × Nat) × Bool × Bool
abbrev CutP0 := Nat × Nat × Nat × List Nat × Nat × Nat × Bool × Bool
def mkSepsS (u : Bool) (s : List Nat) (ss : List (Nat × Nat)) : List SepS :=
  ss.filterMap fun q => match bad2 (same u q) s with | some bs => some (q, bs) | none => none
def mkCutsS (u : Bool) (k : Nat) (s : List Nat) (cs : List CutV) : List CutS :=
  let sLen1 := Nat.add s.length 1
  cs.filterMap fun c => match c with
    | (d, L, pr, P) =>
      bif Nat.blt (Nat.add k pr) (Nat.add L sLen1) then
        match bad2 (av u d P) s with | some bs => some (d, L, pr, P, bs, sumc d s) | none => none
      else none
def mkSepsP (a b : Nat) (sepsS : List SepS) : List SepP :=
  sepsS.filterMap fun q => bif allIn2 a b q.2 then some (q.1, !(mem1 a q.2), !(mem1 b q.2)) else none
def mkCutsP (k a b : Nat) (cutsS : List CutS) : List CutP0 :=
  cutsS.filterMap fun c => match c with
    | (d, L, pr, P, bs, tot) =>
      bif allIn2 a b bs then some (d, Nat.add k pr, Nat.add L tot, P, cn d a, cn d b, !(mem1 a bs), !(mem1 b bs)) else none
def mkSepsZ (u : Bool) (z : Nat) (sepsP : List SepP) : List (Bool × Bool) :=
  sepsP.filterMap fun q => bif same u q.1 z then some q.2 else none
def mkCutsZ (u : Bool) (z : Nat) (cutsP : List CutP0) : List (Nat × Nat × Nat × Nat × Bool × Bool × Bool) :=
  cutsP.filterMap fun c => match c with
    | (d, kp, lt, P, ca, cb, ava, avb) =>
      let ltz := Nat.add lt (cn d z)
      bif Nat.blt kp ltz then
        let avz := av u d P z
        bif avz || (ava && avb) then some (kp, ltz, ca, cb, ava, avb, avz) else none
      else none
def pairOKF (u : Bool) (k : Nat) (next : BTree StP) (un : Bool) (sepsS : List SepS) (cutsS : List CutS)
    (kws : List KwD) (s : List Nat) (p : Nat × Nat × List Nat) : Bool :=
  let a := p.1; let b := p.2.1; let rest := p.2.2
  let sepsP := mkSepsP a b sepsS
  let cutsP := mkCutsP k a b cutsS
  (opsOf u).all fun o =>
    let z := nb o a b
    mem1 z s || Nat.beq z 0 || Nat.beq z full ||
      let sepsZ := mkSepsZ u z sepsP
      sepsZ.any (fun q => q.1 && q.2) ||
        let remK := keeps.filter fun kk =>
          !(Nat.blt k (Nat.add rest.length (Nat.add (bl kk.1) (bl kk.2))) ||
            sepsZ.any (fun q => (!kk.1 || q.1) && (!kk.2 || q.2)))
        remK.isEmpty ||
          let cutsZ := mkCutsZ u z cutsP
          remK.all fun kk =>
            cutsZ.any (fun c => match c with
              | (kp, ltz, ca, cb, ava, avb, avz) =>
                (!kk.1 || ava) && (!kk.2 || avb) &&
                Nat.blt (Nat.add (bif avz then kp else Nat.add kp 1)
                  (Nat.add (bif kk.1 then 0 else ca) (bif kk.2 then 0 else cb))) ltz) ||
            (un && (let kid := kidN rest a b z kk.1 kk.2; (next.get (h6 kid)).any (fun q => beqL kid q.1))) ||
            (!u && !kws.isEmpty && (let kid := kidN rest a b z kk.1 kk.2; Nat.beq kid.length (Nat.add k 1) && kws.any (kwList kid)))
def stOKF (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : BTree StP) (st : StP) : Bool :=
  asc st.1 && !(mem1 T st.1) &&
  let sh := splitHints t st.2
  (pairs st.1).all (pairOKF u k next sh.1 (mkSepsS u st.1 sh.2.1) (mkCutsS u k st.1 sh.2.2.1) sh.2.2.2 st.1)
theorem pairs_perm : ∀ (l : List Nat), ∀ q ∈ pairs l, (q.1 :: q.2.1 :: q.2.2).Perm l
  | [], _, hq => by cases hq
  | x :: xs, q, hq => by
    simp only [pairs, List.mem_append, List.mem_map] at hq
    rcases hq with ⟨⟨y, r⟩, hy, rfl⟩ | ⟨⟨a, b, r⟩, hab, rfl⟩
    · have hp1 : ∀ (m : List Nat), ∀ pr ∈ picks m, (pr.1 :: pr.2).Perm m := by
        intro m; induction m with
        | nil => intro pr hpr; cases hpr
        | cons z zs ihz =>
          intro pr hpr; simp only [picks, List.mem_cons, List.mem_map] at hpr
          rcases hpr with rfl | ⟨⟨w, rw_⟩, hw, rfl⟩
          · exact List.Perm.refl _
          · exact (List.Perm.swap _ _ _).trans ((ihz _ hw).cons z)
      exact (hp1 xs _ hy).cons x
    · have h1 := (pairs_perm xs (a, b, r) hab).cons x
      exact ((List.Perm.swap x b r).cons a).trans ((List.Perm.swap x a (b :: r)).trans h1)
theorem stOKF_sound {u T t k next st} (h : stOKF u T t k next st = true) :
    stOK u T t k next st = true := by
  unfold stOKF at h; simp only [Bool.and_eq_true] at h
  obtain ⟨⟨ha, hT⟩, hpairs⟩ := h
  unfold stOK; simp only [Bool.and_eq_true, ha, hT, true_and]
  obtain ⟨nd, _⟩ := asc_nodup ha
  obtain ⟨hsh0, hsh1, hsh2, hsh3⟩ := splitHints_ok (t := t) (hs := st.2)
  rw [List.all_eq_true]; intro p hp
  have hpf := List.all_eq_true.mp hpairs p hp
  have hperm : (p.1 :: p.2.1 :: p.2.2).Perm st.1 := pairs_perm st.1 p hp
  have hndp : (p.1 :: p.2.1 :: p.2.2).Nodup := hperm.nodup_iff.mpr nd
  simp only [List.nodup_cons, List.mem_cons, not_or] at hndp
  have hlen : p.2.2.length + 2 = st.1.length := by have := hperm.length_eq; simp at this; omega
  unfold pairOK; unfold pairOKF at hpf; rw [List.all_eq_true] at hpf ⊢
  intro o ho; have hfo := hpf o ho; simp only [Bool.or_eq_true] at hfo ⊢
  rcases hfo with ((hz | h0) | hf) | hrest
  · exact Or.inl (Or.inl (Or.inl hz))
  · exact Or.inl (Or.inl (Or.inr h0))
  · exact Or.inl (Or.inr hf)
  · right; rw [List.all_eq_true]; intro kk hkk; simp only [kidOK, Bool.or_eq_true]
    cases hbud : Nat.blt k (Nat.add p.2.2.length (Nat.add (bl kk.1) (bl kk.2)))
    · right
      let sepsZ := mkSepsZ u (nb o p.1 p.2.1) (mkSepsP p.1 p.2.1 (mkSepsS u st.1 (splitHints t st.2).2.1))
      have sep_hit : ∀ qr ∈ sepsZ, (!kk.1 || qr.1) && (!kk.2 || qr.2) = true →
          st.2.any (hintOK u k next t p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) kk.1 kk.2) = true := by
        intro qr hqr hqok
        simp only [sepsZ, mkSepsZ, mkSepsP, mkSepsS, List.mem_filterMap] at hqr
        obtain ⟨⟨q0, sa, sb⟩, ⟨⟨q1, bs⟩, ⟨q2, hq2, hbad⟩, hall⟩, hsz⟩ := hqr
        cases hbd : bad2 (same u q2) st.1 with
        | none => rw [hbd] at hbad; cases hbad
        | some bs' =>
          rw [hbd] at hbad; cases hbad
          cases ha2 : allIn2 p.1 p.2.1 bs with
          | false => rw [ha2, Bool.cond_false] at hall; cases hall
          | true =>
            rw [ha2, Bool.cond_true] at hall; cases hall
            cases hsz' : same u q1 (nb o p.1 p.2.1) with
            | false => rw [hsz', Bool.cond_false] at hsz; cases hsz
            | true =>
              rw [hsz', Bool.cond_true] at hsz; cases hsz
              obtain ⟨i, hi, hi0, hi1, hg⟩ := hsh1 q1 hq2
              rw [List.any_eq_true]; refine ⟨i, hi, ?_⟩
              simp only [hintOK, hi0, Bool.cond_false, hi1, Bool.cond_true, hg, sepEval, hsz', true_and, Bool.and_eq_true]
              simp only [Bool.and_eq_true] at hqok
              refine ⟨⟨?_, ?_⟩, ?_⟩
              · cases hkk1 : kk.1
                · rfl
                · rw [hkk1] at hqok
                  have h1 : !(mem1 p.1 bs) = true := by simpa using hqok.1
                  simpa using bad2_ok hbd p.1 (hperm.mem_iff.mp (by simp)) (not_mem1_ok h1)
              · cases hkk2 : kk.2
                · rfl
                · rw [hkk2] at hqok
                  have h2 : !(mem1 p.2.1 bs) = true := by simpa using hqok.2
                  simpa using bad2_ok hbd p.2.1 (hperm.mem_iff.mp (by simp)) (not_mem1_ok h2)
              · rw [List.all_eq_true]; intro x hx
                apply bad2_ok hbd x (hperm.mem_iff.mp (by simp [hx]))
                intro hxb; rcases allIn2_ok ha2 x hxb with rfl | rfl
                · exact hndp.1.2 hx
                · exact hndp.2.1 hx
      rcases hrest with hsepsAll | hrest
      · obtain ⟨qr, hqr, hqok⟩ := List.any_eq_true.mp hsepsAll
        simp only [Bool.and_eq_true] at hqok
        exact sep_hit qr hqr (by simp [hqok.1, hqok.2])
      · cases hseps1 : sepsZ.any (fun q => (!kk.1 || q.1) && (!kk.2 || q.2))
        · have hmemRem : kk ∈ keeps.filter (fun kk =>
              !(Nat.blt k (Nat.add p.2.2.length (Nat.add (bl kk.1) (bl kk.2))) ||
                sepsZ.any (fun q => (!kk.1 || q.1) && (!kk.2 || q.2)))) := by
            rw [List.mem_filter]; refine ⟨hkk, ?_⟩; simp only [hbud, Bool.false_or, hseps1, Bool.not_false]
          rcases hrest with hempty | hallRem
          · rw [List.isEmpty_iff] at hempty; rw [hempty] at hmemRem; cases hmemRem
          · have hkk_ok := List.all_eq_true.mp hallRem kk hmemRem
            simp only [Bool.or_eq_true] at hkk_ok
            rcases hkk_ok with (hcut | hnext) | hkw
            · obtain ⟨cz, hcz, hczok⟩ := List.any_eq_true.mp hcut
              simp only [mkCutsZ, mkCutsP, mkCutsS, List.mem_filterMap] at hcz
              obtain ⟨⟨d, kp, lt, P, ca, cb, ava, avb⟩, ⟨⟨d1, L, pr, P1, bs, tot⟩, ⟨⟨d2, L2, pr2, P2⟩, hc2, hbad⟩, hall⟩, hczm⟩ := hcz
              cases hlt0 : Nat.blt (Nat.add k pr2) (Nat.add L2 (Nat.add st.1.length 1)) with
              | false => rw [hlt0, Bool.cond_false] at hbad; cases hbad
              | true =>
                rw [hlt0, Bool.cond_true] at hbad
                cases hbd : bad2 (av u d2 P2) st.1 with
                | none => rw [hbd] at hbad; cases hbad
                | some bs' =>
                  rw [hbd] at hbad; cases hbad
                  cases ha2 : allIn2 p.1 p.2.1 bs with
                  | false => rw [ha2, Bool.cond_false] at hall; cases hall
                  | true =>
                    rw [ha2, Bool.cond_true] at hall; cases hall
                    cases hlt1 : Nat.blt (Nat.add k pr2) (Nat.add (Nat.add L2 (sumc d2 st.1)) (cn d2 (nb o p.1 p.2.1))) with
                    | false => rw [hlt1, Bool.cond_false] at hczm; cases hczm
                    | true =>
                      rw [hlt1, Bool.cond_true] at hczm
                      cases hav0 : av u d2 P2 (nb o p.1 p.2.1) || (!(mem1 p.1 bs) && !(mem1 p.2.1 bs)) with
                      | false => rw [hav0, Bool.cond_false] at hczm; cases hczm
                      | true =>
                        rw [hav0, Bool.cond_true] at hczm; cases hczm
                        obtain ⟨i, hi, hi0, hi1, hi2, hg⟩ := hsh2 (d2, L2, pr2, P2) hc2
                        rw [List.any_eq_true]; refine ⟨i, hi, ?_⟩
                        simp only [hintOK, hi0, Bool.cond_false, hi1, Bool.cond_false, hi2, Bool.cond_true, hg, cutEval, Bool.and_eq_true]
                        have hsum : sumc d2 st.1 = cn d2 p.1 + cn d2 p.2.1 + sumc d2 p.2.2 := by
                          rw [←sumc_perm hperm]; simp only [sumc, Nat.add_eq]; omega
                        have hrest_av : p.2.2.all (av u d2 P2) = true := by
                          rw [List.all_eq_true]; intro x hx
                          apply bad2_ok hbd x (hperm.mem_iff.mp (by simp [hx]))
                          intro hxb; rcases allIn2_ok ha2 x hxb with rfl | rfl
                          · exact hndp.1.2 hx
                          · exact hndp.2.1 hx
                        simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq, Nat.add_eq] at hczok hlt0
                        have hka : keepB u d2 P2 kk.1 p.1 = true := by
                          cases hkk1 : kk.1
                          · rfl
                          · rw [hkk1] at hczok
                            have h1 : !(mem1 p.1 bs) = true := by simpa using hczok.1.1
                            simpa [keepB] using bad2_ok hbd p.1 (hperm.mem_iff.mp (by simp)) (not_mem1_ok h1)
                        have hkb : keepB u d2 P2 kk.2 p.2.1 = true := by
                          cases hkk2 : kk.2
                          · rfl
                          · rw [hkk2] at hczok
                            have h2 : !(mem1 p.2.1 bs) = true := by simpa using hczok.1.2
                            simpa [keepB] using bad2_ok hbd p.2.1 (hperm.mem_iff.mp (by simp)) (not_mem1_ok h2)
                        have hsc : (bif av u d2 P2 (nb o p.1 p.2.1) then k + pr2 else k + pr2 + 1) <
                            L2 + ((sumc d2 p.2.2 + cn d2 (nb o p.1 p.2.1)) + (keepC d2 kk.1 p.1 + keepC d2 kk.2 p.2.1)) := by
                          have h1 := hczok.2
                          cases hkk1 : kk.1 <;> cases hkk2 : kk.2 <;> simp only [hkk1, hkk2, keepC, Bool.cond_true, Bool.cond_false] at h1 ⊢ <;> omega
                        refine ⟨?_, ⟨⟨⟨⟨?_, ?_⟩, hka⟩, hkb⟩, hrest_av⟩⟩
                        · rw [Nat.blt_eq]; simp only [Nat.add_eq]; omega
                        · rw [Nat.blt_eq]; simp only [Nat.add_eq]
                          cases havz : av u d2 P2 (nb o p.1 p.2.1) <;> simp only [havz, Bool.cond_true, Bool.cond_false] at hsc <;> omega
                        · cases havz : av u d2 P2 (nb o p.1 p.2.1)
                          · rw [havz, Bool.false_or, Bool.and_eq_true] at hav0
                            simp only [havz, Bool.cond_false, Bool.and_eq_true, Nat.blt_eq, Nat.add_eq] at hsc ⊢
                            exact ⟨⟨hsc, bad2_ok hbd p.1 (hperm.mem_iff.mp (by simp)) (not_mem1_ok hav0.1)⟩,
                              bad2_ok hbd p.2.1 (hperm.mem_iff.mp (by simp)) (not_mem1_ok hav0.2)⟩
                          · rfl
            · simp only [Bool.and_eq_true] at hnext
              obtain ⟨i, hi, hi0⟩ := hsh0 hnext.1
              rw [List.any_eq_true]; refine ⟨i, hi, ?_⟩
              simp only [hintOK, hi0, Bool.cond_true]; exact hnext.2
            · simp only [Bool.and_eq_true] at hkw
              obtain ⟨q, hq, hqok⟩ := List.any_eq_true.mp hkw.2.2
              obtain ⟨i, hi, hi0, hi1, hi2, hg⟩ := hsh3 q hq
              rw [List.any_eq_true]; refine ⟨i, hi, ?_⟩
              simp only [hintOK, hi0, Bool.cond_false, hi1, Bool.cond_false, hi2, Bool.cond_false, hg, Bool.and_eq_true]
              exact ⟨⟨hkw.1.1, hkw.2.1⟩, hqok⟩
        · obtain ⟨qr, hqr, hqok⟩ := List.any_eq_true.mp hseps1
          exact sep_hit qr hqr hqok
    · exact Or.inl (by simpa [Nat.add_zero] using hbud)
def stK {α : Type} (n : Nat) (f : Nat → α) : α :=
  Nat.rec (motive := fun _ => α) (f 0) (fun m _ => f m) (Nat.succ n)
theorem stK_eq {α : Type} (n : Nat) (f : Nat → α) : stK n f = f n := by
  cases n <;> rfl
def avF (u : Bool) (d : Nat) (P : List Nat) (v : Nat) : Bool :=
  stK (Nat.land v d) fun m =>
    Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool)
          (P.any (Nat.beq m))
          (stK (Nat.xor d m) fun dm => P.any (fun x => Nat.beq x m || Nat.beq x dm)) u)
        true (Nat.beq m d))
      true (Nat.beq m 0)
theorem avF_eq (u : Bool) (d : Nat) (P : List Nat) (v : Nat) : avF u d P v = av u d P v := by
  unfold avF av
  dsimp only
  simp only [stK_eq]
  cases h0 : Nat.beq (Nat.land v d) 0 <;> cases hd : Nat.beq (Nat.land v d) d <;> cases u <;> simp [h0, hd]
def cnF (d v : Nat) : Nat :=
  stK (Nat.land v d) fun m =>
    Bool.rec (motive := fun _ => Nat)
      (Bool.rec (motive := fun _ => Nat) 0 1 (Nat.beq m d))
      1 (Nat.beq m 0)
theorem cnF_eq (d v : Nat) : cnF d v = cn d v := by
  unfold cnF cn
  dsimp only
  simp only [stK_eq]
  cases h0 : Nat.beq (Nat.land v d) 0 <;> cases hd : Nat.beq (Nat.land v d) d <;> simp [h0, hd]
def btreeGetF {α : Type} : BTree α → Nat → List α
  | .leaf xs, _ => xs
  | .node l r, i => stK i fun i =>
    Bool.rec (motive := fun _ => List α)
      (btreeGetF r (Nat.shiftRight i 1))
      (btreeGetF l (Nat.shiftRight i 1))
      (Nat.beq (Nat.land i 1) 0)
theorem btreeGetF_eq {α : Type} (t : BTree α) (i : Nat) : btreeGetF t i = t.get i := by
  induction t generalizing i with
  | leaf xs => rfl
  | node l r ihl ihr =>
    unfold btreeGetF BTree.get
    rw [stK_eq]
    cases Nat.beq (Nat.land i 1) 0 <;> simp [ihl, ihr]
def h6AuxF (acc : Nat) : List Nat → Nat
  | [] => Nat.land acc 63
  | x :: xs =>
    stK (Nat.land (Nat.xor (Nat.mul acc 3)
      (Nat.land (Nat.xor (Nat.shiftRight x 29) (Nat.xor (Nat.shiftRight x 61)
        (Nat.xor (Nat.shiftRight x 97) (Nat.shiftRight x 117)))) 63)) 63) fun acc' =>
      h6AuxF acc' xs
theorem h6AuxF_eq (acc : Nat) (l : List Nat) : h6AuxF acc l = h6Aux acc l := by
  induction l generalizing acc with
  | nil => rfl
  | cons x xs ih =>
    unfold h6AuxF h6Aux
    rw [stK_eq]
    exact ih _
def sumcF (d : Nat) : List Nat → Nat
  | [] => 0
  | v :: l => Nat.add (cnF d v) (sumcF d l)
theorem sumcF_eq (d : Nat) (l : List Nat) : sumcF d l = sumc d l := by
  induction l with
  | nil => rfl
  | cons v l ih => simp [sumcF, sumc, cnF_eq, ih]
def mkCutsSF (u : Bool) (k : Nat) (s : List Nat) (cs : List CutV) : List CutS :=
  let sLen1 := Nat.add s.length 1
  cs.filterMap fun c => match c with
    | (d, L, pr, P) =>
      Bool.rec (motive := fun _ => Option CutS) none
        (match bad2 (avF u d P) s with | some bs => some (d, L, pr, P, bs, sumcF d s) | none => none)
        (Nat.blt (Nat.add k pr) (Nat.add L sLen1))
theorem mkCutsSF_eq (u : Bool) (k : Nat) (s : List Nat) (cs : List CutV) :
    mkCutsSF u k s cs = mkCutsS u k s cs := by
  unfold mkCutsSF mkCutsS
  dsimp only
  congr 1; funext c
  rcases c with ⟨d, L, pr, P⟩
  have hav : avF u d P = av u d P := funext (avF_eq u d P)
  cases h : Nat.blt (Nat.add k pr) (Nat.add L (Nat.add s.length 1)) <;> simp [h, hav, sumcF_eq]
def mkCutsPF (k a b : Nat) (cutsS : List CutS) : List CutP0 :=
  cutsS.filterMap fun c => match c with
    | (d, L, pr, P, bs, tot) =>
      Bool.rec (motive := fun _ => Option CutP0) none
        (some (d, Nat.add k pr, Nat.add L tot, P, cnF d a, cnF d b, !(mem1 a bs), !(mem1 b bs)))
        (allIn2 a b bs)
theorem mkCutsPF_eq (k a b : Nat) (cutsS : List CutS) :
    mkCutsPF k a b cutsS = mkCutsP k a b cutsS := by
  unfold mkCutsPF mkCutsP
  congr 1; funext c
  rcases c with ⟨d, L, pr, P, bs, tot⟩
  cases h : allIn2 a b bs <;> simp [h, cnF_eq]
def mkCutsZF (u : Bool) (z : Nat) (cutsP : List CutP0) : List (Nat × Nat × Nat × Nat × Bool × Bool × Bool) :=
  cutsP.filterMap fun c => match c with
    | (d, kp, lt, P, ca, cb, ava, avb) =>
      stK (Nat.add lt (cnF d z)) fun ltz =>
        Bool.rec (motive := fun _ => Option (Nat × Nat × Nat × Nat × Bool × Bool × Bool)) none
          (let avz := avF u d P z
           Bool.rec (motive := fun _ => Option (Nat × Nat × Nat × Nat × Bool × Bool × Bool)) none
             (some (kp, ltz, ca, cb, ava, avb, avz)) (avz || (ava && avb)))
          (Nat.blt kp ltz)
theorem mkCutsZF_eq (u : Bool) (z : Nat) (cutsP : List CutP0) :
    mkCutsZF u z cutsP = mkCutsZ u z cutsP := by
  unfold mkCutsZF mkCutsZ
  congr 1; funext c
  rcases c with ⟨d, kp, lt, P, ca, cb, ava, avb⟩
  dsimp only
  simp only [stK_eq, cnF_eq, avF_eq]
  cases Nat.blt kp (Nat.add lt (cn d z))
  · rfl
  · cases av u d P z <;> cases ava <;> cases avb <;> rfl
def pairOKK (u : Bool) (k : Nat) (next : BTree StP) (un : Bool) (sepsS : List SepS) (cutsS : List CutS)
    (kws : List KwD) (s : List Nat) (p : Nat × Nat × List Nat) : Bool :=
  let a := p.1; let b := p.2.1; let rest := p.2.2
  let sepsP := mkSepsP a b sepsS
  let cutsP := mkCutsPF k a b cutsS
  (opsOf u).all fun o =>
    stK (nb o a b) fun z =>
      mem1 z s || Nat.beq z 0 || Nat.beq z full ||
        let sepsZ := mkSepsZ u z sepsP
        sepsZ.any (fun q => q.1 && q.2) ||
          let remK := keeps.filter fun kk =>
            !(Nat.blt k (Nat.add rest.length (Nat.add (bl kk.1) (bl kk.2))) ||
              sepsZ.any (fun q => (!kk.1 || q.1) && (!kk.2 || q.2)))
          remK.isEmpty ||
            let cutsZ := mkCutsZF u z cutsP
            remK.all fun kk =>
              cutsZ.any (fun c => match c with
                | (kp, ltz, ca, cb, ava, avb, avz) =>
                  (!kk.1 || ava) && (!kk.2 || avb) &&
                  Nat.blt (Nat.add (bif avz then kp else Nat.add kp 1)
                    (Nat.add (bif kk.1 then 0 else ca) (bif kk.2 then 0 else cb))) ltz) ||
              (let kid := kidN rest a b z kk.1 kk.2
               (un && stK (h6AuxF 0 kid) fun hk => (btreeGetF next hk).any (fun q => beqL kid q.1)) ||
               (!u && !kws.isEmpty && (Nat.beq kid.length (Nat.add k 1) && kws.any (kwList kid))))
theorem pairOKK_eq (u : Bool) (k : Nat) (next : BTree StP) (un : Bool) (sepsS : List SepS) (cutsS : List CutS)
    (kws : List KwD) (s : List Nat) (p : Nat × Nat × List Nat) :
    pairOKK u k next un sepsS cutsS kws s p = pairOKF u k next un sepsS cutsS kws s p := by
  unfold pairOKK pairOKF
  dsimp only
  simp only [mkCutsPF_eq]
  congr 1; funext o
  simp only [stK_eq, mkCutsZF_eq, h6AuxF_eq, btreeGetF_eq, h6, Bool.or_assoc]
def stOKK (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : BTree StP) (st : StP) : Bool :=
  asc st.1 && !(mem1 T st.1) &&
  let sh := splitHints t st.2
  (pairs st.1).all (pairOKK u k next sh.1 (mkSepsS u st.1 sh.2.1) (mkCutsSF u k st.1 sh.2.2.1) sh.2.2.2 st.1)
theorem stOKK_eq (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : BTree StP) (st : StP) :
    stOKK u T t k next st = stOKF u T t k next st := by
  unfold stOKK stOKF
  simp only [mkCutsSF_eq]
  congr 1; congr 1; funext p
  exact pairOKK_eq ..
def stOKP (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : BTree StP) (p : StP) : Bool :=
  stOKK u T t k next p
def levelOKP (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : BTree StP) (D : List StP) : Bool :=
  D.all (stOKP u T t k next)
theorem levelLeaf {u R T E t k next xs} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hI : LevelNT u T k next) (h : levelOKP u T t k next xs = true) :
    LevelNT u T (k+1) (.leaf xs) := by
  intro _ p hp
  exact stStep hB ht hI (stOKF_sound (stOKK_eq u T t k next p ▸ List.all_eq_true.mp h p hp))
theorem levelEmpty {u T k} : LevelNT u T k (.leaf []) := by
  intro _ _ hp; cases hp
theorem levelNode {u T k l r} (hl : LevelNT u T k l) (hr : LevelNT u T k r) :
    LevelNT u T k (.node l r) := by
  intro b p hp
  unfold BTree.get at hp
  cases hb : Nat.beq (Nat.land b 1) 0
  · rw [hb, Bool.cond_false] at hp; exact hr _ p hp
  · rw [hb, Bool.cond_true] at hp; exact hl _ p hp
theorem lowSearchT {u R T E K D} (hB : baseOK T R E = true) (hI : LevelNT u T K D)
    (b : Nat) (h : (D.get b).any (fun p => beqL (R.map xN) (p.1)) = true) : LowN u R T (K+1) := by
  apply lowOf hB
  obtain ⟨q, hq, e⟩ := List.any_eq_true.mp h
  have := hI b q hq
  rw [←beqL_ok e] at this
  simpa only [rootsW,List.map_map,Function.comp_def] using this
def wiresLe (r s : Row) (w : List Sig) : Prop :=
  ∀ i, bit r (w.getD i zero) = true → bit s (w.getD i zero) = true
theorem mono_step {r s : Row} {w : List Sig} {g : Gate}
    (hg : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (hnot : isNot g = false) (hle : wiresLe r s w) :
    wiresLe r s (w ++ [gv w g]) := by
  have hv : bit r (gv w g) = true → bit s (gv w g) = true := by
    obtain ⟨o, l⟩ := g
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    rcases hg with rfl | rfl | rfl
    · clear hnot
      induction l with
      | nil => simp [gv, bit_one]
      | cons a l ih =>
        change bit r (prime false _ _) = true → bit s (prime false _ _) = true
        simp only [bit_prime, Bool.false_eq_true, ite_false, Bool.and_eq_true]
        exact fun ⟨h1, h2⟩ => ⟨hle a h1, ih h2⟩
    · clear hnot
      induction l with
      | nil => simp [gv, bit_zero]
      | cons a l ih =>
        change bit r (prime true _ _) = true → bit s (prime true _ _) = true
        simp only [bit_prime, ite_true, Bool.or_eq_true]
        exact fun h => h.elim (fun h1 => Or.inl (hle a h1)) (fun h2 => Or.inr (ih h2))
    · simp [isNot] at hnot
  intro i
  simp only [List.getD_eq_getElem?_getD]
  by_cases hi : i < w.length
  · rw [List.getElem?_append_left hi]
    simpa only [List.getD_eq_getElem?_getD] using hle i
  · by_cases heq : i = w.length
    · subst heq
      rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
      simpa using hv
    · rw [List.getElem?_eq_none (by simp; omega)]
      simp [bit_zero]
theorem mono_exec {r s : Row} (gs : List Gate) (w : List Sig)
    (hleg : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (hnot : ∀ g ∈ gs, isNot g = false) (hle : wiresLe r s w) :
    wiresLe r s (execute gs w) := by
  induction gs generalizing w with
  | nil => exact hle
  | cons g gs ih =>
    exact ih (w ++ [gv w g])
      (fun a ha => hleg a (by simp [ha]))
      (fun a ha => hnot a (by simp [ha]))
      (mono_step (hleg g (by simp)) (hnot g (by simp)) hle)
theorem execute_append (gs1 gs2 : List Gate) (w : List Sig) :
    execute (gs1 ++ gs2) w = execute gs2 (execute gs1 w) :=
  List.foldl_append ..
theorem split_one_not (gs : List Gate) (h1 : gs.countP isNot = 1) :
    ∃ gs1 g gs2, gs = gs1 ++ g :: gs2 ∧ isNot g = true ∧
      (∀ x ∈ gs1, isNot x = false) ∧ (∀ x ∈ gs2, isNot x = false) := by
  induction gs with
  | nil => simp at h1
  | cons x xs ih =>
    rw [List.countP_cons] at h1
    cases hx : isNot x
    · simp only [hx, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at h1
      obtain ⟨gs1, g, gs2, rfl, hg, h1', h2'⟩ := ih h1
      exact ⟨x :: gs1, g, gs2, rfl, hg, fun a ha => by rcases List.mem_cons.mp ha with rfl | ha; exact hx; exact h1' a ha, h2'⟩
    · simp only [hx, ↓reduceIte] at h1
      have h0 : xs.countP isNot = 0 := by omega
      have hall : ∀ y ∈ xs, isNot y = false := by
        intro y hy
        cases hy' : isNot y
        · rfl
        · have : 0 < xs.countP isNot := List.countP_pos_iff.mpr ⟨y, hy, hy'⟩
          omega
      exact ⟨[], x, xs, rfl, hx, by simp, hall⟩
theorem wiresLe_append_not {r s : Row} {w : List Sig} {h : Sig}
    (hle : wiresLe r s w) (hn : bit r (neg h) = true → bit s (neg h) = true) :
    wiresLe r s (w ++ [neg h]) := by
  intro i
  simp only [List.getD_eq_getElem?_getD]
  by_cases hi : i < w.length
  · rw [List.getElem?_append_left hi]
    simpa only [List.getD_eq_getElem?_getD] using hle i
  · by_cases heq : i = w.length
    · subst heq
      rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
      simpa using hn
    · rw [List.getElem?_eq_none (by simp; omega)]
      simp [bit_zero]
theorem one_not_collapse {gs : List Gate} {w0 : List Sig} {outIdx : Nat} {T : Sig}
    (hleg : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (h1 : gs.countP isNot = 1)
    (h0r : ∀ r : Row, wiresLe ⟨0, by omega⟩ r w0)
    (hr1 : ∀ r : Row, wiresLe r ⟨127, by omega⟩ w0)
    (hT0 : bit ⟨0, by omega⟩ T = true) (hT1 : bit ⟨127, by omega⟩ T = false)
    (hout : (execute gs w0).getD outIdx zero = T) :
    ∃ gs1, gs1.length < gs.length ∧
      (∀ g ∈ gs1, g ∈ gs) ∧
      (∀ g ∈ gs1, isNot g = false) ∧
      (∃ i, (execute gs1 w0).getD i zero = neg T) := by
  obtain ⟨gs1, g, gs2, rfl, hgnot, h1not, h2not⟩ := split_one_not gs h1
  have hleg1 : ∀ x ∈ gs1, x.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) :=
    fun x hx => hleg x (by simp [hx])
  have hleg2 : ∀ x ∈ gs2, x.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) :=
    fun x hx => hleg x (by simp [hx])
  let w1 := execute gs1 w0
  have hgop : g.op = .not := by cases ho : g.op <;> simp [isNot, ho] at hgnot ⊢
  let h : Sig := (g.inputs.map (fun i => w1.getD i zero)).headD zero
  have hgv : gv w1 g = neg h := by simp [gv, hgop, h]
  have hw2 : execute (gs1 ++ g :: gs2) w0 = execute gs2 (w1 ++ [neg h]) := by
    rw [execute_append]
    change execute gs2 (w1 ++ [gv w1 g]) = _
    rw [hgv]
  have hout2 : (execute gs2 (w1 ++ [neg h])).getD outIdx zero = T := hw2 ▸ hout
  have h0w1 : ∀ r : Row, wiresLe ⟨0, by omega⟩ r w1 :=
    fun r => mono_exec gs1 w0 hleg1 h1not (h0r r)
  have hrw1 : ∀ r : Row, wiresLe r ⟨127, by omega⟩ w1 :=
    fun r => mono_exec gs1 w0 hleg1 h1not (hr1 r)
  have h_eq : h = neg T := by
    have h01_ne : bit ⟨0, by omega⟩ h ≠ bit ⟨127, by omega⟩ h := by
      intro heq
      have hle_all : wiresLe ⟨0, by omega⟩ ⟨127, by omega⟩ (w1 ++ [neg h]) :=
        wiresLe_append_not (h0w1 ⟨127, by omega⟩) (by rw [bit_neg, bit_neg, heq]; exact id)
      have hfinal := mono_exec gs2 (w1 ++ [neg h]) hleg2 h2not hle_all outIdx
      rw [hout2, hT0, hT1] at hfinal
      exact Bool.noConfusion (hfinal rfl)
    have hle_h : bit ⟨0, by omega⟩ h = true → bit ⟨127, by omega⟩ h = true := by
      cases hi : g.inputs with
      | nil => simp [h, hi, bit_zero]
      | cons idx _ =>
        simp only [h, hi, List.map_cons, List.headD_cons]
        exact h0w1 ⟨127, by omega⟩ idx
    have hh0 : bit ⟨0, by omega⟩ h = false := by
      cases hb : bit ⟨0, by omega⟩ h
      · rfl
      · exact False.elim (h01_ne (hb.trans (hle_h hb).symm))
    have hh1 : bit ⟨127, by omega⟩ h = true := by
      cases hb : bit ⟨127, by omega⟩ h
      · exact False.elim (h01_ne (hh0.trans hb.symm))
      · rfl
    apply bit_ext
    intro r
    rw [bit_neg]
    cases hbr : bit r h
    · have hle_r : wiresLe ⟨0, by omega⟩ r (w1 ++ [neg h]) :=
        wiresLe_append_not (h0w1 r) (by rw [bit_neg, bit_neg, hh0, hbr]; exact id)
      have hfin := mono_exec gs2 (w1 ++ [neg h]) hleg2 h2not hle_r outIdx
      rw [hout2, hT0] at hfin
      rw [hfin rfl]; rfl
    · have hle_r : wiresLe r ⟨127, by omega⟩ (w1 ++ [neg h]) :=
        wiresLe_append_not (hrw1 r) (by rw [bit_neg, bit_neg, hbr, hh1]; exact id)
      have hfin := mono_exec gs2 (w1 ++ [neg h]) hleg2 h2not hle_r outIdx
      rw [hout2, hT1] at hfin
      cases htr : bit r T
      · rfl
      · exact Bool.noConfusion (hfin htr)
  refine ⟨gs1, by simp, fun x hx => by simp [hx], h1not, ?_⟩
  cases hi : g.inputs with
  | nil =>
    have : h = zero := by simp [h, hi]
    rw [this] at h_eq
    have := congrArg (bit ⟨127, by omega⟩) h_eq
    rw [bit_zero, bit_neg, hT1] at this
    exact Bool.noConfusion this
  | cons idx _ =>
    refine ⟨idx, ?_⟩
    simpa [h, hi, w1] using h_eq


theorem wiresLe_of_all {r s : Row} {w0 : List Sig}
    (h : w0.all (fun w => !bit r w || bit s w) = true) : wiresLe r s w0 := by
  intro i hi
  simp only [List.getD_eq_getElem?_getD] at hi ⊢
  by_cases hlt : i < w0.length
  · rw [List.getElem?_eq_getElem hlt, Option.getD_some] at hi ⊢
    have hm := List.all_eq_true.mp h w0[i] (List.getElem_mem hlt)
    simp only [Bool.or_eq_true, Bool.not_eq_true'] at hm
    rcases hm with h0 | h1
    · rw [hi] at h0; exact Bool.noConfusion h0
    · exact h1
  · rw [List.getElem?_eq_none (Nat.le_of_not_lt hlt), Option.getD_none, bit_zero] at hi
    exact Bool.noConfusion hi

theorem one_drop_implies_one_not {gs : List Gate} {w0 : List Sig} {outIdx : Nat} {T : Sig}
    {r0 r1 : Row}
    (hleg : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (hle01 : wiresLe r0 r1 w0)
    (hT0 : bit r0 T = true) (hT1 : bit r1 T = false)
    (hout : (execute gs w0).getD outIdx zero = T) :
    1 ≤ gs.countP isNot := by
  by_contra hlt
  have h0 : gs.countP isNot = 0 := by omega
  have hno : ∀ g ∈ gs, isNot g = false := fun g hg =>
    Bool.eq_false_iff.mpr (List.countP_eq_zero.mp h0 g hg)
  have hfin := mono_exec gs w0 hleg hno hle01 outIdx
  rw [hout, hT0, hT1] at hfin
  exact Bool.noConfusion (hfin rfl)

theorem two_drops_implies_two_nots {gs : List Gate} {w0 : List Sig} {outIdx : Nat} {T : Sig}
    {r0 r1 r2 r3 : Row}
    (hleg : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (hle01 : wiresLe r0 r1 w0) (hle12 : wiresLe r1 r2 w0) (hle23 : wiresLe r2 r3 w0)
    (hT0 : bit r0 T = true) (hT1 : bit r1 T = false)
    (hT2 : bit r2 T = true) (hT3 : bit r3 T = false)
    (hout : (execute gs w0).getD outIdx zero = T) :
    2 ≤ gs.countP isNot := by
  have hge1 := one_drop_implies_one_not hleg hle01 hT0 hT1 hout
  by_contra hlt
  have h1 : gs.countP isNot = 1 := by omega
  obtain ⟨gs1, g, gs2, rfl, hgnot, h1not, h2not⟩ := split_one_not gs h1
  have hleg1 : ∀ x ∈ gs1, x.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) :=
    fun x hx => hleg x (by simp [hx])
  have hleg2 : ∀ x ∈ gs2, x.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) :=
    fun x hx => hleg x (by simp [hx])
  let w1 := execute gs1 w0
  have hgop : g.op = .not := by cases ho : g.op <;> simp [isNot, ho] at hgnot ⊢
  let h : Sig := (g.inputs.map (fun i => w1.getD i zero)).headD zero
  have hgv : gv w1 g = neg h := by simp [gv, hgop, h]
  have hout2 : (execute gs2 (w1 ++ [neg h])).getD outIdx zero = T := by
    rw [execute_append] at hout
    change (execute gs2 (w1 ++ [gv w1 g])).getD outIdx zero = T at hout
    rwa [hgv] at hout
  have hw01 : wiresLe r0 r1 w1 := mono_exec gs1 w0 hleg1 h1not hle01
  have hw12 : wiresLe r1 r2 w1 := mono_exec gs1 w0 hleg1 h1not hle12
  have hw23 : wiresLe r2 r3 w1 := mono_exec gs1 w0 hleg1 h1not hle23
  have hh_mono : ∀ {a b : Row}, wiresLe a b w1 → bit a h = true → bit b h = true := by
    intro a b hab
    cases hi : g.inputs with
    | nil => simp [h, hi, bit_zero]
    | cons idx _ => simp only [h, hi, List.map_cons, List.headD_cons]; exact hab idx
  cases hb1 : bit r1 h
  · have hb0 : bit r0 h = false := by
      cases h0 : bit r0 h
      · rfl
      · have := hh_mono hw01 h0; rw [hb1] at this; exact Bool.noConfusion this
    have hle_neg : wiresLe r0 r1 (w1 ++ [neg h]) :=
      wiresLe_append_not hw01 (by rw [bit_neg, bit_neg, hb0, hb1]; exact id)
    have hfin := mono_exec gs2 (w1 ++ [neg h]) hleg2 h2not hle_neg outIdx
    rw [hout2, hT0, hT1] at hfin; exact Bool.noConfusion (hfin rfl)
  · have hb2 : bit r2 h = true := hh_mono hw12 hb1
    have hb3 : bit r3 h = true := hh_mono hw23 hb2
    have hle_neg : wiresLe r2 r3 (w1 ++ [neg h]) :=
      wiresLe_append_not hw23 (by rw [bit_neg, bit_neg, hb2, hb3]; exact id)
    have hfin := mono_exec gs2 (w1 ++ [neg h]) hleg2 h2not hle_neg outIdx
    rw [hout2, hT2, hT3] at hfin; exact Bool.noConfusion (hfin rfl)

namespace LB
abbrev RE {α : Type} : RTree α := RTree.empty
abbrev RL {α : Type} := @RTree.leaf α
abbrev RN {α : Type} := @RTree.node α
abbrev BL {α : Type} := @BTree.leaf α
abbrev BN {α : Type} := @BTree.node α
abbrev LL {u R T E t k next xs} := @levelLeaf u R T E t k next xs
abbrev LN {u T k l r} := @levelNode u T k l r
abbrev K := levelOKP
def w0:=0x8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a
def w1:=0xcccccccccccccccccccccccccccccccc
def w2:=0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
def w3:=0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
def w4:=0xd0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0
def w5:=0xf2f2f2f2f2f2f2f2f2f2f2f2f2f2f2f2
def w6:=0xcececececececececececececececece
def w7:=0x8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c
def w8:=0xf4f4f4f4f4f4f4f4f4f4f4f4f4f4f4f4
def w9:=0xaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeae
def w10:=0x88888888888888888888888888888888
def w11:=0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee
def w12:=0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0
def w13:=0xfafafafafafafafafafafafafafafafa
def w14:=0xa2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2
def w15:=0xb0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0
def w16:=0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0
def w17:=0xfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfc
def w18:=0xc4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4
def w19:=0xdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdc
def w20:=0xbabababababababababababababababa
def w21:=0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a
def w22:=0x30303030303030303030303030303030
def w23:=0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c
def w24:=0x22222222222222222222222222222222
def w25:=0x44444444444444444444444444444444
def w26:=0x50505050505050505050505050505050
def w27:=0xcc40cc40cc40cc40cc40cc40cc40cc40
def w28:=0x55005500550055005500550055005500
def w29:=0xc4c0c4c0c4c0c4c0c4c0c4c0c4c0c4c0
def w30:=0xff00ff00ff00ff00ff00ff00ff00ff00
def w31:=0xc444c444c444c444c444c444c444c444
def w32:=0xf000f000f000f000f000f000f000f000
def w33:=0x50f050f050f050f050f050f050f050f0
def w34:=0xa0f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0
def w35:=0xff50ff50ff50ff50ff50ff50ff50ff50
def w36:=0xaaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa
def w37:=0x50005000500050005000500050005000
def w38:=0xf5f0f5f0f5f0f5f0f5f0f5f0f5f0f5f0
def w39:=0xa000a000a000a000a000a000a000a000
def w40:=0xaf00af00af00af00af00af00af00af00
def w41:=0x5f005f005f005f005f005f005f005f00
def w42:=0xaa00aa00aa00aa00aa00aa00aa00aa00
def w43:=0xfaaafaaafaaafaaafaaafaaafaaafaaa
def w44:=0xf000f000f000f000f000f000f000f0
def w45:=0x33003300330033003300330033003300
def w46:=0xeafac8c8eafac8c8eafac8c8eafac8c8
def w47:=0xf0000000f0000000f0000000f0000000
def w48:=0xa0aeaea0a0aeaea0a0aeaea0a0aeaea
def w49:=0xccffccccccffccccccffccccccffcccc
def w50:=0xeafaeaeaeafaeaeaeafaeaeaeafaeaea
def w51:=0xffff0000ffff0000ffff0000ffff0000
def w52:=0xf0f00000f0f00000f0f00000f0f00000
def w53:=0xff000000ff000000ff000000ff000000
def w54:=0xeeffcccceeffcccceeffcccceeffcccc
def w55:=0xf1003300f1003300f1003300f1003300
def w56:=0xafafafa0afafafa0afafafa0afafafa
def w57:=0xffffff00ffffff00ffffff00ffffff00
def w58:=0xffccffccffccffccffccffccffccffcc
def w59:=0xffffccccffffccccffffccccffffcccc
def w60:=0xf00ff000f00ff000f00ff000f00ff00
def w61:=0xee00ee00ee00ee00ee00ee00ee00ee00
def w62:=0xfafac8c8fafac8c8fafac8c8fafac8c8
def w63:=0xeafaeafaeafaeafaeafaeafaeafaeafa
def w64:=0xfa00fafafa00fafafa00fafafa00fafa
def w65:=0xe000eeeee000eeeee000eeeee000eeee
def w66:=0xf0f000f0f0f000f0f0f000f0f0f000f0
def w67:=0xfa0000fafa0000fafa0000fafa0000fa
def w68:=0xf0f0f000f0f0f000f0f0f000f0f0f0
def w69:=0xf500f500f500f500f500f500f500f500
def w70:=0xff00cc00ff00cc00ff00cc00ff00cc
def w71:=0xfa000000fa000000fa000000fa000000
def w72:=0xfbfa3300fbfa3300fbfa3300fbfa3300
def w73:=0xeecceecceecceecceecceecceecceecc
def w74:=0xf0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c0
def w75:=0xfafaeaeafafaeaeafafaeaeafafaeaea
def w76:=0xf0f0e0c0f0f0e0c0f0f0e0c0f0f0e0c0
def w77:=0xff0fccccff0fccccff0fccccff0fcccc
def w78:=0xeeffeeeeeeffeeeeeeffeeeeeeffeeee
def w79:=0xfffcccc0fffcccc0fffcccc0fffcccc
def w80:=0xfcffccccfcffccccfcffccccfcffcccc
def w81:=0xf0ffccccf0ffccccf0ffccccf0ffcccc
def w82:=0x33323300333233003332330033323300
def w83:=0x5544ffcc5544ffcc5544ffcc5544ffcc
def w84:=0xbbaabbaabbaabbaabbaabbaabbaabbaa
def w85:=0xf3f0f3f0f3f0f3f0f3f0f3f0f3f0f3f0
def w86:=0x500ff000500ff000500ff000500ff00
def w87:=0xccfeccccccfeccccccfeccccccfecccc
def w88:=0xfff0ccc0fff0ccc0fff0ccc0fff0ccc
def w89:=0xaaffccccaaffccccaaffccccaaffcccc
def w90:=0xff000000ff000000ff000000ff00
def w91:=0xceffccccceffccccceffccccceffcccc
def w92:=0xa00ff000a00ff000a00ff000a00ff00
def w93:=0xc0f0c0c0c0f0c0c0c0f0c0c0c0f0c0c0
def w94:=0xa0f0f0f0a0f0f0f0a0f0f0f0a0f0f0f0
def w95:=0xc8fac8c8c8fac8c8c8fac8c8c8fac8c8
def w96:=0xff000f00ff000f00ff000f00ff000f00
def w97:=0xfafa00fafafa00fafafa00fafafa00fa
def w98:=0xc0f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0
def w99:=0xe8fae8fae8fae8fae8fae8fae8fae8fa
def w100:=0xfff00000fff00000fff00000fff0000
def w101:=0xc3f0c3f0c3f0c3f0c3f0c3f0c3f0c3f0
def w102:=0xebfaebfaebfaebfaebfaebfaebfaebfa
def w103:=0xe4f5e4e4e4f5e4e4e4f5e4e4e4f5e4e4
def w104:=0xff000000ff000000ff000000ff0000
def w105:=0x55ffcccc55ffcccc55ffcccc55ffcccc
def w106:=0xe4f5c4c4e4f5c4c4e4f5c4c4e4f5c4c4
def w107:=0xffff0000ffff0000ffff0000ffff00
def w108:=0xf5f0f0f0f5f0f0f0f5f0f0f0f5f0f0f0
def w109:=0x5faff0005faff0005faff0005faff00
def w110:=0x5fffa0005fffa0005fffa0005fffa00
def w111:=0x5ffff0005ffff0005ffff0005ffff00
def w112:=0xf000f000f000f000f000f000f000f00
def w113:=0xffcccc00ffcccc00ffcccc00ffcccc
def w114:=0xaa000000aa000000aa000000aa000000
def w115:=0xc0f0c0c0c0f0c0c0c0f0c0c0c0f0c0c
def w116:=0xc0fff0c0c0fff0c0c0fff0c0c0fff0c
def w117:=0xe0fcccc0e0fcccc0e0fcccc0e0fcccc
def w118:=0xcfffcccccfffcccccfffcccccfffcccc
def w119:=0x44554444445544444455444444554444
def w120:=0xafff5000afff5000afff5000afff500
def w121:=0xaffff000affff000affff000affff00
def w122:=0xf5000000f5000000f5000000f5000000
def w123:=0x54554444545544445455444454554444
def w124:=0xf0ff0000f0ff0000f0ff0000f0ff0000
def w125:=0xf000f0f0f000f0f0f000f0f0f000f0f0
def w126:=0xf3f03300f3f03300f3f03300f3f03300
def w127:=0xff0f0000ff0f0000ff0f0000ff0f0000
def w128:=0xfffeffccfffeffccfffeffccfffeffcc
def w129:=0xfefeccccfefeccccfefeccccfefecccc
def w130:=0xfffaff00fffaff00fffaff00fffaff00
def w131:=0x55aa55aa55aa55aa55aa55aa55aa55aa
def w132:=0xa050f0f0a050f0f0a050f0f0a050f0f0
def w133:=0x55ff44cc55ff44cc55ff44cc55ff44cc
def w134:=0xaafafafaaafafafaaafafafaaafafafa
def w135:=0xfcccfcccfcccfcccfcccfcccfcccfccc
def w136:=0xaafa88c8aafa88c8aafa88c8aafa88c8
def w137:=0xa0aff0a0a0aff0a0a0aff0a0a0aff0a
def w138:=0x3b0a3b0a3b0a3b0a3b0a3b0a3b0a3b0a
def w139:=0xddccddccddccddccddccddccddccddcc
def w140:=0xddddccccddddccccddddccccddddcccc
def w141:=0xfafa0000fafa0000fafa0000fafa0000
def w142:=0xfffff000fffff000fffff000fffff00
def w143:=0x1f00ff001f00ff001f00ff001f00ff00
def w144:=0x33303300333033003330330033303300
def w145:=0xafa0afa0afa0afa0afa0afa0afa0afa
def w146:=0xeaea0000eaea0000eaea0000eaea
def w147:=0xfffff000fffff000fffff000fffff000
def w148:=0xf000ff00f000ff00f000ff00f000ff00
def w149:=0xe0f0e0f0e0f0e0f0e0f0e0f0e0f0e0f0
def w150:=0xee0e0e0eee0e0e0eee0e0e0eee0e0e0e
def w151:=0xe0ee00eee0ee00eee0ee00eee0ee00ee
def w152:=0xf0cffcc0f0cffcc0f0cffcc0f0cffcc
def w153:=0xeeff0000eeff0000eeff0000eeff0000
def w154:=0xffcffcc0ffcffcc0ffcffcc0ffcffcc
def w155:=0x2a0a2a0a2a0a2a0a2a0a2a0a2a0a2a0a
def w156:=0x2a0a2a2a2a0a2a2a2a0a2a2a2a0a2a2a
def w157:=0xe0eeeee0e0eeeee0e0eeeee0e0eeeee
def w158:=0xe0feeee0e0feeee0e0feeee0e0feeee
def w159:=0xaaff0000aaff0000aaff0000aaff0000
def w160:=0x1b0a1b0a1b0a1b0a1b0a1b0a1b0a1b0a
def w161:=0x1100ff001100ff001100ff001100ff00
def w162:=0x5500ff005500ff005500ff005500ff00
def w163:=0x5f007f005f007f005f007f005f007f00
def w164:=0xaaffff00aaffff00aaffff00aaffff00
def w165:=0xfac8c8c8fac8c8c8fac8c8c8fac8c8c8
def w166:=0xff001100ff001100ff001100ff001100
def w167:=0xffff1100ffff1100ffff1100ffff1100
def w168:=0xeeccfecceeccfecceeccfecceeccfecc
def w169:=0xafff0000afff0000afff0000afff0000
def w170:=0xaa0a0a0aaa0a0a0aaa0a0a0aaa0a0a0a
def w171:=0xaff0ace0aff0ace0aff0ace0aff0ace
def w172:=0xe00ee000e00ee000e00ee000e00ee00
def w173:=0xeee0e0e0eee0e0e0eee0e0e0eee0e0e
def w174:=0x33223322332233223322332233223322
def w175:=0x88aa88aa88aa88aa88aa88aa88aa88aa
def w176:=0xaa00ff00aa00ff00aa00ff00aa00ff00
def w177:=0xaff0a0a0aff0a0a0aff0a0a0aff0a0a
def w178:=0xfc00cc00fc00cc00fc00cc00fc00cc00
def w179:=0xabaabbaaabaabbaaabaabbaaabaabbaa
def w180:=0xf00ffcc0f00ffcc0f00ffcc0f00ffcc
def w181:=0xf0f30000f0f30000f0f30000f0f30000
def w182:=0xfcccccccfcccccccfcccccccfccccccc
def w183:=0xfcccffccfcccffccfcccffccfcccffcc
def w184:=0xaf00bf00af00bf00af00bf00af00bf00
def w185:=0xaafa0000aafa0000aafa0000aafa0000
def w186:=0xaafaaafaaafaaafaaafaaafaaafaaafa
def w187:=0x504ffcc0504ffcc0504ffcc0504ffcc
def w188:=0xeeeeeee0eeeeeee0eeeeeee0eeeeeee
def w189:=0xff0f0f00ff0f0f00ff0f0f00ff0f0f0
def w190:=0xe0f0c0f0e0f0c0f0e0f0c0f0e0f0c0f0
def w191:=0xfcfcccccfcfcccccfcfcccccfcfccccc
def w192:=0xecccfcccecccfcccecccfcccecccfccc
def w193:=0xe0e00000e0e00000e0e00000e0e00000
def w194:=0xeecccc00eecccc00eecccc00eecccc
def w195:=0xeeeecccceeeecccceeeecccceeeecccc
def w196:=0xfa000000fa000000fa000000fa0000
def w197:=0x55000000550000005500000055000000
def w198:=0xffcc0000ffcc0000ffcc0000ffcc0000
def w199:=0xfff0f000fff0f000fff0f000fff0f00
def w200:=0xffccccccffccccccffccccccffcccccc
def w201:=0xf0c0ffccf0c0ffccf0c0ffccf0c0ffcc
def w202:=0xfcff0000fcff0000fcff0000fcff0000
def w203:=0xef000f00ef000f00ef000f00ef000f00
def w204:=0xaf00ff00af00ff00af00ff00af00ff00
def w205:=0xf00000f0f00000f0f00000f0f00000f0
def w206:=0xe0f0c0c0e0f0c0c0e0f0c0c0e0f0c0c
def w207:=0xff050000ff050000ff050000ff050000
def w208:=0xff0a0000ff0a0000ff0a0000ff0a0000
def w209:=0xfafafa00fafafa00fafafa00fafafa
def w210:=0xccff0000ccff0000ccff0000ccff0000
def w211:=0xf0f0f000f0f0f000f0f0f000f0f0f000
def w212:=0x55554444555544445555444455554444
def w213:=0xeeccffcceeccffcceeccffcceeccffcc
def w214:=0x99aa99aa99aa99aa99aa99aa99aa99aa
def w215:=0xe0f0c0c0e0f0c0c0e0f0c0c0e0f0c0c0
def w216:=0xfac8fac8fac8fac8fac8fac8fac8fac8
def w217:=0xf0000000f0000000f0000000f000000
def w218:=0x5003700050037000500370005003700
def w219:=0x4500ff004500ff004500ff004500ff00
def w220:=0x55aaaaaa55aaaaaa55aaaaaa55aaaaaa
def w221:=0xf0fac0eaf0fac0eaf0fac0eaf0fac0ea
def w222:=0xaaaafafaaaaafafaaaaafafaaaaafafa
def w223:=0xf0ff00ccf0ff00ccf0ff00ccf0ff00cc
def w224:=0xf0f00000f0f00000f0f00000f0f0
def w225:=0xf0000000f0000000f0000000f00000
def w226:=0x33330000333300003333000033330000
def w227:=0x11003300110033001100330011003300
def w228:=0xbbaa3300bbaa3300bbaa3300bbaa3300
def w229:=0xffeeffccffeeffccffeeffccffeeffcc
def w230:=0xf5c4f5c4f5c4f5c4f5c4f5c4f5c4f5c4
def w231:=0xf0fac0c8f0fac0c8f0fac0c8f0fac0c8
def w232:=0xff0ff000ff0ff000ff0ff000ff0ff00
def w233:=0xfff0ff00fff0ff00fff0ff00fff0ff00
def w234:=0x55550000555500005555000055550000
def w235:=0xff0fcc0cff0fcc0cff0fcc0cff0fcc0c
def w236:=0xff110000ff110000ff110000ff110000
def w237:=0xeeee0000eeee0000eeee0000eeee0000
def w238:=0x32320000323200003232000032320000
def w239:=0x30330000303300003033000030330000
def w240:=0xf3f00000f3f00000f3f00000f3f0000
def w241:=0xccfcfcfcccfcfcfcccfcfcfcccfcfcfc
def w242:=0xf0ffc0ccf0ffc0ccf0ffc0ccf0ffc0cc
def w243:=0x31003100310031003100310031003100
def w244:=0xfa00fa00fa00fa00fa00fa00fa00fa00
def w245:=0xfeccfeccfeccfeccfeccfeccfeccfecc
def w246:=0xa8aaa8aaa8aaa8aaa8aaa8aaa8aaa8aa
def w247:=0xfffffa00fffffa00fffffa00fffffa00
def w248:=0xfa00c800fa00c800fa00c800fa00c800
def w249:=0xccccfeccccccfeccccccfeccccccfecc
def w250:=0xc0f0f0f0c0f0f0f0c0f0f0f0c0f0f0f0
def w251:=0xfdccfdccfdccfdccfdccfdccfdccfdcc
def w252:=0xaabb0000aabb0000aabb0000aabb0000
def w253:=0xc8fac8fac8fac8fac8fac8fac8fac8fa
def w254:=0xf0fe00eef0fe00eef0fe00eef0fe00ee
def w255:=0xccfcccfcccfcccfcccfcccfcccfcccfc
def w256:=0xff00ff00ff00ff00ff00ff00ff00ff0
def w257:=0xf00f0000f00f0000f00f0000f00f0000
def w258:=0xff0fff00ff0fff00ff0fff00ff0fff0
def w259:=0xba00ba00ba00ba00ba00ba00ba00ba00
def w260:=0xfe00cc00fe00cc00fe00cc00fe00cc00
def w261:=0xccccfcccccccfcccccccfcccccccfccc
def w262:=0xee00ccccee00ccccee00ccccee00cccc
def w263:=0xf0f05000f0f05000f0f05000f0f05000
def w264:=0xf500d500f500d500f500d500f500d500
def w265:=0xfeccccccfeccccccfeccccccfecccccc
def w266:=0xaafa0a0aaafa0a0aaafa0a0aaafa0a0a
def w267:=0x3003300030033000300330003003300
def w268:=0xfccffcc0fccffcc0fccffcc0fccffcc
def w269:=0xaa88ffccaa88ffccaa88ffccaa88ffcc
def w270:=0xe000e000e000e000e000e000e000e000
def w271:=0xdcccdcccdcccdcccdcccdcccdcccdccc
def w272:=0xfafaaaaafafaaaaafafaaaaafafaaaaa
def w273:=0xaa550000aa550000aa550000aa550000
def w274:=0x55ffff0055ffff0055ffff0055ffff00
def w275:=0xcf00cf00cf00cf00cf00cf00cf00cf00
def w276:=0xc8fafafac8fafafac8fafafac8fafafa
def w277:=0xcfccffcccfccffcccfccffcccfccffcc
def w278:=0xffcfccccffcfccccffcfccccffcfcccc
def w279:=0xf1001100f1001100f1001100f1001100
def w280:=0xee00ee00ee00ee00ee00ee00ee00ee
def w281:=0xaa00aaaaaa00aaaaaa00aaaaaa00aaaa
def w282:=0x50500000505000005050000050500000
def w283:=0x55ff000055ff000055ff000055ff0000
def w284:=0xc4f5c4c4c4f5c4c4c4f5c4c4c4f5c4c4
def w285:=0xfffff500fffff500fffff500fffff500
def w286:=0xf500c400f500c400f500c400f500c400
def w287:=0xff00cc00ff00cc00ff00cc00ff00cc00
def w288:=0xfafafa00fafafa00fafafa00fafafa00
def w289:=0xaafaaaeaaafaaaeaaafaaaeaaafaaaea
def w290:=0x3000300030003000300030003000300
def w291:=0xaafaaaaaaafaaaaaaafaaaaaaafaaaaa
def w292:=0xaaaa0000aaaa0000aaaa0000aaaa0000
def w293:=0xcafacafacafacafacafacafacafacafa
def w294:=0xffaa0000ffaa0000ffaa0000ffaa0000
def w295:=0xfa00ea00fa00ea00fa00ea00fa00ea00
def w296:=0xf0ffff00f0ffff00f0ffff00f0ffff00
def w297:=0xccfcccccccfcccccccfcccccccfccccc
def w298:=0xf003f000f003f000f003f000f003f00
def w299:=0xaaff88ccaaff88ccaaff88ccaaff88cc
def w300:=0xfa000000fa000000fa000000fa00
def w301:=0x5ff000005ff000005ff000005ff0000
def w302:=0xaaaa8888aaaa8888aaaa8888aaaa8888
def w303:=0xc0f0ccccc0f0ccccc0f0ccccc0f0cccc
def w304:=0x55770000557700005577000055770000
def w305:=0xaaffffaaaaffffaaaaffffaaaaffffaa
def w306:=0xffff0000ffff0000ffff0000ffff000
def w307:=0xa8aaa8a8a8aaa8a8a8aaa8a8a8aaa8a8
def w308:=0xf5000000f5000000f5000000f500
def w309:=0xaff00000aff00000aff00000aff0000
def w310:=0x88aa888888aa888888aa888888aa8888
def w311:=0xaaffaaaaaaffaaaaaaffaaaaaaffaaaa
def w312:=0x1003300010033000100330001003300
def w313:=0xee00eeeeee00eeeeee00eeeeee00eeee
def w314:=0x88aacccc88aacccc88aacccc88aacccc
def w315:=0xcdccffcccdccffcccdccffcccdccffcc
def w316:=0xa0ff0000a0ff0000a0ff0000a0ff0000
def w317:=0xcd00ff00cd00ff00cd00ff00cd00ff00
def w318:=0xcf00ff00cf00ff00cf00ff00cf00ff00
def w319:=0xf5c4c4c4f5c4c4c4f5c4c4c4f5c4c4c4
def w320:=0xa0afafa0a0afafa0a0afafa0a0afafa
def w321:=0xfcfc0000fcfc0000fcfc0000fcfc0000
def w322:=0xf0a00000f0a00000f0a00000f0a00000
def w323:=0xf0d0c0c0f0d0c0c0f0d0c0c0f0d0c0c0
def w324:=0xf5f50000f5f50000f5f50000f5f50000
def w325:=0xa0a0f0f0a0a0f0f0a0a0f0f0a0a0f0f0
def w326:=0xfac8fafafac8fafafac8fafafac8fafa
def w327:=0xf0affaa0f0affaa0f0affaa0f0affaa
def w328:=0x11001100110011001100110011001100
def w329:=0xfe00cc00fe00cc00fe00cc00fe00cc
def w330:=0xe0f0e0e0e0f0e0e0e0f0e0e0e0f0e0e
def w331:=0xf3f00000f3f00000f3f00000f3f00000
def w332:=0x55f544f455f544f455f544f455f544f4
def w333:=0xaa0afa0aaa0afa0aaa0afa0aaa0afa0a
def w334:=0xfaf0eac0faf0eac0faf0eac0faf0eac0
def w335:=0xa3a0a3a0a3a0a3a0a3a0a3a0a3a0a3a
def w336:=0xf0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0
def w337:=0xf0505050f0505050f0505050f0505050
def w338:=0xf050f050f050f050f050f050f050f050
def w339:=0xf000c000f000c000f000c000f000c000
def w340:=0xf000f030f000f030f000f030f000f030
def w341:=0xf050c040f050c040f050c040f050c040
def w342:=0xaa0000aaaa0000aaaa0000aaaa0000aa
def w343:=0xf0faf0faf0faf0faf0faf0faf0faf0fa
def w344:=0xf0fafafaf0fafafaf0fafafaf0fafafa
def w345:=0xf5f0d5c0f5f0d5c0f5f0d5c0f5f0d5c0
def w346:=0xeefecccceefecccceefecccceefecccc
def w347:=0xfc00cc00fc00cc00fc00cc00fc00cc
def w348:=0xff000000ff000000ff000000ff00000
def w349:=0x55f544c455f544c455f544c455f544c4
def w350:=0xaa0aaa2aaa0aaa2aaa0aaa2aaa0aaa2a
def w351:=0xba00bababa00bababa00bababa00baba
def w352:=0xafaaffaaafaaffaaafaaffaaafaaffaa
def w353:=0xf050f040f050f040f050f040f050f040
def w354:=0xcc00cccccc00cccccc00cccccc00cccc
def w355:=0xfafa0afafafa0afafafa0afafafa0afa
def w356:=0xf050f000f050f000f050f000f050f000
def w357:=0xc0fcccc0c0fcccc0c0fcccc0c0fcccc
def w358:=0x50504040505040405050404050504040
def w359:=0xf0f00000f0f00000f0f00000f0f0000
def w360:=0xaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0a
def w361:=0xf0000000f0000000f0000000f000
def w362:=0xee0eee0eee0eee0eee0eee0eee0eee0e
def w363:=0xc0f00000c0f00000c0f00000c0f00000
def w364:=0x55445544554455445544554455445544
def w365:=0xececccccececccccececccccececcccc
def w366:=0xa0ff80cca0ff80cca0ff80cca0ff80cc
def w367:=0xa8fc88cca8fc88cca8fc88cca8fc88cc
def w368:=0xf0fffff0f0fffff0f0fffff0f0fffff0
def w369:=0x54555454545554545455545454555454
def w370:=0xbaaabababaaabababaaabababaaababa
def w371:=0xfffcffccfffcffccfffcffccfffcffcc
def w372:=0xfa00fa32fa00fa32fa00fa32fa00fa32
def w373:=0xe0f0e0e0e0f0e0e0e0f0e0e0e0f0e0e0
def w374:=0xeafa0000eafa0000eafa0000eafa
def w375:=0xaff08cc0aff08cc0aff08cc0aff08cc
def w376:=0xeeffeecceeffeecceeffeecceeffeecc
def w377:=0x75305500753055007530550075305500
def w378:=0xffeeccccffeeccccffeeccccffeecccc
def w379:=0x5ff04cc05ff04cc05ff04cc05ff04cc
def w380:=0xffaacc88ffaacc88ffaacc88ffaacc88
def w381:=0xff32ff00ff32ff00ff32ff00ff32ff00
def w382:=0x44544444445444444454444444544444
def w383:=0xff30ff30ff30ff30ff30ff30ff30ff30
def w384:=0xecfcccccecfcccccecfcccccecfccccc
def w385:=0xecffccccecffccccecffccccecffcccc
def w386:=0xfaaafafafaaafafafaaafafafaaafafa
def w387:=0x4455cccc4455cccc4455cccc4455cccc
def w388:=0x4c5f4c4c4c5f4c4c4c5f4c4c4c5f4c4c
def w389:=0xf0c0f0f0f0c0f0f0f0c0f0f0f0c0f0f0
def w390:=0xf0a3f2a0f0a3f2a0f0a3f2a0f0a3f2a
def w391:=0xf0fff0f0f0fff0f0f0fff0f0f0fff0f0
def w392:=0xff0a0a0aff0a0a0aff0a0a0aff0a0a0a
def w393:=0xa0a2a2a0a0a2a2a0a0a2a2a0a0a2a2a
def w394:=0xfff0f000fff0f000fff0f000fff0f0
def w395:=0xf0c0c0c0f0c0c0c0f0c0c0c0f0c0c0c0
def w396:=0xf5f5c4c4f5f5c4c4f5f5c4c4f5f5c4c4
def w397:=0x55aa000055aa000055aa000055aa0000
def w398:=0xfaaa0000faaa0000faaa0000faaa0000
def w399:=0xffaaffaaffaaffaaffaaffaaffaaffaa
def w400:=0xaaffaa00aaffaa00aaffaa00aaffaa
def w401:=0xeeeeee00eeeeee00eeeeee00eeeeee
def w402:=0x22003300220033002200330022003300
def w403:=0x2200ff002200ff002200ff002200ff00
def w404:=0x32003200320032003200320032003200
def w405:=0x33000000330000003300000033000000
def w406:=0x5500f5f05500f5f05500f5f05500f5f0
def w407:=0xaaaaffaaaaaaffaaaaaaffaaaaaaffaa
def w408:=0xaa00bb00aa00bb00aa00bb00aa00bb00
def w409:=0xaa00fa00aa00fa00aa00fa00aa00fa00
def w410:=0xee000000ee000000ee000000ee000000
def w411:=0xe0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0
def w412:=0x3f0f00003f0f00003f0f00003f0f0000
def w413:=0x3f0f33003f0f33003f0f33003f0f3300
def w414:=0xddccffccddccffccddccffccddccffcc
def w415:=0xfff0fff0fff0fff0fff0fff0fff0fff0
def w416:=0xee00cc00ee00cc00ee00cc00ee00cc00
def w417:=0xee00ff00ee00ff00ee00ff00ee00ff00
def w418:=0xfc00fc00fc00fc00fc00fc00fc00fc00
def w419:=0xff55ff00ff55ff00ff55ff00ff55ff00
def w420:=0xec00ec00ec00ec00ec00ec00ec00ec00
def w421:=0xf0c00000f0c00000f0c00000f0c00000
def w422:=0xaa00fa00aa00fa00aa00fa00aa00fa
def w423:=0x5005500050055000500550005005500
def w424:=0xeee0eee0eee0eee0eee0eee0eee0eee
def w425:=0xf0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c
def w426:=0x30000000300000003000000030000000
def w427:=0x30003000300030003000300030003000
def w428:=0xbaaabaaabaaabaaabaaabaaabaaabaaa
def w429:=0x30003300300033003000330030003300
def w430:=0x3000ff003000ff003000ff003000ff00
def w431:=0x32223222322232223222322232223222
def w432:=0x32323232323232323232323232323232
def w433:=0xf1f0f1f0f1f0f1f0f1f0f1f0f1f0f1f0
def w434:=0xcfcccfcccfcccfcccfcccfcccfcccfcc
def w435:=0xcfcfcccccfcfcccccfcfcccccfcfcccc
def w436:=0xabaaabaaabaaabaaabaaabaaabaaabaa
def w437:=0xa000f000a000f000a000f000a000f000
def w438:=0xa000ff00a000ff00a000ff00a000ff00
def w439:=0xf000a000f000a000f000a000f000a000
def w440:=0xccddccccccddccccccddccccccddcccc
def w441:=0xaaaafaaaaaaafaaaaaaafaaaaaaafaaa
def w442:=0xaa00aa00aa00aa00aa00aa00aa00aa
def w443:=0xee00cc00ee00cc00ee00cc00ee00cc
def w444:=0x1010f0f01010f0f01010f0f01010f0f0
def w445:=0x3000f0f03000f0f03000f0f03000f0f0
def w446:=0x5000f0f05000f0f05000f0f05000f0f0
def w447:=0xffff00f0ffff00f0ffff00f0ffff00f0
def w448:=0xef00ef00ef00ef00ef00ef00ef00ef00
def w449:=0xff00fff0ff00fff0ff00fff0ff00fff0
def w450:=0xf555f000f555f000f555f000f555f000
def w451:=0x300ff000300ff000300ff000300ff00
def w452:=0x30003030300030303000303030003030
def w453:=0xff0fff00ff0fff00ff0fff00ff0fff00
def w454:=0x33030000330300003303000033030000
def w455:=0x33033300330333003303330033033300
def w456:=0x33110000331100003311000033110000
def w457:=0x33113300331133003311330033113300
def w458:=0xccfeccfeccfeccfeccfeccfeccfeccfe
def w459:=0xdfccdfccdfccdfccdfccdfccdfccdfcc
def w460:=0xdfdfccccdfdfccccdfdfccccdfdfcccc
def w461:=0xfc000000fc000000fc000000fc000000
def w462:=0xaabaaabaaabaaabaaabaaabaaabaaaba
def w463:=0xaaaaaa00aaaaaa00aaaaaa00aaaaaa
def w464:=0xfa00fa00fa00fa00fa00fa00fa00fa
def w465:=0x22002222220022222200222222002222
def w466:=0xcfcf0000cfcf0000cfcf0000cfcf0000
def w467:=0xf010f010f010f010f010f010f010f010
def w468:=0xecececececececececececececececec
def w469:=0xf0c0c0c0f0c0c0c0f0c0c0c0f0c0c0c
def w470:=0x22002200220022002200220022002200
def w471:=0xff550000ff550000ff550000ff550000
def w472:=0xf000f050f000f050f000f050f000f050
def w473:=0xfff0ffc0fff0ffc0fff0ffc0fff0ffc0
def w474:=0xfccc0000fccc0000fccc0000fccc0000
def w475:=0xaa88aa88aa88aa88aa88aa88aa88aa88
def w476:=0x5f5f00005f5f00005f5f00005f5f0000
def w477:=0x30300000303000003030000030300000
def w478:=0xfc00fcfcfc00fcfcfc00fcfcfc00fcfc
def w479:=0xffcf0000ffcf0000ffcf0000ffcf0000
def w480:=0xf0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0
def w481:=0xeecc0000eecc0000eecc0000eecc
def w482:=0xffaaaaaaffaaaaaaffaaaaaaffaaaaaa
def w483:=0x55000500550005005500050055000500
def w484:=0x55004400550044005500440055004400
def w485:=0xffff5500ffff5500ffff5500ffff5500
def w486:=0x55444444554444445544444455444444
def w487:=0xdd00dd00dd00dd00dd00dd00dd00dd00
def w488:=0xfa00aa00fa00aa00fa00aa00fa00aa00
def w489:=0xfcfffcfcfcfffcfcfcfffcfcfcfffcfc
def w490:=0xddccccccddccccccddccccccddcccccc
def w491:=0xf000c000f000c000f000c000f000c00
def w492:=0x54445444544454445444544454445444
def w493:=0xff55ff44ff55ff44ff55ff44ff55ff44
def w494:=0xcfcccccccfcccccccfcccccccfcccccc
def w495:=0xeecc0000eecc0000eecc0000eecc0000
def w496:=0xfff0f0f0fff0f0f0fff0f0f0fff0f0f0
def w497:=0xfcccfcfcfcccfcfcfcccfcfcfcccfcfc
def w498:=0xfff0aaa0fff0aaa0fff0aaa0fff0aaa
def w499:=0x33303330333033303330333033303330
def w500:=0xaa888888aa888888aa888888aa888888
def w501:=0xffaa00aaffaa00aaffaa00aaffaa00aa
def w502:=0xaa008800aa008800aa008800aa008800
def w503:=0xcceecceecceecceecceecceecceeccee
def w504:=0xcceeeeeecceeeeeecceeeeeecceeeeee
def w505:=0xeecccccceecccccceecccccceecccccc
def w506:=0xff00aa00ff00aa00ff00aa00ff00aa00
def w507:=0xfaeafaeafaeafaeafaeafaeafaeafaea
def w508:=0xff030000ff030000ff030000ff030000
def w509:=0xffaa0f0affaa0f0affaa0f0affaa0f0a
def w510:=0xff55cc44ff55cc44ff55cc44ff55cc44
def w511:=0xffddccccffddccccffddccccffddcccc
def w512:=0x77550000775500007755000077550000
def w513:=0x77553300775533007755330077553300
def w514:=0x5f4c5f4c5f4c5f4c5f4c5f4c5f4c5f4c
def w515:=0x50f0f00050f0f00050f0f00050f0f0
def w516:=0xf0fff000f0fff000f0fff000f0fff00
def w517:=0xf5f05500f5f05500f5f05500f5f05500
def w518:=0xff30ff00ff30ff00ff30ff00ff30ff00
def w519:=0x330000003300000033000000330000
def w520:=0xfff00000fff00000fff00000fff00000
def w521:=0xffaaff00ffaaff00ffaaff00ffaaff00
def w522:=0xff0faa0aff0faa0aff0faa0aff0faa0a
def w523:=0xffa00000ffa00000ffa00000ffa00000
def w524:=0xffaf0000ffaf0000ffaf0000ffaf0000
def w525:=0xffffeeccffffeeccffffeeccffffeecc
def w526:=0x30ff000030ff000030ff000030ff0000
def w527:=0xb3a0b3a0b3a0b3a0b3a0b3a0b3a0b3a0
def w528:=0xa0f00000a0f00000a0f00000a0f00000
def w529:=0xbaba0000baba0000baba0000baba0000
def w530:=0xcfff0000cfff0000cfff0000cfff0000
def w531:=0xefef0000efef0000efef0000efef0000
def w532:=0x22ff000022ff000022ff000022ff0000
def w533:=0xbbaa0000bbaa0000bbaa0000bbaa0000
def w534:=0x55ff550055ff550055ff550055ff5500
def w535:=0x55f500f055f500f055f500f055f500f0
def w536:=0xf5f5f500f5f5f500f5f5f500f5f5f500
def w537:=0xb0a0b0a0b0a0b0a0b0a0b0a0b0a0b0a0
def w538:=0xccee0000ccee0000ccee0000ccee0000
def w539:=0xccfc0000ccfc0000ccfc0000ccfc0000
def w540:=0xecec0000ecec0000ecec0000ecec0000
def w541:=0x11ff000011ff000011ff000011ff0000
def w542:=0xdcdcccccdcdcccccdcdcccccdcdccccc
def w543:=0xf030f000f030f000f030f000f030f0
def w544:=0xf050f000f050f000f050f000f050f0
def w545:=0xf0fff000f0fff000f0fff000f0fff0
def w546:=0x10f010f010f010f010f010f010f010f0
def w547:=0x50f000f050f000f050f000f050f000f0
def w548:=0xff220000ff220000ff220000ff220000
def w549:=0xff300000ff300000ff300000ff300000
def w550:=0xaafa0000aafa0000aafa0000aafa
def w551:=0xf000c000f000c000f000c000f000c0
def w552:=0x3ff000003ff000003ff000003ff0000
def w553:=0xf0fff000f0fff000f0fff000f0fff000
def w554:=0xfffcccccfffcccccfffcccccfffccccc
def w555:=0xddffccccddffccccddffccccddffcccc
def w556:=0x11110000111100001111000011110000
def w557:=0x22330000223300002233000022330000
def w558:=0x30203020302030203020302030203020
def w559:=0xfdfdccccfdfdccccfdfdccccfdfdcccc
def w560:=0xfafaaafafafaaafafafaaafafafaaafa
def w561:=0x11330000113300001133000011330000
def w562:=0x31310000313100003131000031310000
def w563:=0x33203320332033203320332033203320
def w564:=0x30f0f00030f0f00030f0f00030f0f0
def w565:=0xfcfcfc00fcfcfc00fcfcfc00fcfcfc
def w566:=0x44544454445444544454445444544454
def w567:=0x54544444545444445454444454544444
def w568:=0xfafafaaafafafaaafafafaaafafafaaa
def w569:=0x303030003030300030303000303030
def w570:=0x3330000033300000333000003330000
def w571:=0x20203030202030302020303020203030
def w572:=0x20302030203020302030203020302030
def w573:=0x33023302330233023302330233023302
def w574:=0x33220000332200003322000033220000
def w575:=0x33223300332233003322330033223300
def w576:=0x33300000333000003330000033300000
def w577:=0x4400cccc4400cccc4400cccc4400cccc
def w578:=0xaaffaa00aaffaa00aaffaa00aaffaa00
def w579:=0xff50ff00ff50ff00ff50ff00ff50ff00
def w580:=0xfff000f0fff000f0fff000f0fff000f0
def w581:=0xff0aff0aff0aff0aff0aff0aff0aff0a
def w582:=0xa0a08080a0a08080a0a08080a0a08080
def w583:=0xfff0ccc0fff0ccc0fff0ccc0fff0ccc0
def w584:=0xffee0000ffee0000ffee0000ffee0000
def w585:=0xa0b0a0b0a0b0a0b0a0b0a0b0a0b0a0b0
def w586:=0xaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0a
def w587:=0xf0f05050f0f05050f0f05050f0f05050
def w588:=0xffff0f00ffff0f00ffff0f00ffff0f00
def w589:=0xfafa0000fafa0000fafa0000fafa
def w590:=0x10101010101010101010101010101010
def w591:=0xdddd0000dddd0000dddd0000dddd0000
def w592:=0xff22ff22ff22ff22ff22ff22ff22ff22
def w593:=0xffeeffeeffeeffeeffeeffeeffeeffee
def w594:=0xff005500ff005500ff005500ff005500
def w595:=0xff00f000ff00f000ff00f000ff00f000
def w596:=0xffffaaaaffffaaaaffffaaaaffffaaaa
def w597:=0x300030003000300030003000300030
def w598:=0xff00aa00ff00aa00ff00aa00ff00aa
def w599:=0x550000005500000055000000550000
def w600:=0x500050005000500050005000500050
def w601:=0x55555500555555005555550055555500
def w602:=0xf0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c
def w603:=0xff00ffaaff00ffaaff00ffaaff00ffaa
def w604:=0xffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa0
def w605:=0xff00f000ff00f000ff00f000ff00f0
def w606:=0xf0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a0
def w607:=0xf0f0fafaf0f0fafaf0f0fafaf0f0fafa
def w608:=0xfc00fc00fc00fc00fc00fc00fc00fc
def w609:=0xffaa0000ffaa0000ffaa0000ffaa
def w610:=0xaaaa0000aaaa0000aaaa0000aaaa
def w611:=0xfffff0f0fffff0f0fffff0f0fffff0f0
def w612:=0xffffffff00000000ffffffff00000000
def s1_T : Nat := 0x7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
theorem s1_B : baseOK s1_T s1_R s1_E = true := rfl
def s1_Z : List SliceD := []
theorem s1_Y : ∀ s ∈ s1_Z, SliceN true s1_R s1_T s := by
  intro s hs; cases hs
def s1_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s1_t : Tabs := (0,9,s1_C.map (mkCut true s1_Z),(RN (RN (RN (RN (RL (1,0)) (RL (3,0))) (RL (3,7))) (RN (RL (2,0)) (RL (2,7)))) (RN (RN (RL (6,7)) (RL (4,0))) (RN (RL (5,7)) (RL (1,7))))),RE)
theorem s1_W : TabsP true s1_R s1_T s1_t := ⟨cutsGoodT s1_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s1_D1 : BTree StP := BL []
theorem s1_I1 : LevelNT true s1_T 1 s1_D1 := levelEmpty
noncomputable def s1_G2x0 : List StP :=[([w0,w1,w2],[1,2,8,3,5]),([w3,w1,w4],[1,2,8,3,5]),([w3,w1,w5],[8,3,1,5,6]),([w3,w6,w2],[8,6,1,3,4])]
noncomputable def s1_G2x1 : List StP :=[([w7,w3,w2],[1,3,4,7,5]),([w3,w1,w8],[1,7,8,5,6]),([w9,w1,w2],[1,2,8,7,6])]
noncomputable def s1_G2x2 : List StP :=[([w10,w11,w2],[5,6,9]),([w12,w1,w13],[3,4,7]),([w14,w1,w2],[1,2,8,3,4]),([w3,w15,w1],[1,3,4,7,5]),([w3,w16,w17],[1,2,8]),([w3,w18,w2],[1,2,8,3,4]),([w3,w19,w2],[1,2,8,3,5]),([w20,w1,w2],[1,2,8,3,5])]
noncomputable def s1_D2 : BTree StP :=(BN (BL s1_G2x0) (BN (BL s1_G2x1) (BL s1_G2x2)))
set_option maxHeartbeats 0 in theorem s1_C2x0 : K true s1_T s1_t 1 s1_D1 s1_G2x0 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s1_C2x1 : K true s1_T s1_t 1 s1_D1 s1_G2x1 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s1_C2x2 : K true s1_T s1_t 1 s1_D1 s1_G2x2 = true := by decide +kernel
theorem s1_I2 : LevelNT true s1_T 2 s1_D2 := (LN (LL s1_B s1_W s1_I1 s1_C2x0) (LN (LL s1_B s1_W s1_I1 s1_C2x1) (LL s1_B s1_W s1_I1 s1_C2x2)))
noncomputable def s1_G3x0 : List StP :=[([w21,w3,w1,w2],[0,3,4,1,5,6,2,7]),([w22,w3,w1,w2],[0,1,2,8,3,5,6,4]),([w12,w3,w1,w2],[0,3,4,1,5,6,2]),([w3,w1,w2,w17],[0,1,2,3,5,6,4])]
noncomputable def s1_G3x1 : List StP :=[([w23,w3,w1,w2],[0,1,2,3,5,6,4,8]),([w24,w3,w1,w2],[0,5,6,1,3,4,2,9]),([w25,w3,w1,w2],[0,5,6,1,3,9,4,2]),([w26,w3,w1,w2],[0,3,4,1,7,5,6,2]),([w10,w3,w1,w2],[0,5,6,1,3,4,2]),([w3,w16,w1,w2],[0,1,2,3,5,6,4]),([w3,w1,w11,w2],[0,5,6,1,3,4,2]),([w3,w1,w2,w13],[0,3,4,1,5,6,2])]
noncomputable def s1_D3 : BTree StP :=(BN (BL s1_G3x0) (BL s1_G3x1))
set_option maxHeartbeats 0 in theorem s1_C3x0 : K true s1_T s1_t 2 s1_D2 s1_G3x0 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s1_C3x1 : K true s1_T s1_t 2 s1_D2 s1_G3x1 = true := by decide +kernel
theorem s1_I3 : LevelNT true s1_T 3 s1_D3 := (LN (LL s1_B s1_W s1_I2 s1_C3x0) (LL s1_B s1_W s1_I2 s1_C3x1))
noncomputable def s1_G4x0 : List StP :=[([w3,w1,w2],[0,1,2,3,4,5,6])]
noncomputable def s1_D4 : BTree StP :=(BL s1_G4x0)
set_option maxHeartbeats 0 in theorem s1_C4x0 : K true s1_T s1_t 3 s1_D3 s1_G4x0 = true := by decide +kernel
theorem s1_I4 : LevelNT true s1_T 4 s1_D4 := (LL s1_B s1_W s1_I3 s1_C4x0)
theorem s1_L : LowN true s1_R s1_T 5 := lowSearchT s1_B s1_I4 63 (rfl)
def s2_T : Nat := 0x6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
theorem s2_B : baseOK s2_T s2_R s2_E = true := rfl
def s2_Z : List SliceD := []
theorem s2_Y : ∀ s ∈ s2_Z, SliceN true s2_R s2_T s := by
  intro s hs; cases hs
def s2_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s2_t : Tabs := (0,5,s2_C.map (mkCut true s2_Z),(RN (RN (RN (RL (1,0)) (RL (3,7))) (RL (2,0))) (RN (RL (6,7)) (RL (5,7)))),RE)
theorem s2_W : TabsP true s2_R s2_T s2_t := ⟨cutsGoodT s2_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s2_D0 : BTree StP := BL []
theorem s2_I0 : LevelNT true s2_T 0 s2_D0 := levelEmpty
noncomputable def s2_G1x0 : List StP :=[([w14,w1],[1,5]),([w3,w18],[1,2])]
noncomputable def s2_D1 : BTree StP :=(BL s2_G1x0)
set_option maxHeartbeats 0 in theorem s2_C1x0 : K true s2_T s2_t 0 s2_D0 s2_G1x0 = true := by decide +kernel
theorem s2_I1 : LevelNT true s2_T 1 s2_D1 := (LL s2_B s2_W s2_I0 s2_C1x0)
noncomputable def s2_G2x0 : List StP :=[([w21,w3,w1],[0,3,4,1,5]),([w23,w3,w1],[0,1,2,3,5]),([w12,w3,w1],[3,4,2]),([w3,w16,w1],[1,2,4])]
noncomputable def s2_D2 : BTree StP :=(BL s2_G2x0)
set_option maxHeartbeats 0 in theorem s2_C2x0 : K true s2_T s2_t 1 s2_D1 s2_G2x0 = true := by decide +kernel
theorem s2_I2 : LevelNT true s2_T 2 s2_D2 := (LL s2_B s2_W s2_I1 s2_C2x0)
noncomputable def s2_G3x0 : List StP :=[([w3,w1,w2],[0,1,2,3,4,5])]
noncomputable def s2_D3 : BTree StP :=(BL s2_G3x0)
set_option maxHeartbeats 0 in theorem s2_C3x0 : K true s2_T s2_t 2 s2_D2 s2_G3x0 = true := by decide +kernel
theorem s2_I3 : LevelNT true s2_T 3 s2_D3 := (LL s2_B s2_W s2_I2 s2_C3x0)
theorem s2_L : LowN true s2_R s2_T 4 := lowSearchT s2_B s2_I3 63 (rfl)
def s3_T : Nat := 0x6eea6eea6eea6eea6eea6eea6eea6eea
def s3_R : List Nat := [0,1,2,3]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,2,10)]
theorem s3_B : baseOK s3_T s3_R s3_E = true := rfl
def s3_Z : List SliceD := [(0xcccccccccccccccccccccccccccccccc,5,[0,2,3]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,4,[0,1,3]),(0xff00ff00ff00ff00ff00ff00ff00ff00,4,[0,1,2])]
theorem s3_Y : ∀ s ∈ s3_Z, SliceN true s3_R s3_T s := by
  unfold s3_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=2) s3_B s1_B s1_L rfl,mkSlice (w:=4) s3_B s2_B s2_L rfl,mkSlice (w:=8) s3_B s2_B s2_L rfl,by simp⟩
def s3_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RL (0,[])) (RL (1,[(0,0,2)]))) (RN (RL (0,[(3,0,2)])) (RL (0,[(3,0,1),(2,2,3)])))) (RN (RN (RL (2,[])) (RL (1,[(2,0,2)]))) (RL (2,[(0,0,2)])))) (RN (RN (RN (RL (1,[])) (RL (0,[(0,1,2)]))) (RN (RL (0,[(0,0,1)])) (RL (1,[(2,0,2),(2,1,3)])))) (RN (RN (RL (0,[(3,0,1)])) (RL (0,[(3,0,2),(2,1,3)]))) (RL (0,[(0,0,2)])))))
def s3_t : Tabs := (14,19,s3_C.map (mkCut true s3_Z),(RN (RN (RN (RN (RN (RL (1,0)) (RL (10,15))) (RL (13,15))) (RN (RL (7,15)) (RL (5,4)))) (RN (RN (RN (RL (6,2)) (RL (3,15))) (RL (9,8))) (RN (RL (10,2)) (RL (1,4))))) (RN (RN (RN (RN (RL (14,15)) (RL (14,12))) (RL (3,2))) (RN (RL (10,8)) (RL (6,15)))) (RN (RN (RL (6,4)) (RL (5,0))) (RN (RL (11,15)) (RL (1,8)))))),RE)
theorem s3_W : TabsP true s3_R s3_T s3_t := ⟨cutsGoodT s3_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s3_D2 : BTree StP := BL []
theorem s3_I2 : LevelNT true s3_T 2 s3_D2 := levelEmpty
noncomputable def s3_G3x0 : List StP :=[([w26,w3,w27,w2],[4,5,7,1,12,13,8,26]),([w28,w3,w29,w30],[3,6,1,14,5,11,8,28]),([w3,w31,w2,w30],[1,2,3,4,6,7,33])]
noncomputable def s3_D3 : BTree StP :=(BL s3_G3x0)
set_option maxHeartbeats 0 in theorem s3_C3x0 : K true s3_T s3_t 2 s3_D2 s3_G3x0 = true := by decide +kernel
theorem s3_I3 : LevelNT true s3_T 3 s3_D3 := (LL s3_B s3_W s3_I2 s3_C3x0)
noncomputable def s3_G4x0 : List StP :=[([w26,w3,w1,w32,w30],[4,9,1,3,11,8,15,5,7,17,22]),([w33,w3,w1,w2,w30],[1,4,7,6,13,16,10,3,5,8,19,28]),([w34,w3,w1,w2,w30],[1,4,5,7,6,13,10,3])]
noncomputable def s3_G4x1 : List StP :=[([w26,w12,w3,w1,w30],[4,9,5,7,15,12,3,26]),([w26,w3,w1,w2,w35],[0,4,5,7,6,1,10,12,14,8,26,28])]
noncomputable def s3_G4x2 : List StP :=[([w36,w3,w1,w2,w30],[0,3,4,7,9,2,1,14,5,6,8,17,30,20,22]),([w37,w3,w1,w2,w30],[4,1,3,18,8,11,10,6,2,26,28]),([w28,w34,w3,w1,w30],[4,6,1,3,8,10,14,5,11,7,21]),([w28,w3,w1,w38,w30],[0,4,3,6,8,1,10,14,5,17,26,28]),([w39,w3,w1,w2,w30],[4,9,3,1,11,15,5,7,6,8,2,26])]
noncomputable def s3_G4x3 : List StP :=[([w26,w3,w40,w1,w2],[4,6,1,5,7,10,12,13,3,8,22]),([w41,w3,w1,w2,w30],[1,3,4,6,11,15,10,19,5,7,8,26]),([w34,w3,w1,w30],[1,3,4,5,7,6,8,10,13,11,9,31]),([w3,w40,w1,w2,w30],[1,3,4,6,8,11,10,5])]
noncomputable def s3_G4x4 : List StP :=[([w28,w42,w3,w1,w2],[3,4,8,9,6,16,14,7,28]),([w28,w3,w1,w32,w2],[4,1,7,3,5,6,9,15,16,19,14,21]),([w3,w40,w1,w2],[1,3,4,5,7,6,8,10,13,11,9,32]),([w3,w1,w2,w43,w30],[3,4,5,7,9,8,1,6])]
noncomputable def s3_D4 : BTree StP :=(BN (BL s3_G4x0) (BN (BN (BL s3_G4x1) (BN (BL s3_G4x2) (BL s3_G4x3))) (BL s3_G4x4)))
set_option maxHeartbeats 0 in theorem s3_C4x0 : K true s3_T s3_t 3 s3_D3 s3_G4x0 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s3_C4x1 : K true s3_T s3_t 3 s3_D3 s3_G4x1 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s3_C4x2 : K true s3_T s3_t 3 s3_D3 s3_G4x2 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s3_C4x3 : K true s3_T s3_t 3 s3_D3 s3_G4x3 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s3_C4x4 : K true s3_T s3_t 3 s3_D3 s3_G4x4 = true := by decide +kernel
theorem s3_I4 : LevelNT true s3_T 4 s3_D4 := (LN (LL s3_B s3_W s3_I3 s3_C4x0) (LN (LN (LL s3_B s3_W s3_I3 s3_C4x1) (LN (LL s3_B s3_W s3_I3 s3_C4x2) (LL s3_B s3_W s3_I3 s3_C4x3))) (LL s3_B s3_W s3_I3 s3_C4x4)))
noncomputable def s3_G5x0 : List StP :=[([w26,w3,w1,w2,w30],[0,4,5,6,1,7,8,9,10,11,3,2,12,21,23,22]),([w28,w3,w1,w2,w30],[0,3,4,6,1,5,8,10,9,13,11,7,14,22,24,21]),([w12,w3,w1,w2,w30],[0,4,5,7,9,3,1,6,10,11,13,8,15,21,25,26]),([w42,w3,w1,w2,w30],[0,3,4,8,9,1,7,6,10,13,5,11,16,22,27,28]),([w3,w1,w32,w2,w30],[0,1,2,4,9,3,7,6,5,8,21,29,22])]
noncomputable def s3_D5 : BTree StP :=(BL s3_G5x0)
set_option maxHeartbeats 0 in theorem s3_C5x0 : K true s3_T s3_t 4 s3_D4 s3_G5x0 = true := by decide +kernel
theorem s3_I5 : LevelNT true s3_T 5 s3_D5 := (LL s3_B s3_W s3_I4 s3_C5x0)
noncomputable def s3_G6x0 : List StP :=[([w3,w1,w2,w30],[0,1,2,3,4,5,6,7,8,9,20,21,22])]
noncomputable def s3_D6 : BTree StP :=(BL s3_G6x0)
set_option maxHeartbeats 0 in theorem s3_C6x0 : K true s3_T s3_t 5 s3_D5 s3_G6x0 = true := by decide +kernel
theorem s3_I6 : LevelNT true s3_T 6 s3_D6 := (LL s3_B s3_W s3_I5 s3_C6x0)
theorem s3_L : LowN true s3_R s3_T 7 := lowSearchT s3_B s3_I6 5 (rfl)
def s4_T : Nat := 0x1ffa1ffa1ffa1ffa1ffa1ffa1ffa1ffa
def s4_R : List Nat := [0,1,2,3]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,12,14),(2,0,4),(3,0,8)]
theorem s4_B : baseOK s4_T s4_R s4_E = true := rfl
def s4_Z : List SliceD := [(0x33333333333333333333333333333333,5,[0,2,3])]
theorem s4_Y : ∀ s ∈ s4_Z, SliceN true s4_R s4_T s := by
  unfold s4_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s4_B s1_B s1_L rfl,by simp⟩
def s4_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s4_t : Tabs := (1,8,s4_C.map (mkCut true s4_Z),(RN (RN (RN (RL (1,0)) (RL (10,2))) (RN (RL (11,15)) (RL (12,13)))) (RN (RN (RL (4,0)) (RL (12,14))) (RN (RL (5,13)) (RL (3,2))))),RE)
theorem s4_W : TabsP true s4_R s4_T s4_t := ⟨cutsGoodT s4_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s4_D4 : BTree StP := BL []
theorem s4_I4 : LevelNT true s4_T 4 s4_D4 := levelEmpty
noncomputable def s4_G5x0 : List StP :=[([w3,w1,w2,w30],[1,2,3,4,5,6,7,8,9])]
noncomputable def s4_D5 : BTree StP :=(BL s4_G5x0)
set_option maxHeartbeats 0 in theorem s4_C5x0 : K true s4_T s4_t 4 s4_D4 s4_G5x0 = true := by decide +kernel
theorem s4_I5 : LevelNT true s4_T 5 s4_D5 := (LL s4_B s4_W s4_I4 s4_C5x0)
theorem s4_L : LowN true s4_R s4_T 6 := lowSearchT s4_B s4_I5 5 (rfl)
def s5_T : Nat := 0xacacacacacacacacacacacacacacacac
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
theorem s5_B : baseOK s5_T s5_R s5_E = true := rfl
def s5_Z : List SliceD := []
theorem s5_Y : ∀ s ∈ s5_Z, SliceN true s5_R s5_T s := by
  intro s hs; cases hs
def s5_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s5_t : Tabs := (0,4,s5_C.map (mkCut true s5_Z),(RN (RN (RL (2,0)) (RL (5,1))) (RN (RL (2,6)) (RL (3,1)))),RE)
theorem s5_W : TabsP true s5_R s5_T s5_t := ⟨cutsGoodT s5_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s5_D1 : BTree StP := BL []
theorem s5_I1 : LevelNT true s5_T 1 s5_D1 := levelEmpty
noncomputable def s5_G2x0 : List StP :=[([w3,w1,w2],[1,2,3,4])]
noncomputable def s5_D2 : BTree StP :=(BL s5_G2x0)
set_option maxHeartbeats 0 in theorem s5_C2x0 : K true s5_T s5_t 1 s5_D1 s5_G2x0 = true := by decide +kernel
theorem s5_I2 : LevelNT true s5_T 2 s5_D2 := (LL s5_B s5_W s5_I1 s5_C2x0)
theorem s5_L : LowN true s5_R s5_T 3 := lowSearchT s5_B s5_I2 63 (rfl)
def s6_T : Nat := 0x2e2e2e2e2e2e2e2e2e2e2e2e2e2e2e2e
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
theorem s6_B : baseOK s6_T s6_R s6_E = true := rfl
def s6_Z : List SliceD := []
theorem s6_Y : ∀ s ∈ s6_Z, SliceN true s6_R s6_T s := by
  intro s hs; cases hs
def s6_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s6_t : Tabs := (0,4,s6_C.map (mkCut true s6_Z),(RN (RN (RL (1,0)) (RL (5,7))) (RN (RL (2,0)) (RL (5,4)))),RE)
theorem s6_W : TabsP true s6_R s6_T s6_t := ⟨cutsGoodT s6_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s6_D1 : BTree StP := BL []
theorem s6_I1 : LevelNT true s6_T 1 s6_D1 := levelEmpty
noncomputable def s6_G2x0 : List StP :=[([w3,w1,w2],[1,2,3,4])]
noncomputable def s6_D2 : BTree StP :=(BL s6_G2x0)
set_option maxHeartbeats 0 in theorem s6_C2x0 : K true s6_T s6_t 1 s6_D1 s6_G2x0 = true := by decide +kernel
theorem s6_I2 : LevelNT true s6_T 2 s6_D2 := (LL s6_B s6_W s6_I1 s6_C2x0)
theorem s6_L : LowN true s6_R s6_T 3 := lowSearchT s6_B s6_I2 63 (rfl)
def s7_T : Nat := 0x88b088b088b088b088b088b088b088b0
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,0,4),(3,3,11)]
theorem s7_B : baseOK s7_T s7_R s7_E = true := rfl
def s7_Z : List SliceD := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,3,[1,2,3]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,3,[3,1,0])]
theorem s7_Y : ∀ s ∈ s7_Z, SliceN true s7_R s7_T s := by
  unfold s7_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=1) s7_B s5_B s5_L rfl,mkSliceN (w:=4) s7_B s6_B s6_L rfl,by simp⟩
def s7_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RL (0,[])) (RL (1,[])))
def s7_t : Tabs := (2,8,s7_C.map (mkCut true s7_Z),(RN (RN (RN (RL (4,0)) (RL (11,3))) (RN (RL (11,9)) (RL (7,3)))) (RN (RN (RL (4,6)) (RL (7,6))) (RN (RL (4,12)) (RL (11,10))))),RE)
theorem s7_W : TabsP true s7_R s7_T s7_t := ⟨cutsGoodT s7_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s7_D2 : BTree StP := BL []
theorem s7_I2 : LevelNT true s7_T 2 s7_D2 := levelEmpty
noncomputable def s7_G3x0 : List StP :=[([w44,w3,w1,w30],[2,3,6,8,4]),([w10,w1,w2,w30],[1,4,5,7,3])]
noncomputable def s7_D3 : BTree StP :=(BL s7_G3x0)
set_option maxHeartbeats 0 in theorem s7_C3x0 : K true s7_T s7_t 2 s7_D2 s7_G3x0 = true := by decide +kernel
theorem s7_I3 : LevelNT true s7_T 3 s7_D3 := (LL s7_B s7_W s7_I2 s7_C3x0)
noncomputable def s7_G4x0 : List StP :=[([w3,w1,w2,w30],[0,1,2,3,4,5,6,7,8,9,10])]
noncomputable def s7_D4 : BTree StP :=(BL s7_G4x0)
set_option maxHeartbeats 0 in theorem s7_C4x0 : K true s7_T s7_t 3 s7_D3 s7_G4x0 = true := by decide +kernel
theorem s7_I4 : LevelNT true s7_T 4 s7_D4 := (LL s7_B s7_W s7_I3 s7_C4x0)
theorem s7_L : LowN true s7_R s7_T 5 := lowSearchT s7_B s7_I4 5 (rfl)
def s8_T : Nat := 0x3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e
def s8_R : List Nat := [0,1,2]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
theorem s8_B : baseOK s8_T s8_R s8_E = true := rfl
def s8_Z : List SliceD := []
theorem s8_Y : ∀ s ∈ s8_Z, SliceN true s8_R s8_T s := by
  intro s hs; cases hs
def s8_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s8_t : Tabs := (0,6,s8_C.map (mkCut true s8_Z),(RN (RN (RN (RL (1,0)) (RL (3,7))) (RL (5,7))) (RN (RN (RL (2,0)) (RL (4,0))) (RL (2,6)))),RE)
theorem s8_W : TabsP true s8_R s8_T s8_t := ⟨cutsGoodT s8_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s8_D0 : BTree StP := BL []
theorem s8_I0 : LevelNT true s8_T 0 s8_D0 := levelEmpty
noncomputable def s8_G1x0 : List StP :=[([w1,w5],[1,4]),([w6,w2],[1,3])]
noncomputable def s8_D1 : BTree StP :=(BL s8_G1x0)
set_option maxHeartbeats 0 in theorem s8_C1x0 : K true s8_T s8_t 0 s8_D0 s8_G1x0 = true := by decide +kernel
theorem s8_I1 : LevelNT true s8_T 1 s8_D1 := (LL s8_B s8_W s8_I0 s8_C1x0)
noncomputable def s8_G2x0 : List StP :=[([w21,w1,w2],[0,2,3,1,5]),([w24,w1,w2],[0,4,6,1,3]),([w1,w11,w2],[4,6,2]),([w1,w2,w13],[2,3,4])]
noncomputable def s8_D2 : BTree StP :=(BL s8_G2x0)
set_option maxHeartbeats 0 in theorem s8_C2x0 : K true s8_T s8_t 1 s8_D1 s8_G2x0 = true := by decide +kernel
theorem s8_I2 : LevelNT true s8_T 2 s8_D2 := (LL s8_B s8_W s8_I1 s8_C2x0)
noncomputable def s8_G3x0 : List StP :=[([w3,w1,w2],[0,1,2,3,4,5,6])]
noncomputable def s8_D3 : BTree StP :=(BL s8_G3x0)
set_option maxHeartbeats 0 in theorem s8_C3x0 : K true s8_T s8_t 2 s8_D2 s8_G3x0 = true := by decide +kernel
theorem s8_I3 : LevelNT true s8_T 3 s8_D3 := (LL s8_B s8_W s8_I2 s8_C3x0)
theorem s8_L : LowN true s8_R s8_T 4 := lowSearchT s8_B s8_I3 63 (rfl)
def s9_T : Nat := 0x1bfafbc81bfafbc81bfafbc81bfafbc8
def s9_R : List Nat := [0,1,2,3,4]
def s9_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,0,8),(4,1,17)]
theorem s9_B : baseOK s9_T s9_R s9_E = true := rfl
def s9_Z : List SliceD := [(0x33333333333333333333333333333333,7,[3,4,0,2]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,6,[1,0,3,4]),(0xff00ff00ff00ff00ff00ff00ff00ff00,5,[4,2,1,0]),(0x50505050505050505050505050505050,5,[1,3,4]),(0x33330000333300003333000033330000,5,[0,2,3]),(0x22222222222222222222222222222222,4,[3,4,2]),(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0,4,[1,3,4]),(0x30303030303030303030303030303030,4,[3,4,0]),(0xcc00cc00cc00cc00cc00cc00cc00cc00,3,[0,2,4]),(0x55550000555500005555000055550000,3,[2,3,1]),(0x5555000055550000555500005555,3,[2,3,1]),(0xcccc0000cccc0000cccc0000cccc0000,3,[0,2,3]),(0xf0f00000f0f00000f0f00000f0f,3,[0,3,1]),(0xff000000ff000000ff000000ff000000,3,[2,1,0])]
theorem s9_Y : ∀ s ∈ s9_Z, SliceN true s9_R s9_T s := by
  unfold s9_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s9_B s3_B s3_L rfl,mkSlice (w:=4) s9_B s4_B s4_L rfl,mkSliceN (w:=8) s9_B s7_B s7_L rfl,mkSlice (w:=4) s9_B s1_B s1_L rfl,mkSlice (w:=16) s9_B s1_B s1_L rfl,mkSlice (w:=1) s9_B s2_B s2_L rfl,mkSlice (w:=5) s9_B s8_B s8_L rfl,mkSlice (w:=4) s9_B s2_B s2_L rfl,mkSlice (w:=10) s9_B s6_B s6_L rfl,mkSlice (w:=16) s9_B s6_B s6_L rfl,mkSlice (w:=0) s9_B s5_B s5_L rfl,mkSlice (w:=18) s9_B s6_B s6_L rfl,mkSlice (w:=0) s9_B s5_B s5_L rfl,mkSliceN (w:=24) s9_B s5_B s5_L rfl,by simp⟩
def s9_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RN (RN (RL (0,[])) (RL (7,[(0,0,2)]))) (RL (8,[]))) (RN (RL (4,[(2,1,2)])) (RL (0,[(3,0,2),(2,3,4)])))) (RN (RN (RN (RL (6,[])) (RL (0,[(0,2,3),(2,0,4),(2,1,5)]))) (RL (0,[(0,0,3),(3,0,3)]))) (RN (RL (4,[(3,1,2)])) (RL (4,[(2,1,2),(2,0,3)]))))) (RN (RN (RN (RN (RL (2,[])) (RL (0,[(0,0,2),(0,3,4)]))) (RL (3,[(1,0,2)]))) (RN (RL (4,[(2,0,2)])) (RL (3,[(2,0,2)])))) (RN (RN (RN (RL (12,[])) (RL (4,[(0,0,1),(1,0,1)]))) (RL (5,[(0,0,2)]))) (RN (RL (4,[(0,0,2)])) (RL (3,[(0,1,2),(1,1,2)])))))) (RN (RN (RN (RN (RN (RL (4,[])) (RL (0,[(0,0,3),(2,2,4)]))) (RL (3,[(3,0,2)]))) (RN (RL (4,[(3,0,2)])) (RL (6,[(1,0,1)])))) (RN (RN (RN (RL (0,[(0,0,2)])) (RL (3,[(3,0,1),(1,2,3)]))) (RL (0,[(3,0,3),(1,2,4)]))) (RN (RL (4,[(3,0,1)])) (RL (4,[(2,0,2),(1,1,3)]))))) (RN (RN (RN (RN (RL (7,[])) (RL (4,[(0,1,2),(1,1,2)]))) (RL (2,[(0,0,1)]))) (RN (RL (4,[(2,0,1)])) (RL (4,[(3,0,2),(2,1,3)])))) (RN (RN (RN (RL (3,[(2,1,2)])) (RL (5,[(2,1,2)]))) (RL (3,[(0,0,1)]))) (RN (RL (4,[(1,1,2)])) (RL (3,[(3,1,2),(2,0,3)]))))))) (RN (RN (RN (RN (RN (RN (RL (3,[])) (RL (7,[(0,1,2)]))) (RL (3,[(3,0,1)]))) (RN (RL (3,[(3,1,2)])) (RL (0,[(0,2,3),(1,0,4)])))) (RN (RN (RN (RL (0,[(0,2,3)])) (RL (4,[(3,0,2),(1,1,3)]))) (RL (3,[(1,0,1)]))) (RN (RL (1,[(0,2,3)])) (RL (4,[(2,0,1),(2,2,3)]))))) (RN (RN (RN (RN (RL (0,[(3,0,3)])) (RL (7,[(2,0,2)]))) (RL (3,[(2,0,1)]))) (RN (RL (9,[])) (RL (3,[(3,1,2),(1,0,3)])))) (RN (RN (RN (RL (4,[(0,1,2)])) (RL (3,[(2,0,2),(2,1,3)]))) (RL (0,[(0,2,3),(2,0,4)]))) (RN (RL (4,[(1,0,1)])) (RL (2,[(2,2,3)])))))) (RN (RN (RN (RN (RN (RL (0,[(3,0,2)])) (RL (5,[(2,0,2)]))) (RL (3,[(0,1,2)]))) (RN (RL (4,[(1,0,2)])) (RL (6,[(1,0,2)])))) (RN (RN (RN (RL (0,[(0,0,3)])) (RL (3,[(2,1,2),(1,0,3)]))) (RL (3,[(1,1,2)]))) (RN (RL (4,[(0,0,1)])) (RL (5,[(0,1,2)]))))) (RN (RN (RN (RN (RL (5,[])) (RL (4,[(2,0,2),(2,1,3)]))) (RL (0,[(3,0,3),(2,2,4)]))) (RN (RL (10,[])) (RL (4,[(2,1,2),(1,0,3)])))) (RN (RN (RN (RL (13,[])) (RL (5,[(2,1,2),(2,0,3)]))) (RL (3,[(0,0,2)]))) (RN (RL (11,[])) (RL (0,[(0,0,2),(2,2,3)]))))))))
def s9_t : Tabs := (80,117,s9_C.map (mkCut true s9_Z),(RN (RN (RN (RN (RN (RN (RN (RL (3,1)) (RL (14,26))) (RN (RL (3,0)) (RL (28,31)))) (RN (RN (RL (6,4)) (RL (20,18))) (RN (RL (8,2)) (RL (14,0))))) (RN (RN (RN (RL (13,29)) (RL (21,16))) (RN (RL (27,30)) (RL (6,16)))) (RN (RN (RL (22,30)) (RL (17,4))) (RL (21,29))))) (RN (RN (RN (RN (RL (6,2)) (RL (20,30))) (RN (RL (15,31)) (RL (27,29)))) (RN (RN (RL (8,10)) (RL (8,1))) (RN (RL (22,26)) (RL (27,10))))) (RN (RN (RN (RL (9,1)) (RL (19,16))) (RN (RL (6,10)) (RL (3,16)))) (RN (RN (RL (20,16)) (RL (20,5))) (RL (14,4)))))) (RN (RN (RN (RN (RN (RL (3,2)) (RL (11,26))) (RN (RL (6,0)) (RL (15,5)))) (RN (RN (RL (9,29)) (RL (25,16))) (RN (RL (17,29)) (RL (12,16))))) (RN (RN (RN (RL (17,1)) (RL (17,0))) (RN (RL (3,18)) (RL (9,10)))) (RN (RN (RL (12,0)) (RL (28,26))) (RL (19,26))))) (RN (RN (RN (RN (RL (8,0)) (RL (17,5))) (RN (RL (17,16)) (RL (23,18)))) (RN (RN (RL (14,10)) (RL (11,31))) (RL (24,0)))) (RN (RN (RN (RL (12,29)) (RL (17,18))) (RN (RL (3,5)) (RL (3,31)))) (RN (RN (RL (24,26)) (RL (22,2))) (RL (19,31))))))) (RN (RN (RN (RN (RN (RN (RL (28,30)) (RL (23,29))) (RN (RL (27,31)) (RL (25,31)))) (RN (RN (RL (12,4)) (RL (7,31))) (RN (RL (15,29)) (RL (13,0))))) (RN (RN (RN (RL (14,30)) (RL (9,5))) (RN (RL (3,10)) (RL (12,10)))) (RN (RN (RL (9,0)) (RL (24,18))) (RL (21,5))))) (RN (RN (RN (RN (RL (25,29)) (RL (12,30))) (RN (RL (8,26)) (RL (24,29)))) (RN (RN (RL (11,10)) (RL (28,16))) (RL (20,29)))) (RN (RN (RN (RL (20,4)) (RL (24,10))) (RN (RL (6,18)) (RL (27,1)))) (RN (RN (RL (7,2)) (RL (23,30))) (RL (22,31)))))) (RN (RN (RN (RN (RN (RL (28,29)) (RL (8,4))) (RN (RL (11,1)) (RL (21,31)))) (RN (RN (RL (24,16)) (RL (14,31))) (RN (RL (20,0)) (RL (20,1))))) (RN (RN (RN (RL (19,18)) (RL (12,5))) (RN (RL (6,5)) (RL (7,1)))) (RN (RN (RL (13,5)) (RL (22,4))) (RL (11,2))))) (RN (RN (RN (RN (RL (23,31)) (RL (15,10))) (RN (RL (7,5)) (RL (13,4)))) (RN (RN (RL (6,30)) (RL (28,4))) (RL (25,1)))) (RN (RN (RN (RL (22,18)) (RL (15,30))) (RN (RL (8,16)) (RL (6,31)))) (RN (RN (RL (27,26)) (RL (25,26))) (RL (24,30)))))))),RE)
theorem s9_W : TabsP true s9_R s9_T s9_t := ⟨cutsGoodT s9_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s9_D1 : BTree StP := BL []
theorem s9_I1 : LevelNT true s9_T 1 s9_D1 := levelEmpty
noncomputable def s9_G2x0 : List StP :=[([w45,w46,w47],[33,4,111,6])]
noncomputable def s9_D2 : BTree StP :=(BL s9_G2x0)
set_option maxHeartbeats 0 in theorem s9_C2x0 : K true s9_T s9_t 1 s9_D1 s9_G2x0 = true := by decide +kernel
theorem s9_I2 : LevelNT true s9_T 2 s9_D2 := (LL s9_B s9_W s9_I1 s9_C2x0)
noncomputable def s9_G3x0 : List StP :=[([w48,w49,w50,w30],[1,21,7,13,3]),([w45,w46,w32,w51],[0,33,4,7,10,63,48,6]),([w45,w46,w52,w30],[0,33,4,87,6,111,7]),([w45,w46,w2,w53],[0,33,4,24,7,18,111,38]),([w3,w54,w2,w55],[1,70,3,5,24,13,197])]
noncomputable def s9_G3x1 : List StP :=[([w56,w28,w1,w57],[1,21,3,23,7]),([w56,w11,w58,w51],[1,20,3,29,49,90]),([w46,w54,w52,w30],[7,54,87,33,3,21,29,196])]
noncomputable def s9_G3x2 : List StP :=[([w56,w45,w3,w59],[1,111,7,13,5,17,49,19]),([w56,w11,w30,w59],[1,3,7,13,14,29,48,107]),([w60,w49,w50,w30],[1,21,3,22,7]),([w60,w61,w13,w59],[1,3,111,7,87,21,107,22]),([w60,w54,w13,w30],[1,21,3,22,7]),([w45,w3,w47,w62],[7,4,2,33,111,35,24,26,19]),([w45,w63,w47,w59],[0,3,7,4,1,111,49,19,6])]
noncomputable def s9_D3 : BTree StP :=(BN (BL s9_G3x0) (BN (BL s9_G3x1) (BL s9_G3x2)))
set_option maxHeartbeats 0 in theorem s9_C3x0 : K true s9_T s9_t 2 s9_D2 s9_G3x0 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C3x1 : K true s9_T s9_t 2 s9_D2 s9_G3x1 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C3x2 : K true s9_T s9_t 2 s9_D2 s9_G3x2 = true := by decide +kernel
theorem s9_I3 : LevelNT true s9_T 3 s9_D3 := (LN (LL s9_B s9_W s9_I2 s9_C3x0) (LN (LL s9_B s9_W s9_I2 s9_C3x1) (LL s9_B s9_W s9_I2 s9_C3x2)))
noncomputable def s9_G4x0 : List StP :=[([w45,w3,w1,w52,w64],[111,5,75,19,4,1,17,7,49,68,11,63]),([w45,w63,w2,w53,w59],[0,3,7,6,31,4,1,111,17,27,9]),([w3,w1,w52,w64,w58],[111,52,5,11,75,12,1]),([w1,w65,w13,w30,w51],[1,31,3,32,7,19,89,13])]
noncomputable def s9_G4x1 : List StP :=[([w45,w63,w52,w30,w59],[0,3,4,1,87,69,78,7,19,36,6,130]),([w3,w1,w66,w64,w30],[1,24,19,95,21,23,11,82]),([w3,w1,w2,w67,w30],[1,24,22,7,4,9,17,11,112,21])]
noncomputable def s9_G4x2 : List StP :=[([w68,w3,w1,w69,w57],[1,3,5,9,21,102,111]),([w70,w11,w52,w13,w30],[21,1,7,4,13,19,3,17,48,107,29,88,124]),([w3,w1,w2,w71,w72],[1,2,3,4,5,6,24]),([w46,w54,w2,w30,w51],[0,7,54,10,6,3,21,33,5,38,39,169]),([w73,w74,w75,w30,w51],[1,7,25,10,11,3,39,4,5]),([w73,w76,w75,w30,w51],[1,7,25,9,11,3,39,4,5])]
noncomputable def s9_G4x3 : List StP :=[([w45,w3,w52,w2,w77],[1,3,7,69,4,2,111]),([w49,w11,w52,w13,w30],[1,7,100,4,3,19,17,107,87,29,130]),([w49,w78,w52,w13,w30],[7,69,1,4,3,19,17,107,87,29,130])]
noncomputable def s9_G4x4 : List StP :=[([w79,w45,w3,w2,w53],[1,3,4,5,7,9,31,35,24,68,19]),([w45,w3,w47,w2,w80],[3,7,2,4,1,17,111,9]),([w45,w3,w2,w81,w53],[1,3,5,24,7,110,2,17,4]),([w82,w3,w1,w2,w71],[3,4,5,6,24,9,49]),([w83,w84,w2,w30,w51],[1,3,5,6,10,11,21,4,17])]
noncomputable def s9_G4x5 : List StP :=[([w45,w3,w47,w85,w59],[3,4,1,17,68,2,111,7,19]),([w3,w49,w50,w52,w30],[1,7,100,19,21,10,3,5,29]),([w1,w49,w50,w52,w30],[3,4,7,25,19,87,1]),([w49,w50,w52,w30],[0,1,3,4,7,69,19,21,87,130])]
noncomputable def s9_G4x6 : List StP :=[([w86,w3,w87,w2,w30],[1,3,5,21,22,23,6,7]),([w86,w3,w49,w2,w30],[1,3,5,21,22,23,6,7]),([w60,w3,w54,w2,w30],[0,1,3,5,21,22,23,35,7]),([w88,w11,w13,w30,w51],[1,3,7,19,31,13,29,20,107,87,78,4]),([w45,w3,w89,w2,w53],[1,3,5,82,7,6,17,112,85,49,38,9])]
noncomputable def s9_G4x7 : List StP :=[([w90,w3,w91,w2,w69],[1,3,5,24,21,13,10,4,111,35]),([w90,w49,w50,w2,w30],[1,3,6,21,22,47,111,5,7,19,55,130]),([w92,w3,w49,w2,w30],[1,3,5,21,22,23,35,7,4]),([w60,w3,w93,w49,w30],[0,3,1,5,21,22,23,35,7]),([w60,w3,w61,w2,w59],[0,1,3,5,24,7,50,17,111,82,21]),([w45,w94,w3,w53,w59],[3,5,7,31,6,1,17,32,85,9]),([w3,w95,w1,w52,w30],[5,7,8,21,19,10,11,107,4]),([w3,w54,w2,w96,w30],[1,2,3,5,87,22,24])]
noncomputable def s9_G4x8 : List StP :=[([w3,w49,w66,w13,w30],[1,24,7,17,4,21,3,5,112,19,10]),([w3,w49,w2,w97,w30],[1,24,22,7,4,9,17,5,112,21,23]),([w98,w1,w99,w30,w51],[1,7,25,9,10,3,17,39,5])]
noncomputable def s9_G4x9 : List StP :=[([w90,w54,w2,w13,w30],[1,21,6,3,22,111,5,17,7,87,55,130]),([w100,w11,w13,w58,w51],[1,20,3,29,49,90,11]),([w45,w3,w52,w62,w30],[0,4,1,87,21,23,69,2,7,107,19,10,100]),([w28,w49,w52,w13,w30],[1,21,19,3,23,10,111,7,13,29]),([w101,w1,w102,w30,w51],[1,68,9,86,64,3,10,39,5]),([w49,w103,w2,w30,w51],[33,3,4,5,7,69,9,44,10,29])]
noncomputable def s9_G4x10 : List StP :=[([w104,w45,w1,w63,w52],[3,111,4,19,11,25,49,48,75]),([w100,w45,w1,w63,w51],[3,39,7,1,20,111,85,49,19,11,63,6]),([w45,w105,w3,w2,w53],[1,3,5,6,24,9,7,17,85,49]),([w45,w3,w2,w62,w53],[0,1,24,7,6,4,2,17,112,26,9,41]),([w101,w1,w63,w30,w51],[1,3,74,9,6,98,86,39,5,87]),([w106,w54,w2,w30,w51],[5,7,54,10,33,3,109,17,75,29,6,169]),([w54,w52,w13,w30],[0,1,7,54,21,87,3,4,22,29,130,169,196])]
noncomputable def s9_G4x11 : List StP :=[([w107,w3,w1,w108,w30],[1,3,5,24,21,48,22,29,102]),([w109,w3,w1,w2,w30],[1,3,5,24,21,22,23,6,7,9]),([w110,w3,w1,w2,w30],[1,3,5,24,9,20,4,10,29]),([w111,w3,w1,w2,w30],[1,3,5,24,21,48,22,29,6]),([w112,w49,w50,w30,w51],[1,31,3,32,9,111,7,19,27,130]),([w45,w3,w98,w47,w59],[0,3,1,24,6,17,7,5,85,49,68,19]),([w45,w3,w108,w53,w59],[3,5,7,31,102,1,17,6,9]),([w61,w52,w13,w30,w59],[0,1,3,7,78,4,85,49,21,13,107,19,87,29])]
noncomputable def s9_G4x12 : List StP :=[([w113,w45,w114,w3,w2],[5,6,3,7,33,17,82,85,49,15,9,56]),([w107,w94,w3,w1,w30],[1,3,5,82,48,21,29,22,6]),([w115,w3,w49,w66,w30],[3,4,24,7,35,50,1,5,23,120]),([w116,w3,w49,w2,w30],[3,4,17,21,24,9,23,5,7,55]),([w117,w3,w54,w2,w30],[0,3,5,7,57,10,70,1,87,15,50,130,196]),([w45,w3,w118,w47,w2],[1,3,4,7,5,24,9,111,35,49,68]),([w45,w3,w2,w71,w59],[3,5,7,2,4,1,17,6,9]),([w119,w26,w49,w52,w30],[5,4,7,69,19,10,17])]
noncomputable def s9_G4x13 : List StP :=[([w120,w3,w1,w2,w30],[1,3,5,24,21,48,29,117,19]),([w121,w3,w1,w2,w30],[1,3,5,24,21,48,22,29,4]),([w45,w3,w32,w62,w51],[0,1,7,10,63,4,2,29,26,113,84,69]),([w45,w3,w2,w122,w59],[3,5,7,2,4,1,17,111,24,9]),([w123,w1,w74,w124,w30],[33,2,3,4,5,7,57,29])]
noncomputable def s9_G4x14 : List StP :=[([w104,w11,w52,w13,w58],[1,49,11,4,7,25,3,111,89,12,29,88]),([w121,w3,w1,w2,w69],[1,3,5,24,21,48,29,39,4]),([w45,w3,w49,w47,w2],[3,4,1,7,5,24,9,111,35,49,68]),([w45,w3,w49,w125,w52],[3,4,5,24,9,1,111,35,7,49,68]),([w3,w1,w2,w126,w127],[1,2,3,4,5,6,24,48]),([w3,w1,w2,w71,w128],[3,5,6,4,24,7,28,9,1,56]),([w3,w1,w2,w72,w53],[1,2,3,4,5,6,24,7,9])]
noncomputable def s9_G4x15 : List StP :=[([w79,w45,w3,w47,w2],[3,4,7,2,1,17,24,49,19]),([w45,w3,w2,w71,w129],[3,5,7,2,4,1,17,6,9]),([w45,w63,w32,w51,w59],[0,3,7,63,20,4,1,111,9,61,6])]
noncomputable def s9_G4x16 : List StP :=[([w109,w3,w1,w2,w130],[1,3,5,21,22,23,6,7]),([w60,w26,w3,w49,w30],[1,21,5,3,22,23,35,7,4]),([w45,w63,w32,w58,w51],[3,9,11,4,49,39,7,106,61,6]),([w123,w49,w52,w2,w30],[33,2,3,4,7,69,19]),([w131,w132,w1,w30,w51],[1,3,42,54,5,9,17,11,23,50]),([w133,w84,w2,w30,w51],[1,3,5,6,85,69,15,10,17]),([w3,w1,w47,w62,w30],[0,21,4,5,7,2,3,111,45,26,107,19,87,10])]
noncomputable def s9_G4x17 : List StP :=[([w45,w46,w2,w30,w51],[0,33,4,10,6,21,69,7,38,106]),([w28,w1,w47,w13,w57],[0,1,21,3,23,19,10,111,7])]
noncomputable def s9_G4x18 : List StP :=[([w68,w21,w11,w30,w59],[0,1,7,14,13,5,29,109,45,48]),([w115,w60,w3,w49,w30],[3,4,19,24,10,5,23,88,1,7]),([w60,w3,w1,w62,w30],[5,21,4,23,2,111,3,24,7,107,87,10,51]),([w60,w1,w61,w13,w51],[0,1,3,7,41,11,51,39,111,22,63]),([w45,w134,w1,w47,w51],[3,4,1,7,11,63,6,111,49,48,133]),([w45,w63,w32,w135,w51],[3,7,9,11,4,1,49,106,61,39,162]),([w136,w1,w52,w2,w30],[3,4,7,62,21,2,87])]
noncomputable def s9_G4x19 : List StP :=[([w68,w21,w45,w3,w59],[0,1,7,17,13,5,82,3,49,68]),([w137,w3,w49,w2,w30],[1,2,5,24,13,22,4,23])]
noncomputable def s9_G4x20 : List StP :=[([w56,w28,w1,w30,w51],[0,1,31,3,11,23,7,13,75,102,130]),([w138,w139,w2,w30,w51],[1,3,5,6,13,25,39,4]),([w138,w140,w2,w30,w51],[1,3,5,6,85,69,15,10,17]),([w3,w95,w49,w52,w30],[7,100,19,10,4,1,3,21,107,130]),([w3,w1,w125,w141,w58],[3,5,24,11,6,7,28,4,1]),([w11,w125,w13,w58,w51],[1,24,49,4,20,44,11,3,5,12])]
noncomputable def s9_G4x21 : List StP :=[([w60,w1,w63,w30,w51],[1,31,3,32,11,111,7,19,51,126]),([w142,w26,w3,w1,w30],[1,111,19,10,88,17,7,4]),([w142,w3,w1,w13,w30],[1,21,111,48,19,10,3,5,23]),([w143,w1,w13,w30,w51],[1,31,3,32,11,111,7,19,51,126]),([w45,w1,w63,w125,w51],[3,4,24,63,9,6,49,11])]
noncomputable def s9_G4x22 : List StP :=[([w144,w3,w47,w2,w59],[3,7,2,4,1,17,111,9]),([w11,w47,w13,w58,w51],[0,49,4,1,20,3,12,111,51])]
noncomputable def s9_G4x23 : List StP :=[([w145,w11,w32,w58,w51],[49,9,14,1,7,4,3,27,39,63]),([w56,w3,w1,w58,w51],[0,5,11,102,29,7,49,1,48,13,63,116,78])]
noncomputable def s9_G4x24 : List StP :=[([w146,w49,w50,w2,w30],[1,7,28,21,6,3,47,19,15,39,130]),([w56,w45,w3,w1,w51],[0,5,6,11,102,1,7,17,49,48,13,116]),([w56,w3,w1,w30,w147],[1,31,5,9,7,11,13,14,48]),([w56,w3,w1,w30,w57],[0,1,21,5,19,102,7,48,11,116]),([w56,w1,w11,w30,w51],[0,3,7,11,29,13,1,14,17,48]),([w45,w1,w63,w47,w51],[0,3,4,1,7,11,63,6,111,49,48]),([w45,w1,w63,w148,w51],[3,4,19,63,87,6,21,11]),([w138,w1,w149,w30,w51],[1,3,5,102,85,25,39,9,10]),([w3,w150,w2,w58,w51],[1,3,49,11,17,14,66,48,63,29]),([w1,w151,w13,w30,w51],[1,31,3,32,7,51,19,116])]
noncomputable def s9_G4x25 : List StP :=[([w68,w45,w12,w3,w59],[1,5,7,28,82,17,40,49,102]),([w60,w11,w13,w30,w59],[0,1,3,78,22,4,111,7,107,19,116,88,124]),([w152,w11,w13,w30,w51],[1,3,21,11,51,29,6,4,49,107,88]),([w138,w1,w153,w2,w30],[1,3,5,6,85,25,39,15,10])]
noncomputable def s9_G4x26 : List StP :=[([w154,w3,w1,w2,w51],[3,4,5,51,7,25,49,90]),([w155,w45,w2,w53,w59],[3,5,7,2,4,1,17,6,9]),([w45,w1,w63,w124,w30],[3,4,19,87,11,1,7,21,36,63]),([w11,w47,w13,w30,w59],[0,78,1,3,7,4,13,111,48,107,19,116])]
noncomputable def s9_G4x27 : List StP :=[([w68,w45,w3,w49,w2],[3,4,24,9,111,19,5,49]),([w56,w3,w1,w30,w59],[0,5,7,102,6,11,78,1,48,13,19,116]),([w56,w134,w1,w30,w51],[1,31,7,11,13,3,48,19,102,6,130]),([w60,w3,w49,w13,w30],[1,21,111,19,5,24,23,10,3,7]),([w79,w45,w3,w52,w2],[1,3,4,7,69,2,49,19]),([w3,w150,w2,w30,w59],[1,3,105,7,17,87,13,109,48,10])]
noncomputable def s9_G4x28 : List StP :=[([w90,w21,w54,w2,w30],[1,21,5,3,22,23,35,7,6]),([w90,w156,w49,w2,w30],[1,3,5,21,22,23,6,7]),([w115,w3,w49,w47,w30],[3,4,35,2,5,23,1,24,87]),([w157,w3,w49,w2,w30],[1,70,3,15,5,7,28,29]),([w158,w3,w49,w2,w30],[1,70,3,15,5,7,28,19,9]),([w45,w3,w1,w125,w141],[3,4,5,6,24,9,49]),([w1,w106,w2,w30,w51],[33,3,4,5,7,25,29,10,75])]
noncomputable def s9_G4x29 : List StP :=[([w68,w21,w28,w1,w57],[0,1,21,5,23,3,19,35,7,22]),([w68,w21,w11,w58,w51],[0,1,11,18,14,5,29,48,39]),([w21,w49,w50,w30,w51],[1,31,7,9,13,3,5,24,19,15,130]),([w60,w159,w1,w13,w30],[0,1,3,11,21,22,4,7,19,10,75]),([w160,w98,w1,w30,w51],[1,85,25,9,17,10,11,41]),([w45,w26,w3,w47,w59],[7,2,3,5,1,111,17,24,85,19,4]),([w45,w3,w47,w13,w59],[0,7,2,4,1,3,111,35,17,24,13,19])]
noncomputable def s9_D4 : BTree StP :=(BN (BN (BN (BN (BL s9_G4x0) (BN (BL s9_G4x1) (BN (BL s9_G4x2) (BL s9_G4x3)))) (BN (BN (BL s9_G4x4) (BN (BL s9_G4x5) (BL s9_G4x6))) (BL s9_G4x7))) (BN (BN (BN (BL s9_G4x8) (BL s9_G4x9)) (BL s9_G4x10)) (BN (BN (BL s9_G4x11) (BL s9_G4x12)) (BN (BL s9_G4x13) (BN (BL s9_G4x14) (BL s9_G4x15)))))) (BN (BN (BN (BL s9_G4x16) (BN (BN (BL s9_G4x17) (BL s9_G4x18)) (BL s9_G4x19))) (BN (BN (BL s9_G4x20) (BL s9_G4x21)) (BN (BL s9_G4x22) (BN (BL s9_G4x23) (BL s9_G4x24))))) (BN (BN (BL s9_G4x25) (BN (BL s9_G4x26) (BL s9_G4x27))) (BN (BL s9_G4x28) (BL s9_G4x29)))))
set_option maxHeartbeats 0 in theorem s9_C4x0 : K true s9_T s9_t 3 s9_D3 s9_G4x0 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C4x1 : K true s9_T s9_t 3 s9_D3 s9_G4x1 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C4x2 : K true s9_T s9_t 3 s9_D3 s9_G4x2 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C4x3 : K true s9_T s9_t 3 s9_D3 s9_G4x3 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C4x4 : K true s9_T s9_t 3 s9_D3 s9_G4x4 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C4x5 : K true s9_T s9_t 3 s9_D3 s9_G4x5 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C4x6 : K true s9_T s9_t 3 s9_D3 s9_G4x6 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C4x7 : K true s9_T s9_t 3 s9_D3 s9_G4x7 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C4x8 : K true s9_T s9_t 3 s9_D3 s9_G4x8 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C4x9 : K true s9_T s9_t 3 s9_D3 s9_G4x9 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C4x10 : K true s9_T s9_t 3 s9_D3 s9_G4x10 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C4x11 : K true s9_T s9_t 3 s9_D3 s9_G4x11 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C4x12 : K true s9_T s9_t 3 s9_D3 s9_G4x12 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C4x13 : K true s9_T s9_t 3 s9_D3 s9_G4x13 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C4x14 : K true s9_T s9_t 3 s9_D3 s9_G4x14 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C4x15 : K true s9_T s9_t 3 s9_D3 s9_G4x15 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C4x16 : K true s9_T s9_t 3 s9_D3 s9_G4x16 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C4x17 : K true s9_T s9_t 3 s9_D3 s9_G4x17 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C4x18 : K true s9_T s9_t 3 s9_D3 s9_G4x18 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C4x19 : K true s9_T s9_t 3 s9_D3 s9_G4x19 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C4x20 : K true s9_T s9_t 3 s9_D3 s9_G4x20 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C4x21 : K true s9_T s9_t 3 s9_D3 s9_G4x21 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C4x22 : K true s9_T s9_t 3 s9_D3 s9_G4x22 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C4x23 : K true s9_T s9_t 3 s9_D3 s9_G4x23 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C4x24 : K true s9_T s9_t 3 s9_D3 s9_G4x24 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C4x25 : K true s9_T s9_t 3 s9_D3 s9_G4x25 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C4x26 : K true s9_T s9_t 3 s9_D3 s9_G4x26 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C4x27 : K true s9_T s9_t 3 s9_D3 s9_G4x27 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C4x28 : K true s9_T s9_t 3 s9_D3 s9_G4x28 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C4x29 : K true s9_T s9_t 3 s9_D3 s9_G4x29 = true := by decide +kernel
theorem s9_I4 : LevelNT true s9_T 4 s9_D4 := (LN (LN (LN (LN (LL s9_B s9_W s9_I3 s9_C4x0) (LN (LL s9_B s9_W s9_I3 s9_C4x1) (LN (LL s9_B s9_W s9_I3 s9_C4x2) (LL s9_B s9_W s9_I3 s9_C4x3)))) (LN (LN (LL s9_B s9_W s9_I3 s9_C4x4) (LN (LL s9_B s9_W s9_I3 s9_C4x5) (LL s9_B s9_W s9_I3 s9_C4x6))) (LL s9_B s9_W s9_I3 s9_C4x7))) (LN (LN (LN (LL s9_B s9_W s9_I3 s9_C4x8) (LL s9_B s9_W s9_I3 s9_C4x9)) (LL s9_B s9_W s9_I3 s9_C4x10)) (LN (LN (LL s9_B s9_W s9_I3 s9_C4x11) (LL s9_B s9_W s9_I3 s9_C4x12)) (LN (LL s9_B s9_W s9_I3 s9_C4x13) (LN (LL s9_B s9_W s9_I3 s9_C4x14) (LL s9_B s9_W s9_I3 s9_C4x15)))))) (LN (LN (LN (LL s9_B s9_W s9_I3 s9_C4x16) (LN (LN (LL s9_B s9_W s9_I3 s9_C4x17) (LL s9_B s9_W s9_I3 s9_C4x18)) (LL s9_B s9_W s9_I3 s9_C4x19))) (LN (LN (LL s9_B s9_W s9_I3 s9_C4x20) (LL s9_B s9_W s9_I3 s9_C4x21)) (LN (LL s9_B s9_W s9_I3 s9_C4x22) (LN (LL s9_B s9_W s9_I3 s9_C4x23) (LL s9_B s9_W s9_I3 s9_C4x24))))) (LN (LN (LL s9_B s9_W s9_I3 s9_C4x25) (LN (LL s9_B s9_W s9_I3 s9_C4x26) (LL s9_B s9_W s9_I3 s9_C4x27))) (LN (LL s9_B s9_W s9_I3 s9_C4x28) (LL s9_B s9_W s9_I3 s9_C4x29)))))
noncomputable def s9_G5x0 : List StP :=[([w68,w56,w3,w1,w30,w51],[0,1,7,11,102,28,31,14,17,6,3,5,48,19,141]),([w21,w3,w93,w49,w30,w51],[0,7,9,100,10,1,21,5,13,3,35,30,19,34,130]),([w100,w1,w11,w13,w30,w51],[0,3,7,29,1,4,20,13,19,6,17,87,11,98,130]),([w161,w1,w2,w13,w30,w51],[1,11,3,6,21,22,54,4,47,5,24,7,75,14,78,130]),([w45,w3,w32,w85,w58,w51],[3,9,11,4,1,17,25,6,49,68,61,23]),([w162,w84,w1,w2,w30,w51],[1,3,5,10,11,22,23,17,85,57,66,6,4,97]),([w41,w3,w1,w74,w30,w51],[1,2,3,5,10,11,22,23,7,41]),([w163,w3,w1,w74,w30,w51],[1,2,3,5,10,11,22,23,7,41]),([w3,w159,w1,w2,w96,w30],[0,1,3,5,6,11,21,22,24,18,9,75,120]),([w3,w164,w1,w2,w53,w30],[1,3,5,6,11,31,22,9,24,7,21,48,15,120]),([w3,w1,w2,w165,w30,w51],[7,8,21,10,11,39,29,34,4,2,107]),([w3,w73,w2,w166,w51],[1,2,3,5,7,66,11,6,39,14,29,96,139,150,195]),([w3,w73,w2,w30,w167],[1,70,3,5,48,9,6,14,66,39,107,11,29,139,125]),([w3,w168,w2,w30,w51],[1,2,3,5,7,66,70,11,6,39,107,29,168])]
noncomputable def s9_G5x1 : List StP :=[([w90,w3,w169,w1,w2,w30],[1,3,5,6,21,22,11,23,24,7,9,75,57,31]),([w68,w45,w170,w1,w2,w51],[11,1,7,17,14,18,3,4,5,49,48,62,133]),([w107,w3,w1,w47,w2,w30],[1,3,4,11,2,5,23,24,7,21,48,22,9,6]),([w171,w3,w1,w2,w30,w51],[1,2,3,4,5,7,9,11,23,13]),([w172,w3,w1,w2,w30,w51],[1,3,5,11,32,2,23,46,24,21,48,13,9,4,119]),([w173,w3,w1,w2,w30,w51],[1,2,3,4,7,9,11,29,13,16,68]),([w100,w26,w3,w1,w58,w51],[3,5,39,29,111,63,7,49,20,90,1,11,4]),([w100,w3,w1,w13,w58,w51],[0,111,63,5,29,4,7,49,20,90,1,3,24,13,11,25]),([w45,w94,w3,w1,w53,w51],[0,3,5,6,1,7,32,11,8,17,82,85,49,48,100,125]),([w45,w3,w1,w2,w71,w51],[0,3,4,5,6,1,7,11,25,24,49,48,69,120]),([w174,w3,w74,w30,w51],[33,4,1,2,35,6,13,69,10,11]),([w28,w1,w66,w13,w30,w51],[1,11,31,6,3,23,13,54,4,47,5,7,19,75,41,130]),([w28,w1,w2,w97,w30,w51],[1,3,23,11,31,6,26,54,22,4,7,9]),([w28,w1,w2,w13,w53,w57],[0,1,31,6,3,48,4,13,9,47,5,112,7,26,104,83]),([w175,w1,w149,w30,w51],[1,3,5,7,8,9,11,31,102,39,34,17,22,10,126]),([w176,w1,w52,w13,w30,w51],[1,3,11,21,6,22,25,4,2,7,19,75,29,55,20,41,119]),([w3,w159,w1,w2,w53,w58],[3,5,11,6,39,24,7,49,8,1,48,38,27,57,149]),([w3,w1,w151,w2,w30,w51],[0,1,3,5,7,8,11,14,31,29,22]),([w3,w1,w2,w64,w53,w30],[1,75,11,52,34,31,4,24,7,13,9,119]),([w1,w61,w52,w13,w30,w51],[0,1,3,7,4,11,6,32,49,48,13,107,19,29,101,141])]
noncomputable def s9_G5x2 : List StP :=[([w104,w92,w3,w1,w2,w30],[0,1,3,5,21,22,23,11,14,35,7,57,4]),([w104,w21,w11,w2,w58,w51],[1,5,29,3,49,12,24,7,25,38,11,39,55,90,6,124]),([w107,w114,w3,w1,w2,w30],[1,5,6,21,10,11,3,22,82,9,32,120,150]),([w177,w45,w3,w1,w2,w51],[5,24,39,25,9,29,4,1,17,7,49,68,13,11]),([w60,w3,w1,w2,w178,w51],[1,3,5,7,11,57,4,2,28,46,24,49,48,23,119]),([w60,w179,w1,w2,w30,w51],[1,3,5,11,32,2,23,46,24,85,15,57,4,125,126,149]),([w180,w3,w1,w2,w124,w30],[3,4,5,21,57,29,2,7,9,23,11,69,88,124]),([w152,w3,w1,w2,w181,w30],[3,4,5,21,57,29,2,7,9,23,11,69,88,124]),([w45,w3,w159,w1,w2,w53],[3,5,6,24,11,1,7,39,8,85,49,48,100,125,149]),([w45,w3,w1,w149,w32,w51],[3,5,9,25,10,1,7,17,11,85,49,68,61,23,94,162]),([w45,w3,w1,w108,w53,w51],[0,3,102,5,6,1,7,11,53,24,49,48,69,124]),([w45,w3,w47,w2,w182,w51],[3,7,2,4,1,5,29,17,24,11,63,69,131]),([w45,w3,w47,w2,w135,w51],[3,7,2,4,1,5,29,17,24,11,63,69,131]),([w45,w3,w32,w2,w182,w51],[1,3,7,10,11,2,4,17,61,23,25]),([w45,w3,w148,w2,w183,w51],[3,5,21,9,11,4,20,1,17,23,36,2]),([w3,w184,w1,w74,w30,w51],[1,3,5,6,31,32,10,37,11,7]),([w3,w98,w1,w69,w30,w51],[1,3,5,9,14,31,23,102,35,7,126]),([w3,w1,w52,w64,w30],[0,1,5,7,19,95,75,21,4,13,11,23,12,2,141]),([w3,w11,w47,w2,w58,w51],[0,1,3,49,2,5,20,29,12,24,39,63,57,25,66])]
noncomputable def s9_G5x3 : List StP :=[([w90,w185,w186,w1,w2,w30],[1,23,6,21,54,55,3,22,7,9,75,11,150]),([w187,w3,w1,w2,w141,w30],[3,4,5,6,21,57,2,7,9,11,69,56,124]),([w188,w3,w1,w2,w30,w51],[1,2,3,4,5,7,11,28,14,29,48]),([w60,w3,w159,w1,w2,w30],[0,1,3,5,11,21,22,23,14,35,24,7,9,10,57]),([w189,w3,w1,w30,w51],[1,31,3,5,6,7,19,63,65,32,18,11,39]),([w100,w45,w3,w1,w2,w53],[3,5,24,11,4,9,29,7,1,111,49,68,48,75,25,149]),([w45,w3,w98,w1,w124,w30],[0,3,19,10,4,5,25,1,35,7,21,36,23,11,119]),([w162,w94,w3,w1,w30,w51],[1,3,5,11,31,6,22,23,82,7,9,75,57,125]),([w3,w1,w190,w30,w51],[1,3,5,6,7,8,10,11,31,39,17,22,130]),([w3,w49,w52,w2,w191,w30],[3,7,100,11,2,4,5,39,105,87,9,120]),([w3,w49,w52,w2,w80,w30],[0,3,7,100,4,5,2,1,87,9,10,50,130,171]),([w3,w192,w2,w30,w51],[1,2,3,5,7,66,70,11,101,39,22,29,130]),([w1,w193,w13,w30,w51],[0,1,7,25,31,3,11,39,6,41,22,19,73,130,177,194])]
noncomputable def s9_G5x4 : List StP :=[([w90,w3,w1,w2,w64,w30],[0,1,75,11,52,21,34,9,4,24,7,10,57]),([w194,w3,w195,w2,w30,w51],[3,5,7,14,29,96,31,6,1,48,38,10,69,57,4,120,130]),([w196,w86,w3,w1,w2,w30],[0,1,3,5,21,22,23,11,14,6,7,57]),([w104,w86,w3,w1,w2,w30],[0,1,3,5,21,22,23,11,14,6,7,57]),([w107,w197,w3,w1,w2,w30],[0,1,5,2,9,3,82,48,24,21,22,23,10,6,32]),([w107,w28,w3,w1,w2,w53],[1,5,2,13,82,3,48,23,6,7,21,26,22,9,112,120]),([w145,w3,w1,w30,w51,w147],[1,31,5,6,7,102,20,13,15,23,65,72,11]),([w100,w28,w1,w13,w30,w51],[1,31,3,13,4,39,19,23,6,111,7,10,11,41,119]),([w100,w3,w1,w2,w198,w58],[3,5,11,25,4,29,24,9,39,1,111,20]),([w199,w3,w1,w47,w2,w30],[1,3,4,11,2,5,48,18,14,24,21,133]),([w142,w3,w1,w47,w2,w30],[1,3,4,2,11,5,23,24,7,21,48,22,9,133]),([w142,w3,w1,w32,w2,w30],[1,3,9,4,11,2,10,5,24,48,23,53]),([w143,w3,w1,w2,w30,w51],[0,1,3,5,11,31,32,23,29,24,7,9,57,126]),([w45,w3,w1,w153,w32,w2],[3,9,1,7,11,5,25,17,10,85,49,68,61,23,94,162]),([w45,w3,w1,w2,w71,w141],[0,3,4,5,6,1,7,11,25,24,49,69,124]),([w45,w3,w47,w2,w200,w51],[3,7,2,4,1,5,29,17,24,11,63,69,131]),([w45,w3,w47,w2,w58,w51],[3,4,5,49,2,1,29,17,24,7,11,63,69,131]),([w45,w3,w32,w2,w200,w51],[1,3,7,10,11,2,4,17,61,23,25]),([w45,w3,w148,w2,w58,w51],[3,5,9,11,4,21,1,17,23,90,36,20,2]),([w45,w3,w201,w2,w30,w51],[1,3,5,9,11,4,17,21,23,49,36,25,31,2]),([w45,w1,w63,w32,w2,w51],[3,4,9,11,1,7,17,25,49,74,61,10,63,126]),([w41,w3,w1,w2,w53,w57],[1,2,3,5,32,23,9,10,82,7,51,41]),([w3,w98,w1,w202,w30],[1,3,5,7,8,19,10,34,91,4,17,11,29,130]),([w3,w1,w203,w2,w30,w51],[1,3,5,6,31,32,11,7,18,9,149]),([w3,w73,w74,w30,w51],[0,1,2,3,5,7,66,10,11,6,39,107,29,139]),([w3,w73,w76,w30,w51],[0,1,2,3,5,7,66,9,6,11,39,107,10,29,139]),([w204,w1,w52,w13,w30,w51],[1,31,3,32,6,11,25,4,7,19,29,101,41,130])]
noncomputable def s9_G5x5 : List StP :=[([w90,w3,w185,w1,w2,w30],[1,3,5,6,21,22,11,23,24,7,9,75,57,149]),([w107,w3,w1,w205,w2,w30],[1,3,24,48,4,17,11,5,21,22,9,23,65]),([w206,w3,w54,w30,w51],[3,7,10,57,5,6,35,64,96,108,50,1,150,169]),([w100,w3,w1,w47,w2,w58],[3,5,49,11,39,29,4,2,1,111,7,48,25,78,88]),([w45,w3,w1,w2,w207,w51],[3,4,5,6,1,7,20,24,49,11,69,25,133]),([w45,w3,w1,w2,w208,w51],[3,4,5,6,1,7,14,25,24,49,48,69,133]),([w3,w98,w1,w148,w30,w51],[1,3,5,19,14,21,22,23,35,7,10,126]),([w3,w98,w1,w124,w30],[1,3,5,7,8,19,10,4,17,29,21,23,11,130,126]),([w3,w1,w2,w71,w141,w58],[0,3,5,6,4,7,49,2,28,1,24,11,57]),([w3,w11,w125,w2,w58,w51],[0,1,24,18,11,49,2,3,5,39,29,25,66])]
noncomputable def s9_G5x6 : List StP :=[([w209,w45,w3,w1,w2,w51],[11,25,6,32,4,34,1,7,14,5,24,49,48,13,69,62,133]),([w104,w45,w26,w3,w1,w52],[24,19,11,25,1,17,7,13,18,49,48,4]),([w100,w45,w3,w1,w13,w51],[1,7,111,63,5,4,29,13,19,6,3,17,24,49,11,25]),([w45,w34,w3,w1,w32,w51],[3,5,9,23,10,1,7,8,17,85,49,68,113,162]),([w45,w3,w1,w210,w47,w2],[0,3,4,11,1,5,9,25,14,35,7,49,68,48,19]),([w45,w3,w1,w2,w122,w51],[0,3,4,5,1,7,11,25,29,24,49,68,48,63,69,120]),([w45,w3,w32,w85,w135,w51],[3,9,11,4,1,17,68,2,7,61,23]),([w28,w1,w52,w13,w30,w57],[0,1,21,3,23,19,10,48,13,51,14,29,141]),([w28,w1,w211,w13,w30,w51],[1,9,31,6,3,13,4,11,7,26,104,23,10,75,101,41,130]),([w212,w73,w2,w30,w51],[33,2,3,5,7,25,9,6,75,39,107,10,29,119]),([w212,w213,w2,w30,w51],[33,2,3,5,15,25,6,75,96,20,10,39,29,66,139,125]),([w214,w1,w2,w30,w51],[1,3,4,5,85,25,9,6,96,11,17,10,34]),([w3,w1,w215,w30,w51],[1,3,5,6,7,8,10,11,31,39,22,130]),([w3,w1,w52,w216,w30,w51],[5,7,8,21,39,2,4,11,46,19,79,29,6,159]),([w84,w73,w2,w30,w51],[1,3,5,85,25,9,11,6,4,39,17,107,10,29,119])]
noncomputable def s9_G5x7 : List StP :=[([w107,w217,w3,w1,w2,w30],[1,3,5,24,21,48,22,29,31,32,55,6,4,131]),([w107,w112,w3,w1,w2,w53],[1,3,5,48,24,21,22,29,4,7,18,9,23,31,111,120]),([w218,w3,w1,w2,w30,w51],[1,3,5,10,31,6,11,4,7,22,9,23,119,120]),([w86,w3,w1,w2,w30,w130],[1,3,5,21,22,23,6,24,130]),([w86,w3,w1,w2,w30,w57],[1,3,5,21,22,23,6,24,48,119]),([w100,w45,w26,w3,w1,w51],[1,7,3,5,39,29,20,111,85,49,68,19,11,63,6,4]),([w45,w3,w2,w216,w30,w51],[1,9,39,11,4,29,6,7,21,36,10,25,2]),([w219,w3,w1,w2,w30,w51],[1,3,5,10,11,21,22,23,6,7]),([w162,w3,w1,w190,w30,w51],[1,3,5,10,11,21,22,23,6,7]),([w220,w1,w2,w30,w51],[1,3,4,5,7,94,67,14,6,2,17,141]),([w42,w1,w74,w75,w30,w51],[0,1,10,7,25,6,31,4,3,5,13,22,84,75,11,101,41]),([w3,w95,w49,w2,w30,w51],[0,7,100,9,6,10,4,34,1,3,21,107,41,130]),([w3,w1,w74,w221,w30,w51],[1,7,8,22,4,10,11,21,2,5,120,124]),([w3,w1,w2,w71,w130],[0,1,2,3,4,5,6,7,9,28,10,24,130]),([w222,w168,w2,w30,w51],[1,2,3,7,66,15,29,11,6,39,107,139,125])]
noncomputable def s9_G5x8 : List StP :=[([w90,w28,w3,w54,w2,w30],[1,5,21,23,3,10,50,35,24,82,13,22,54,6]),([w60,w3,w49,w2,w30],[0,1,3,5,21,4,9,24,23,10,17,82,22,88,7,130]),([w45,w26,w3,w2,w53,w59],[0,7,2,1,17,24,82,3,6,5,30,85,9,4]),([w45,w83,w3,w2,w30,w51],[0,1,3,5,6,10,11,21,22,17,49,38,36,25,119]),([w45,w186,w1,w32,w2,w51],[3,4,9,11,1,7,17,62,49,74,23,10,99,119]),([w144,w3,w52,w2,w30,w59],[0,3,57,78,4,1,2,17,5,24,36,87,9,23,69,119]),([w3,w84,w2,w53,w30,w59],[5,6,1,17,13,10,50,3,24,7,85,9,4,137]),([w3,w49,w125,w13,w30,w51],[1,7,9,28,31,6,10,3,47,5,24,29,41,4,141])]
noncomputable def s9_G5x9 : List StP :=[([w70,w26,w3,w1,w52,w30],[21,19,3,5,7,11,10,22,23,109,105,48,36,88,4,124,130]),([w113,w3,w11,w2,w53,w30],[5,6,31,3,96,1,7,109,17,105,48,38,13,10,55,130]),([w21,w1,w54,w2,w30,w51],[0,7,10,25,3,5,39,29,4,1,42,50,6,125,130]),([w156,w1,w49,w2,w30,w51],[3,4,5,6,7,25,9,10,1]),([w45,w3,w49,w2,w53],[0,3,4,5,6,24,9,1,7,17,28,49,120]),([w28,w1,w32,w13,w51,w57],[0,1,31,3,9,51,39,20,4,7,104,23,10,11,63]),([w3,w1,w2,w71,w30,w59],[0,3,5,6,4,7,11,78,14,2,1,24,48,9])]
noncomputable def s9_G5x10 : List StP :=[([w104,w3,w1,w52,w13,w58],[0,11,25,24,5,4,7,49,13,19,1,3,29,88,2]),([w60,w3,w1,w2,w223,w30],[3,5,21,22,23,2,24,4,7,9,11,57,88]),([w94,w3,w1,w53,w30,w59],[0,3,5,6,7,31,11,32,14,1,109,82,48,9,50,37])]
noncomputable def s9_G5x11 : List StP :=[([w224,w119,w3,w49,w2,w30],[7,19,9,29,10,69,28,33,1,3,5,17,4]),([w224,w3,w54,w2,w30],[0,1,3,7,17,28,87,10,29,21,50,22,69,5,149,130]),([w225,w3,w1,w2,w126,w51],[0,1,3,4,2,5,6,24,48,57,25,188]),([w104,w1,w11,w52,w13,w30],[0,1,4,3,19,7,11,13,17,24,48,107,87,89,12,29,130,119]),([w86,w226,w3,w1,w2,w30],[3,5,6,10,4,24,57,1,7,21,22,9,23,11,78]),([w86,w3,w1,w2,w129,w30],[3,5,24,10,11,6,57,14,4,1,7,22,23,50,56,2,124]),([w60,w3,w1,w49,w2,w30],[3,5,4,9,24,10,88,23,29,1,7,11,52]),([w60,w3,w1,w2,w80,w30],[3,5,24,10,11,4,2,23,14,1,7,22,50,29,57,88,124]),([w227,w83,w3,w2,w30,w51],[0,3,5,10,11,6,1,21,22,2,17,49,36,25,119]),([w28,w3,w54,w2,w53,w30],[1,2,5,6,10,50,23,3,82,7,26,13,22]),([w3,w228,w2,w30,w229,w51],[3,5,9,14,6,4,1,17,49,21,36,25,119]),([w3,w1,w108,w53,w30,w59],[0,3,5,102,6,7,11,31,14,1,24,48,9,65,50]),([w11,w2,w230,w30,w58,w51],[5,21,9,11,39,29,25,3,42,44,13,23]),([w11,w2,w13,w53,w30,w59],[0,31,1,3,6,7,28,10,14,4,5,24,48,107,9,78,96])]
noncomputable def s9_G5x12 : List StP :=[([w224,w28,w3,w49,w2,w30],[1,2,9,19,10,29,13,3,5,7,26,22,28,130,171]),([w90,w119,w3,w49,w2,w30],[5,6,9,24,10,56,33,1,3,17,7,23,4]),([w44,w3,w1,w2,w126,w51],[0,1,3,7,9,17,4,11,57,2,5,27,25,6,120]),([w60,w3,w1,w47,w2,w59],[3,5,7,78,4,2,11,28,14,1,111,48,10,88]),([w60,w3,w1,w32,w2,w59],[3,7,37,4,11,78,2,14,1,111,24,88]),([w3,w1,w47,w2,w80,w30],[0,3,4,5,7,2,11,14,1,45,24,48,87,9,10,50,29]),([w3,w1,w52,w2,w30,w77],[0,3,7,11,78,4,2,5,10,14,1,45,48,87,119]),([w3,w1,w2,w122,w30,w59],[0,3,5,4,7,31,11,10,14,1,45,105,24,48,87,9,50]),([w3,w1,w231,w30,w51],[5,6,7,63,21,22,10,4,2,37,150,124]),([w3,w49,w32,w13,w30,w51],[1,9,31,7,13,6,10,3,5,18,23,29,55,101,41,4,141])]
noncomputable def s9_G5x13 : List StP :=[([w104,w3,w1,w52,w2,w126],[1,3,11,25,4,2,5,24,7,68,19]),([w232,w3,w1,w2,w233,w51],[1,3,5,11,31,53,32,35,24,7,9,4,156]),([w45,w26,w3,w52,w30,w59],[0,1,87,3,5,69,78,17,10,100,2,7,19,36,4,130,169]),([w45,w3,w47,w32,w2,w59],[3,7,2,4,1,17,24,9,61,23,133,131]),([w119,w159,w54,w2,w30,w51],[5,7,57,3,6,39,33,17,108,60,10,50,4,125]),([w234,w1,w2,w230,w30,w51],[33,2,3,5,26,25,29,15,10,75,39,4]),([w133,w3,w1,w2,w53,w30],[3,5,6,11,31,7,9,10,1,42,109,24,48,36,22]),([w105,w3,w1,w2,w53,w30],[0,3,5,6,11,31,7,9,10,1,42,109,24,48,14]),([w3,w1,w52,w2,w30,w235],[3,17,7,11,4,78,10,14,18,5,48,87,119]),([w3,w195,w2,w30,w236],[1,2,3,5,7,10,6,96,14,28,50,29,20,130,150]),([w3,w54,w2,w53,w30],[1,2,3,5,6,96,7,10,28,50,24,150,130])]
noncomputable def s9_G5x14 : List StP :=[([w90,w3,w54,w2,w30],[0,1,3,5,21,24,10,22,23,55,17,6,82,50,7,149,130]),([w104,w28,w1,w52,w13,w30],[0,1,3,19,21,23,10,11,82,7,13,75,29,54,161]),([w21,w28,w49,w2,w30,w51],[1,2,9,5,13,100,23,10,3,109,7,22,29,6]),([w119,w3,w49,w2,w53,w30],[5,6,7,9,10,1,13,33,3,17,24,4,179,120]),([w3,w1,w32,w62,w30,w51],[0,5,21,10,4,7,6,2,3,45,26,107,27,9,23,84,55,41]),([w3,w49,w2,w96,w30],[1,2,3,4,5,19,18,9,10,28,24,130,120]),([w1,w237,w52,w13,w30],[1,7,25,11,3,14,41,21,32,4,52,177,130,119])]
noncomputable def s9_G5x15 : List StP :=[([w104,w3,w1,w66,w13,w30],[0,1,24,11,7,4,17,14,21,3,5,82,48,19,23,10]),([w104,w3,w1,w2,w97,w30],[0,1,22,9,23,24,11,7,6,21,14,3,82,48]),([w113,w45,w3,w2,w53],[0,3,4,5,6,7,9,2,1,17,110,13,24,49,120,133]),([w107,w3,w1,w2,w13,w30],[0,1,24,9,21,48,6,4,3,47,5,112,10,11,41,133]),([w86,w238,w3,w1,w2,w30],[3,5,6,4,1,21,24,22,23,57,7,9,2]),([w92,w226,w3,w1,w2,w30],[3,5,4,10,24,20,29,1,7,21,22,9,23,11,31]),([w60,w239,w3,w1,w2,w30],[3,5,4,1,24,21,23,29,22,57,7,9,2]),([w152,w3,w1,w47,w2,w51],[3,4,49,2,5,29,7,20,51,88,120]),([w152,w3,w1,w32,w2,w51],[3,4,7,49,2,11,5,29,57,48,23,88,120]),([w240,w3,w1,w2,w53,w58],[3,5,11,24,39,29,9,1,111,7,49,48,20,31,4,120]),([w88,w3,w1,w2,w53,w30],[3,4,5,11,31,7,9,2,45,48,19,70,61,52,20,120]),([w79,w3,w1,w2,w53,w30],[0,3,4,5,11,31,7,9,2,45,48,19,70,10,52,20]),([w45,w3,w47,w2,w59],[0,3,7,2,4,1,5,17,24,82,13,111,9,131,133]),([w45,w63,w2,w30,w58,w51],[0,3,9,11,6,4,1,41,17,49,36,39,63,125]),([w170,w1,w241,w2,w30,w51],[3,4,5,6,7,25,10,11,1]),([w3,w1,w2,w242,w53,w30],[3,5,21,11,4,2,7,10,14,24,68,48,36,9,133]),([w3,w1,w2,w81,w53,w30],[0,3,5,11,31,4,7,10,14,2,45,24,48,87,9,50])]
noncomputable def s9_G5x16 : List StP :=[([w68,w41,w3,w1,w30,w51],[1,3,5,11,31,32,23,29,7,19,28,51,126,130]),([w60,w186,w1,w2,w30,w51],[1,3,23,11,31,32,54,17,112,7,9,65,6,4,119,130]),([w152,w45,w3,w2,w30,w51],[1,3,4,5,11,21,69,2,29,49,9,23,156]),([w243,w3,w2,w69,w58,w51],[3,5,9,11,4,1,17,23,49,21,61,64,119]),([w45,w3,w1,w47,w85,w51],[0,3,4,1,11,68,5,29,25,6,24,7,63,2,188]),([w45,w3,w2,w244,w245,w51],[3,5,7,9,11,4,2,1,17,6,36]),([w45,w3,w2,w141,w30,w58],[3,5,9,11,4,6,1,17,49,36,119]),([w246,w98,w1,w30,w51],[0,1,3,5,7,8,9,10,31,34,102,17,11,29,151]),([w3,w84,w2,w53,w58,w51],[5,6,1,17,11,14,25,66,3,24,69,137]),([w3,w84,w2,w30,w200,w51],[1,5,13,25,10,11,17,6,3]),([w3,w1,w66,w244,w30,w51],[1,2,3,4,5,6,11,7,48,13,23,65]),([w3,w1,w2,w71,w30,w130],[0,1,2,3,4,5,6,7,57]),([w3,w1,w2,w71,w30,w247],[0,1,2,3,4,5,6,7,20,57]),([w3,w1,w2,w71,w30,w57],[0,1,2,3,4,5,6,7,57]),([w3,w1,w2,w248,w30,w51],[1,2,3,4,5,6,10,11,57]),([w3,w249,w2,w244,w30,w51],[1,2,3,4,5,6,70,11,57]),([w3,w149,w73,w30,w51],[1,3,5,7,66,9,11,31,6,39,17,107,10,29,168]),([w61,w2,w13,w30,w58,w51],[9,11,3,6,96,1,5,17,7,49,21,39,25,4,125,168])]
noncomputable def s9_G5x17 : List StP :=[([w90,w3,w49,w2,w13,w30],[0,1,21,24,9,55,6,4,3,47,5,82,7,10,41,120]),([w225,w45,w3,w52,w2,w59],[0,3,7,2,4,1,17,87,9,69,57,100,131]),([w68,w3,w1,w69,w30,w51],[0,1,3,5,11,31,102,23,29,7,13,19,6,126]),([w104,w45,w3,w1,w47,w2],[0,3,4,1,5,24,9,11,14,35,7,49,68,48,19,25]),([w104,w45,w3,w1,w52,w13],[0,1,24,11,7,13,19,25,5,17,3,49,48,29,120]),([w70,w3,w1,w52,w13,w30],[0,21,7,11,19,13,10,5,4,3,105,48,36,23,89,29,88,124,141]),([w113,w114,w3,w1,w2,w30],[0,5,6,38,3,7,10,11,42,109,15,9,37,56,150]),([w45,w26,w3,w32,w51,w59],[0,7,63,2,3,5,1,10,17,37,69,85,9,61,4]),([w45,w3,w98,w1,w47,w51],[0,3,4,5,1,7,11,25,6,29,24,49,68,48]),([w45,w3,w98,w1,w148,w51],[0,3,19,25,10,6,4,5,29,21,11,119]),([w45,w3,w98,w32,w135,w51],[0,3,9,14,1,25,5,7,17,4,49,68,61,23,158]),([w45,w3,w250,w1,w32,w51],[3,5,10,25,6,11,4,7,29,49,68,48,162]),([w45,w3,w2,w69,w251,w51],[3,5,21,9,11,13,4,1,17,23,74,61]),([w45,w186,w1,w2,w53,w51],[3,4,23,6,1,7,11,62,112,49,48,100,133]),([w45,w186,w1,w2,w127,w51],[3,4,23,6,1,7,20,112,49,14,100,62,133]),([w45,w134,w1,w2,w53,w51],[0,3,4,6,1,7,11,62,34,112,49,48,14,100,133]),([w3,w252,w1,w2,w53,w58],[3,5,11,6,39,24,7,49,8,1,48,38,27,57,149]),([w3,w253,w1,w52,w30,w51],[1,5,7,8,4,31,6,11,34,19,41,173,151]),([w3,w1,w118,w47,w2,w30],[0,3,4,5,7,9,10,11,29,1,45,24,48,19,52,78]),([w3,w1,w2,w254,w30,w51],[1,3,5,7,8,11,31,32,23,46,108,9,4,119]),([w3,w1,w2,w71,w58,w51],[3,5,6,39,49,2,7,20,4,1,24,27,57]),([w3,w255,w52,w2,w30,w59],[3,7,100,78,4,17,11,2,87,9])]
noncomputable def s9_G5x18 : List StP :=[([w90,w26,w3,w49,w2,w30],[1,2,9,24,56,10,6,3,5,30,7,4,130]),([w113,w3,w1,w47,w2,w30],[3,4,38,5,7,11,2,45,48,19,65,10,110,88,130]),([w115,w3,w1,w49,w52,w30],[3,4,7,25,19,10,5,35,105,87,23,11,120]),([w115,w3,w49,w125,w30,w51],[0,3,4,7,9,17,6,29,2,1,35,5,24,27,130,133]),([w256,w3,w1,w47,w30,w51],[1,3,31,32,5,45,11,4,2,46,7,9,51,53,6]),([w256,w3,w1,w257,w30,w51],[1,3,45,51,39,31,5,2,22,9,65,14,29]),([w258,w3,w1,w32,w30,w51],[1,3,5,11,4,2,45,23,29,7,22,18,65,53,119]),([w45,w3,w32,w13,w51,w59],[0,7,2,4,1,10,63,5,3,17,13,9,61,23,84,29,69]),([w45,w3,w2,w69,w58,w51],[3,5,9,11,4,21,1,17,23,49,13,61,25,64]),([w45,w98,w1,w63,w32,w51],[9,25,1,3,10,6,4,17,5,49,74,11]),([w94,w3,w1,w53,w58,w51],[3,5,6,39,49,31,7,32,1,82,48,27,11,57]),([w94,w3,w1,w30,w200,w51],[3,5,7,8,37,11,39,29,1,6]),([w3,w259,w2,w245,w30,w51],[3,5,9,11,4,1,6,21,35,66,119]),([w3,w1,w66,w43,w30,w51],[1,5,6,31,7,57,11,14,3]),([w3,w1,w2,w124,w178,w30],[1,2,3,4,5,10,11,23,57]),([w3,w1,w2,w141,w260,w30],[1,2,3,4,5,6,10,11,57]),([w3,w1,w108,w53,w30,w57],[0,1,31,3,102,5,6,7,57]),([w3,w261,w2,w43,w30,w51],[1,5,6,31,7,57,70,37,14,3]),([w3,w262,w2,w30,w51],[1,2,3,5,7,10,11,6,28,39,22,29,20,130,150]),([w186,w1,w263,w30,w51],[1,2,3,4,7,62,23,10,11,6,119]),([w134,w1,w52,w30,w51],[1,2,3,4,7,62,11,6,34,19,130,133,126])]
noncomputable def s9_G5x19 : List StP :=[([w104,w45,w3,w1,w125,w52],[0,3,24,4,29,1,5,7,11,35,46,49,68,48,9,75]),([w112,w3,w93,w1,w30,w51],[1,3,9,31,5,32,27,29,25,7,19,23,126,130]),([w45,w3,w1,w47,w2,w124],[0,3,4,1,7,5,11,29,25,24,49,68,48,63,69,124]),([w45,w3,w139,w32,w2,w51],[1,3,49,9,11,2,17,13,10,25,5,61,23,94,162]),([w45,w3,w140,w32,w2,w51],[1,3,7,9,2,11,17,10,69,5,85,61,23,94,162]),([w34,w3,w1,w96,w30,w51],[1,3,5,6,31,32,11,7,27,9,115,119]),([w94,w3,w1,w53,w30,w57],[0,1,3,5,6,31,32,7,57]),([w94,w3,w1,w96,w30,w51],[1,3,5,6,31,32,11,7,18,9,172]),([w3,w1,w74,w264,w30,w51],[1,2,3,4,5,10,11,23,7]),([w3,w1,w74,w69,w30,w51],[1,2,3,4,5,10,11,23,7]),([w3,w1,w2,w124,w182,w30],[3,5,7,8,10,11,39,29,1,4]),([w3,w1,w2,w141,w265,w30],[3,5,7,8,10,11,6,4,1,119,125,130]),([w3,w1,w108,w53,w58,w51],[3,5,102,29,49,31,7,6,1,24,48,26,11,57]),([w3,w1,w108,w30,w200,w51],[3,5,7,8,65,11,39,29,1,102]),([w266,w1,w2,w30,w51],[1,2,3,4,5,6,7,62,10,11]),([w186,w1,w74,w30,w51],[1,2,3,4,7,62,23,10,11,6,133]),([w11,w2,w13,w53,w58,w51],[0,49,4,1,3,6,96,7,11,5,44,24,48,63,14,57]),([w11,w2,w13,w30,w200,w51],[1,7,25,10,31,4,11,3,44,5,107,12,14,119])]
noncomputable def s9_G5x20 : List StP :=[([w68,w45,w3,w1,w47,w51],[0,3,4,5,1,7,11,63,29,6,49,68,48,19,25,133]),([w68,w45,w3,w1,w32,w51],[3,5,11,63,4,6,29,7,1,49,68,48,19,25,133,162]),([w104,w155,w45,w1,w2,w51],[3,5,6,39,1,24,9,29,4,49,11,69,20,182]),([w267,w3,w1,w47,w2,w51],[3,4,1,2,7,5,28,11,46,24,49,48,51,120]),([w267,w3,w1,w32,w2,w51],[3,10,11,7,4,1,2,5,85,49,68,48,18,23,119]),([w21,w54,w2,w30,w51],[0,1,4,7,10,54,3,5,96,29,13,23,6,169,130,125]),([w268,w3,w1,w47,w2,w51],[3,4,49,2,5,29,7,20,51,25,88]),([w268,w3,w1,w32,w2,w51],[3,4,7,49,2,11,5,29,57,48,23,25,88]),([w100,w45,w3,w1,w47,w2],[0,3,4,11,1,7,5,24,9,14,111,35,49,68,48,25]),([w45,w269,w3,w2,w30,w51],[1,3,5,9,11,6,17,21,22,49,36,15,8,31,125]),([w45,w3,w98,w1,w125,w51],[0,3,24,25,9,6,4,29,16,49,18,11]),([w45,w3,w1,w270,w149,w51],[3,9,1,7,11,5,25,17,10,85,49,68,61,23,94,162]),([w45,w3,w271,w32,w2,w51],[1,3,7,9,2,11,17,10,25,5,85,61,23,94,162]),([w26,w1,w52,w272,w30,w57],[1,5,4,21,3,22,19,7,48,87,10,51,58]),([w131,w273,w1,w2,w30,w51],[1,42,54,5,29,3,10,17,38,67,9,23,39,125,150]),([w274,w3,w1,w2,w53,w30],[1,2,3,5,11,6,22,10,46,82,7,48,67,120]),([w176,w3,w1,w275,w2,w51],[1,3,5,18,9,25,34,21,22,37,14,35,125]),([w3,w101,w1,w30,w51],[0,1,64,3,5,6,68,9,51,10,4,11,25,151]),([w3,w276,w1,w2,w30,w51],[1,7,8,10,6,31,4,34,11,3,9,41,125]),([w3,w1,w49,w52,w13,w30],[0,7,8,19,10,5,4,11,1,3,105,89,29,120,141]),([w3,w1,w277,w47,w2,w51],[3,4,5,29,7,49,11,57,25,1,24,48,51,78]),([w3,w1,w277,w32,w2,w51],[3,4,10,11,5,29,57,25,1,23]),([w3,w1,w52,w2,w30,w278],[3,7,8,4,11,78,2,1,5,87,9,10,119]),([w3,w1,w52,w2,w127,w58],[3,11,25,4,7,49,2,28,1,63,14,133]),([w3,w1,w52,w62,w30],[0,7,8,21,4,5,87,11,2,10,23,6,107,19,177,154,124]),([w3,w1,w2,w279,w30,w51],[1,2,3,4,5,11,13,45,46,7,9,6,125,175]),([w3,w1,w2,w122,w58,w51],[3,5,4,29,49,31,7,1,24,48,26,11,63,57,53]),([w3,w1,w2,w141,w53,w58],[3,5,11,6,4,7,49,2,28,1,24,57,25,133]),([w3,w1,w2,w141,w30,w200],[3,5,7,8,10,11,6,4,1,119,125,130]),([w3,w49,w52,w13,w30],[0,1,7,100,21,19,10,4,5,23,2,3,29,141,171]),([w11,w2,w216,w30,w58,w51],[21,9,11,29,6,39,3,107,1,7,4])]
noncomputable def s9_G5x21 : List StP :=[([w280,w60,w3,w1,w2,w51],[1,3,5,11,31,32,23,14,108,7,48,13,54]),([w68,w112,w226,w3,w1,w30],[3,1,11,5,21,22,37,14,35,7,19,87,18,23,51,78]),([w112,w3,w250,w1,w30,w51],[1,3,10,11,21,5,22,35,7,19,27,18,23,126,130]),([w60,w3,w98,w1,w30,w51],[0,1,3,5,11,31,32,23,29,24,7,19,51,124]),([w60,w3,w1,w47,w2,w57],[1,3,4,2,5,23,21,22,24,7,9,51]),([w60,w3,w1,w32,w2,w57],[1,3,4,48,37,2,5,29,24,7,23]),([w152,w3,w11,w2,w30,w51],[0,1,5,11,57,14,3,21,29,44,49,107,9,23,39,88,2,120]),([w156,w49,w2,w30,w51],[0,1,2,3,4,5,6,7,9,69,10,13,130]),([w45,w3,w98,w32,w58,w51],[0,3,9,14,5,25,6,1,17,4,7,61,2]),([w119,w281,w49,w2,w30,w51],[5,6,7,9,10,69,4,33,1,3,17,26]),([w282,w1,w52,w13,w30,w57],[1,2,48,25,3,39,7,10,58,73,120,132]),([w283,w3,w1,w2,w53,w58],[3,5,11,82,39,29,49,25,31,6,1,7,48,20]),([w41,w3,w98,w1,w30,w51],[1,3,5,9,31,32,23,10,11,35,7,41]),([w3,w284,w49,w2,w30,w51],[5,6,7,100,9,10,4,33,1,3,17,130]),([w3,w1,w2,w122,w30,w285],[0,1,2,3,4,5,23,7,48,13,9,57,6]),([w3,w1,w2,w122,w30,w57],[0,1,2,3,4,5,23,7,19,9,57]),([w3,w1,w2,w286,w30,w51],[1,2,3,4,5,10,11,23,57]),([w3,w1,w2,w69,w53,w57],[0,1,2,3,4,5,23,9,7,48,57,56]),([w3,w1,w2,w141,w287,w30],[1,2,3,4,5,6,10,11,57]),([w3,w1,w2,w288,w53,w30],[1,2,3,4,5,6,11,7,9,57,133]),([w3,w73,w2,w166,w30,w51],[1,2,3,5,6,96,11,7,9,150]),([w289,w1,w74,w30,w51],[1,2,3,4,7,62,23,10,11,6,133])]
noncomputable def s9_G5x22 : List StP :=[([w290,w98,w1,w63,w30,w51],[0,9,1,3,27,25,10,17,39,6,5,7,21,130]),([w187,w3,w1,w2,w30,w51],[3,4,5,6,21,11,57,2,7,9,69,56,124]),([w115,w3,w49,w32,w30,w51],[0,3,4,9,35,2,5,7,1,19,27,23,29,55,133]),([w60,w3,w1,w61,w2,w51],[0,1,3,5,7,11,57,32,17,23,46,24,49,48,25,125]),([w60,w291,w1,w2,w30,w51],[1,3,5,11,31,32,23,35,46,24,7,9,54,4,126]),([w100,w3,w1,w2,w96,w30],[1,3,5,11,19,31,32,46,24,18,9,120]),([w142,w3,w1,w2,w53,w30],[1,3,5,11,31,32,23,35,24,7,48,9,65,4,133]),([w45,w3,w98,w1,w69,w51],[3,9,25,10,6,102,5,29,21,74,11,162]),([w45,w3,w1,w125,w85,w51],[3,4,24,11,1,17,18,5,7,68,9,57,2]),([w45,w3,w2,w244,w58,w51],[3,5,9,11,4,6,1,17,49,2,7,36]),([w119,w12,w49,w2,w30,w51],[0,7,9,69,10,5,33,40,28,3,17,29,102,41]),([w119,w292,w49,w2,w30,w51],[5,6,7,69,33,10,100,3,109,17,15,39,4,125]),([w26,w3,w49,w52,w30],[0,1,2,7,19,10,69,3,5,13,22,23,4,130,171]),([w34,w3,w1,w32,w58,w51],[3,5,9,49,11,39,23,29,8,2,1,27,133]),([w3,w98,w293,w1,w30,w51],[1,7,8,9,10,102,17,21,3,5,6,41,151]),([w3,w1,w49,w47,w2,w30],[0,3,4,5,7,9,10,11,29,1,45,24,48,19,52,156]),([w3,w1,w49,w125,w52,w30],[0,3,4,5,7,9,95,11,1,45,105,48,120,156]),([w3,w1,w74,w30,w294],[1,2,3,4,5,6,7,8,10,11]),([w3,w1,w2,w181,w53,w58],[3,5,11,4,29,25,7,49,2,1,24,48,26,57,133]),([w3,w1,w2,w181,w30,w200],[3,5,7,8,10,11,39,29,1,4]),([w3,w1,w2,w124,w53,w58],[3,5,11,4,29,25,7,49,2,1,24,48,26,63,57]),([w3,w1,w2,w124,w30,w200],[3,5,7,8,10,11,39,29,1,4]),([w3,w49,w47,w2,w30],[0,1,2,3,4,5,7,28,9,10,23,24,19,130,156,141]),([w3,w49,w125,w52,w30],[0,1,2,3,4,5,7,9,29,28,23,130,120,141,131])]
noncomputable def s9_G5x23 : List StP :=[([w44,w45,w3,w52,w2,w59],[3,1,7,17,4,2,69,5,24,87,18,9,100,131]),([w104,w45,w3,w52,w2,w191],[3,1,5,24,7,11,69,4,2,17,48,87,9]),([w115,w3,w49,w2,w53,w30],[0,3,4,7,9,17,6,2,1,35,5,24,27,120,133]),([w112,w98,w1,w63,w30,w51],[1,9,31,3,32,14,17,27,25,5,7,19,41,130]),([w100,w3,w1,w2,w53,w58],[3,5,11,24,39,29,9,1,111,7,49,48,25,20,31,4]),([w88,w3,w1,w47,w2,w30],[3,4,78,2,7,5,11,45,48,19,61,52,88,120]),([w79,w3,w1,w47,w2,w30],[0,3,4,78,2,7,5,11,45,48,19,10,52,88]),([w28,w3,w1,w47,w2,w57],[0,1,2,3,5,23,9,10,39,82,7,19,22]),([w3,w1,w74,w295,w30,w51],[1,2,3,4,5,6,10,11,13]),([w3,w1,w74,w244,w30,w51],[1,2,3,4,5,6,10,11,13]),([w3,w1,w2,w124,w287,w30],[1,2,3,4,5,10,11,23,57]),([w3,w1,w2,w296,w53,w30],[1,2,3,4,5,11,23,9,7,48,19,57,120]),([w3,w1,w2,w122,w69,w57],[0,1,2,3,4,5,23,7,9,57]),([w3,w1,w2,w71,w129,w30],[0,3,5,6,4,7,11,2,14,1,24,9,10,50]),([w3,w297,w52,w2,w30,w59],[3,7,100,4,5,78,2,11,1,87,9,171]),([w3,w11,w2,w127,w58,w51],[1,5,20,63,49,2,3,12,24,108,39]),([w11,w52,w13,w30,w58,w51],[0,21,1,25,4,3,11,96,6,7,49,19,79,29,119,147])]
noncomputable def s9_G5x24 : List StP :=[([w177,w3,w1,w2,w58,w51],[5,24,11,39,29,25,12,4,1,7,49,13,66]),([w298,w3,w1,w74,w124,w30],[1,3,4,2,10,11,21,22,5,7,23,51,57,120]),([w3,w299,w1,w2,w53,w30],[3,5,21,11,6,7,10,37,14,109,82,85,48,38,61,130]),([w3,w299,w54,w2,w30,w51],[3,5,7,57,10,21,50,23,6,2,1,22,125,141]),([w3,w89,w1,w2,w53,w30],[0,3,5,11,31,6,7,37,14,42,109,82,48,9,84,50,130]),([w3,w1,w2,w71,w64,w30],[1,75,52,34,4,21,7,13,2,24,119]),([w3,w73,w153,w2,w30],[1,3,5,7,66,9,11,6,17,39,21,107,10,29,141,125]),([w1,w63,w52,w30,w51],[0,1,3,4,7,25,31,6,11,41,19,130,177,173])]
noncomputable def s9_G5x25 : List StP :=[([w300,w301,w3,w1,w2,w30],[0,1,3,5,24,11,9,20,4,10,14,35,13,23,78]),([w90,w301,w3,w1,w2,w30],[0,1,3,5,24,21,11,22,23,14,6,7,57,31]),([w70,w21,w11,w2,w30,w51],[9,1,7,5,21,3,96,28,29,17,44,38,39,57,55,6,124]),([w21,w61,w2,w30,w51,w59],[1,10,3,5,96,23,17,7,20,31,21,13,9,29,78,6]),([w217,w45,w3,w2,w53,w59],[0,3,7,31,5,32,1,17,28,111,24,9,6,4,131]),([w112,w45,w3,w2,w53,w59],[3,18,31,1,24,4,17,22,111,5,45,36,9,131]),([w60,w45,w3,w2,w30,w59],[1,3,5,10,4,23,78,17,2,24,22,57,156,131]),([w45,w3,w84,w2,w53,w59],[5,6,1,24,17,82,13,3,7,85,9,4,137]),([w26,w3,w1,w49,w52,w30],[7,19,10,25,3,5,11,39,1,42,105,4,119,120]),([w175,w1,w153,w2,w30],[1,3,5,7,8,15,11,96,6,39,34,17,22,10,126]),([w302,w54,w2,w30,w51],[5,7,57,10,6,17,31,3,96,50,33,149,141,169]),([w3,w303,w49,w2,w30,w51],[3,4,5,6,7,69,9,10,1]),([w3,w49,w2,w64,w30,w51],[1,7,9,39,29,31,6,13,4,24,10,141,120])]
noncomputable def s9_G5x26 : List StP :=[([w90,w115,w3,w49,w2,w30],[0,3,4,9,24,55,10,6,1,35,5,17,7,134]),([w90,w159,w1,w2,w13,w30],[0,1,3,6,24,21,11,22,4,47,5,7,15,10,75,55,130]),([w88,w3,w1,w13,w30,w51],[0,7,19,31,6,5,4,13,10,29,20,1,3,61,23,11,41]),([w304,w3,w1,w2,w53,w58],[3,5,11,82,39,29,49,25,31,6,1,7,48,20]),([w3,w11,w47,w2,w30,w59],[0,1,3,78,5,7,28,14,2,109,24,48,87,9,10,50]),([w11,w52,w13,w30,w59],[0,7,57,78,1,3,4,87,22,107,19,29,169,147,170,139])]
noncomputable def s9_G5x27 : List StP :=[([w104,w144,w3,w1,w52,w2],[3,11,4,25,7,1,5,24,9,35,49,68,48,19]),([w107,w26,w3,w1,w2,w30],[1,24,9,56,17,10,11,3,5,30,6,4]),([w107,w3,w305,w1,w2,w30],[1,5,24,48,17,23,22,21,3,43,82,9,10,6]),([w100,w45,w3,w118,w2,w51],[0,3,5,7,20,4,29,1,39,35,24,68,9,120]),([w88,w26,w3,w1,w30,w51],[7,19,31,6,10,3,5,20,2,42,45,61,72,11,39,4,119]),([w306,w3,w1,w2,w30],[1,3,5,24,9,13,19,31,11,4,10,17,65,39,20]),([w142,w3,w1,w2,w30],[0,1,3,5,24,9,21,48,4,29,10,11,17,82,22,23]),([w45,w197,w3,w2,w53,w59],[0,5,7,2,3,6,1,17,24,112,82,85,9,32]),([w45,w28,w3,w2,w53,w59],[5,13,2,1,82,10,17,6,23,42,9,61,120]),([w45,w3,w2,w13,w53,w59],[0,7,2,1,24,17,4,6,3,5,112,13,9,41,133]),([w45,w1,w63,w2,w53,w51],[0,3,4,6,1,7,11,25,41,24,49,48,14,69,125]),([w307,w49,w2,w30,w51],[3,4,5,17,7,100,9,31,34,10,40,149,141]),([w3,w1,w47,w2,w181,w58],[3,4,5,29,49,2,7,1,24,48,26,11,57,133]),([w3,w1,w47,w2,w124,w58],[3,4,5,29,49,2,7,1,24,48,26,11,63,57])]
noncomputable def s9_G5x28 : List StP :=[([w308,w309,w3,w1,w2,w30],[0,1,3,5,24,21,11,19,9,14,82,7,23,10,57,149]),([w90,w309,w3,w1,w2,w30],[0,1,3,5,24,21,11,22,23,14,35,7,57,4,149]),([w21,w299,w1,w2,w30,w51],[7,21,10,4,62,3,5,39,29,85,38,22,15,23,6,130]),([w60,w100,w3,w1,w2,w30],[1,3,5,11,31,32,23,29,24,7,9,57,4,131]),([w60,w142,w3,w1,w2,w30],[1,3,5,21,22,23,35,24,48,9,11,57,4]),([w60,w3,w1,w210,w2,w30],[1,3,5,11,21,32,23,29,24,7,9,10,57,4,156]),([w45,w3,w1,w52,w2,w127],[0,3,4,11,25,7,1,5,14,35,49,68,48,63,150]),([w45,w3,w47,w2,w53,w59],[0,3,7,2,4,1,17,5,24,65,6,110,133]),([w45,w3,w47,w2,w30,w59],[3,4,1,5,78,2,17,23,24,7,36,87,9,156]),([w45,w3,w32,w2,w53,w59],[3,7,2,4,1,10,17,5,24,9,61,23,133,131]),([w45,w3,w52,w13,w30,w59],[0,1,69,78,4,2,5,87,3,17,7,19,36,23,10,29,100,141,169]),([w28,w310,w49,w2,w30,w51],[5,9,17,31,34,3,26,23,10,100,33,109,7,22]),([w28,w302,w54,w2,w30,w51],[5,10,17,31,6,50,26,57,23,33,7,22]),([w162,w3,w1,w153,w2,w30],[1,3,5,10,11,21,22,23,6,7]),([w3,w1,w2,w62,w53,w30],[0,21,11,6,4,7,10,2,28,14,24,107,9,84,41,133])]
noncomputable def s9_G5x29 : List StP :=[([w224,w3,w311,w49,w2,w30],[1,7,17,28,109,19,9,10,3,5,49,29,95,130]),([w209,w226,w3,w1,w2,w30],[7,10,6,32,4,34,28,1,21,11,5,48,84,78,120]),([w104,w45,w3,w49,w52,w2],[0,3,4,5,24,9,69,1,109,35,7,49,68,19,11,120]),([w60,w3,w11,w2,w30,w59],[0,1,5,3,78,24,10,14,22,23,2,109,7,88,124]),([w45,w3,w1,w210,w2,w127],[3,5,9,25,6,39,14,4,1,49,63,20,150]),([w45,w3,w1,w2,w141,w53],[0,3,4,5,6,11,25,1,7,24,49,69,124,149]),([w138,w3,w2,w30,w51,w59],[5,13,69,31,4,6,1,17,10,3,9,84,50]),([w3,w1,w74,w124,w30],[1,2,3,4,5,7,8,10,11,29,23,126]),([w159,w1,w52,w13,w30],[0,1,7,62,11,3,10,39,6,21,4,22,2,29,130,177])]
noncomputable def s9_G5x30 : List StP :=[([w90,w309,w3,w1,w2,w69],[0,1,3,5,24,21,13,10,11,14,4,35,23,57]),([w68,w3,w1,w124,w30],[1,3,5,7,19,63,14,2,4,29,18,17,87,23,126,130]),([w312,w3,w1,w2,w141,w30],[3,5,6,4,1,2,24,7,21,9,10,11,119,125,130]),([w267,w3,w1,w2,w124,w30],[3,5,4,1,2,10,11,23,7,21,9,119,126,130]),([w86,w3,w1,w2,w30,w59],[3,5,24,10,11,78,6,22,14,1,109,7,23,57,56,2,124]),([w21,w1,w313,w2,w30,w51],[1,7,9,4,3,5,39,29,13,14,17,45,10,90,6]),([w21,w49,w11,w2,w30,w51],[1,7,9,100,5,3,29,44,32,4,17,10,39,6,130]),([w21,w49,w78,w2,w30,w51],[0,7,9,69,1,5,3,44,32,4,17,10,29,6,130]),([w45,w283,w3,w1,w2,w53],[3,5,82,11,6,9,39,7,25,1,46,85,49,48,149]),([w45,w3,w1,w2,w124,w53],[3,4,5,11,25,1,7,29,24,49,68,48,63,69,124,149]),([w45,w1,w63,w52,w30,w51],[0,3,4,11,6,41,25,1,7,21,19,36,130,173]),([w162,w3,w1,w210,w2,w30],[1,3,5,10,11,21,22,23,6,7]),([w314,w3,w49,w2,w30,w51],[3,4,5,6,7,100,9,37,1]),([w3,w1,w315,w2,w141,w30],[3,4,5,6,10,11,57,25,1]),([w3,w1,w277,w2,w124,w30],[3,4,5,10,11,57,29,25,1,23]),([w3,w1,w74,w141,w30],[1,2,3,4,5,6,7,8,10,11]),([w3,w49,w2,w13,w53,w30],[1,31,7,28,9,6,10,3,47,5,24,41,4,141,133]),([w11,w32,w13,w30,w51,w59],[0,31,1,10,3,7,6,13,29,20,107,18,9,23,78,4,119])]
noncomputable def s9_G5x31 : List StP :=[([w90,w316,w3,w1,w2,w30],[1,3,5,24,21,11,22,23,14,35,7,9,57,41,149]),([w104,w26,w3,w1,w52,w58],[24,11,25,19,7,49,3,5,39,1,27,88,4,2]),([w115,w3,w49,w52,w30],[0,3,4,7,100,35,19,5,10,2,23,108,1,87,171,130,149]),([w298,w3,w1,w2,w124,w30],[1,3,5,4,2,10,11,21,22,7,9,23,51,57,130]),([w155,w45,w2,w30,w51,w59],[0,3,5,6,1,4,10,17,69,31,7,36,9,78,130]),([w45,w175,w3,w2,w53,w59],[5,1,24,17,6,82,7,31,34,3,26,13,9,4]),([w45,w114,w3,w2,w53,w59],[0,5,7,6,1,3,31,17,24,82,85,67,32,136]),([w45,w42,w3,w2,w53,w59],[5,7,6,1,24,37,17,31,3,85,13,36,60,9,120]),([w45,w3,w2,w127,w59],[3,5,7,2,4,1,6,17,24,82,13,9,133,150,131]),([w3,w1,w317,w2,w141,w30],[1,3,5,10,11,21,34,22,35,7]),([w3,w1,w318,w2,w124,w30],[1,3,5,10,11,21,22,23,35,7,4]),([w3,w1,w2,w319,w30,w51],[1,2,5,7,8,10,11,39,4,29])]
noncomputable def s9_G5x32 : List StP :=[([w68,w3,w1,w49,w2,w30],[0,3,7,4,9,19,10,87,18,1,5,48,11,133]),([w320,w3,w1,w30,w233,w51],[1,31,5,6,11,102,29,57,7,52,73,53,141,161]),([w145,w28,w1,w32,w30,w51],[1,2,9,11,4,3,7,26,13,22,23,10,72,6,114]),([w60,w142,w3,w1,w52,w2],[1,3,5,21,24,22,23,4,2,111,7,11,57,156]),([w60,w226,w3,w2,w191,w30],[1,3,5,11,21,2,22,23,35,7,10,50,4]),([w88,w3,w1,w52,w2,w30],[3,4,7,11,78,2,5,9,45,48,19,61,88,120]),([w79,w3,w1,w52,w2,w30],[0,3,4,7,11,78,2,5,9,45,48,19,10,88,119]),([w155,w45,w2,w30,w58,w51],[3,5,9,11,4,6,1,17,49,36,119]),([w45,w3,w210,w32,w2,w59],[3,1,5,69,7,50,10,17,4,109,9,23,11,29,20,120]),([w45,w3,w2,w62,w30,w51],[0,1,10,6,4,21,69,2,17,7,107,36,9,84,100,41]),([w42,w84,w2,w30,w51,w59],[0,5,6,1,10,3,85,50,69,17,13,22,9,4]),([w3,w49,w2,w321,w30],[1,2,3,4,5,7,100,9,34,10,130,149]),([w3,w49,w2,w202,w30],[1,2,3,4,5,7,100,9,34,10,130,149])]
noncomputable def s9_G5x33 : List StP :=[([w68,w45,w12,w3,w1,w51],[0,5,11,1,7,28,8,17,40,14,58,49,48,102]),([w60,w258,w3,w1,w2,w51],[1,3,23,51,31,32,11,14,7,18,156]),([w45,w3,w2,w69,w51,w59],[0,3,5,13,2,69,4,1,17,10,9,61,23,29]),([w119,w3,w49,w52,w2,w30],[0,7,69,5,9,10,4,1,33,3,17,108,26,19,130,171]),([w3,w1,w49,w2,w124,w30],[3,4,5,7,25,9,10,29,1,119,130]),([w3,w1,w322,w2,w30,w59],[3,7,8,4,5,78,2,11,14,1,87,9]),([w3,w1,w323,w30,w51],[1,2,3,4,5,6,7,8,10,11]),([w3,w49,w52,w2,w30],[1,2,3,4,7,100,5,9,10,23,19,130,171,156]),([w3,w49,w2,w124,w30],[1,2,3,4,5,7,100,9,10,29,23,130,171,156]),([w3,w195,w153,w2,w30],[1,3,5,7,57,10,6,17,14,96,21,50,29,130,149]),([w11,w32,w13,w30,w58,w51],[21,9,14,3,29,107,4,1,7,49,23,63,155,162])]
noncomputable def s9_G5x34 : List StP :=[([w90,w3,w93,w49,w2,w30],[0,3,24,9,56,10,4,6,1,47,5,17,7,130]),([w70,w3,w1,w2,w324,w30],[3,4,5,21,9,23,7,11,29,36,10,57,55,124,130]),([w21,w45,w3,w2,w53,w59],[0,7,1,24,17,13,2,5,82,3,30,9,6,4,133]),([w45,w3,w1,w125,w13,w51],[0,24,1,7,28,11,17,63,29,25,3,5,49,48,16]),([w45,w1,w63,w32,w30,w51],[0,3,4,9,11,1,6,41,7,21,36,10,63]),([w28,w49,w2,w13,w30,w51],[0,1,9,31,6,3,13,4,100,47,5,7,26,10,39,41,130]),([w325,w3,w1,w30,w233,w51],[1,3,5,6,31,32,9,11,7]),([w292,w84,w2,w30,w58,w51],[0,5,6,1,25,3,10,66,17,14,43,85,15,39,4]),([w3,w1,w87,w2,w141,w30],[3,4,5,6,7,25,9,10,1]),([w3,w1,w49,w2,w141,w30],[3,4,5,6,7,25,9,10,1]),([w3,w1,w54,w52,w2,w30],[3,7,8,5,10,11,39,1,105,87,9,50,80,136,119,177]),([w3,w1,w2,w326,w30,w51],[1,7,8,9,39,29,31,34,4,10,11,119,141]),([w3,w87,w2,w141,w30],[0,1,2,3,4,5,6,7,100,9,10,130]),([w3,w49,w237,w2,w30],[1,3,5,6,7,100,9,10,17,32,21,130,149]),([w3,w49,w153,w2,w30],[1,3,5,6,7,100,9,10,17,32,21,130,149]),([w3,w49,w2,w141,w30],[0,1,2,3,4,5,6,7,100,9,10,130]),([w3,w153,w54,w2,w30],[3,5,7,57,6,1,10,17,96,21,50,38,149,130]),([w3,w54,w52,w2,w30],[0,1,2,3,7,57,5,10,50,22,23,87,130,169,141]),([w134,w1,w241,w2,w30,w51],[3,4,7,62,84,11,6,34,1]),([w61,w2,w13,w30,w51,w59],[0,1,10,3,6,96,7,31,20,5,17,21,13,107,18,9,78,4])]
noncomputable def s9_G5x35 : List StP :=[([w90,w3,w159,w54,w2,w30],[3,5,1,24,21,6,22,23,39,57,35,7,50,11]),([w44,w60,w3,w1,w2,w59],[3,7,37,24,23,11,51,14,57,39,1,5,18]),([w68,w21,w134,w1,w30,w51],[0,1,7,11,31,13,14,17,18,3,5,48,102,130]),([w327,w3,w1,w2,w30,w59],[5,24,13,22,10,4,11,14,29,1,23,50,2]),([w232,w3,w1,w2,w51],[1,3,5,24,7,8,11,51,31,4,17,22,23,130,156]),([w155,w45,w98,w1,w32,w51],[9,25,10,6,1,17,3,4,49,68,11,162]),([w45,w133,w3,w2,w30,w51],[0,1,3,5,6,9,10,36,69,31,17,7,120]),([w82,w3,w1,w2,w141,w30],[0,3,4,5,6,9,57,10,25,21]),([w138,w3,w2,w30,w58,w51],[5,21,9,14,6,4,1,17,25,3,49,13,62]),([w26,w3,w1,w125,w58,w51],[24,11,63,3,29,39,16,25,6,1,7,18,4]),([w3,w49,w148,w2,w30,w51],[1,2,3,4,5,9,23,7,19,55,130,120]),([w291,w1,w52,w2,w30,w59],[3,7,62,4,5,78,2,11,1,87,9,135])]
noncomputable def s9_G5x36 : List StP :=[([w90,w28,w1,w32,w13,w51],[1,20,3,51,21,11,13,4,2,82,26,9,23,75,55,119]),([w68,w45,w134,w1,w2,w51],[0,11,1,7,18,3,17,14,4,49,48,25,133]),([w21,w328,w98,w1,w30,w51],[0,9,1,13,25,17,10,11,7,21,15,41,119,130]),([w21,w3,w93,w1,w30,w51],[1,7,9,8,10,21,5,13,11,3,35,30,34,125]),([w145,w3,w1,w32,w58,w51],[0,9,4,14,49,5,29,2,1,7,13,27,23,72,63,133]),([w60,w232,w3,w1,w2,w51],[1,3,5,24,31,32,23,51,7,14,57,130,156]),([w60,w142,w3,w1,w2,w51],[1,3,5,24,31,32,23,29,7,48,11,57,4,130]),([w60,w3,w49,w52,w2,w30],[1,3,4,2,5,23,21,22,24,7,9,29,69,130]),([w26,w3,w1,w47,w58,w51],[3,5,49,11,39,29,63,25,2,1,111,7,48,51,4]),([w12,w84,w98,w1,w30,w51],[0,1,5,85,9,10,25,17,102,3,40,51,41,125]),([w3,w98,w101,w1,w30,w51],[0,1,3,27,8,9,10,17,5,102,151]),([w54,w2,w13,w30,w51],[0,1,7,54,10,31,6,3,96,17,5,130,169,125])]
noncomputable def s9_G5x37 : List StP :=[([w329,w3,w1,w2,w141,w30],[3,4,5,6,21,9,7,1,36,10,11,57,56,124,130]),([w70,w3,w1,w2,w141,w30],[3,4,5,6,21,9,7,1,48,36,10,11,56,124,130]),([w21,w28,w98,w1,w30,w51],[1,9,31,5,13,62,10,23,11,35,7,22,34]),([w21,w61,w2,w30,w58,w51],[9,11,3,5,107,23,1,17,7,25,6,125]),([w145,w1,w11,w32,w30,w51],[0,9,14,1,4,3,7,13,23,29,17,27,10,6,124,130]),([w56,w3,w1,w32,w30,w51],[0,1,2,5,11,4,7,13,48,18,23,52,14,102,6,130,141]),([w330,w3,w49,w30,w51],[1,64,3,102,5,6,7,9,100,10,13,149,150,171]),([w45,w3,w253,w1,w32,w51],[9,63,10,4,6,1,5,17,7,49,68,26,11,29,25,162]),([w45,w3,w1,w47,w13,w51],[0,1,7,11,4,5,63,13,29,6,3,111,17,49,48,14,25]),([w45,w3,w49,w52,w2,w30],[0,3,4,5,9,10,69,1,35,7,21,19,36,23,130,171]),([w45,w3,w2,w244,w51,w59],[0,3,5,7,69,2,4,1,6,17,24,36,9]),([w45,w186,w1,w32,w51],[3,4,9,23,6,10,1,7,13,11,20,49,150,162]),([w26,w3,w1,w47,w30,w57],[0,1,2,3,5,22,23,19,10,7,51,4]),([w3,w93,w49,w52,w30],[0,3,7,100,19,10,4,5,1,21,23,35,130,171]),([w3,w1,w49,w2,w324,w30],[3,4,5,7,25,9,10,29,1,11,119]),([w3,w1,w118,w52,w2,w30],[3,4,7,25,5,9,10,1,105,19,11,78,119]),([w3,w49,w2,w324,w30],[0,1,2,3,4,5,7,100,9,10,29,23,130,171])]
noncomputable def s9_G5x38 : List StP :=[([w90,w21,w3,w49,w2,w30],[0,1,21,5,24,9,56,10,3,35,30,7,23,6,4,120]),([w90,w12,w3,w49,w2,w30],[1,24,9,10,56,17,5,40,82,3,7,23,6,41,4]),([w44,w45,w325,w3,w1,w51],[3,9,23,6,29,37,8,39,7,85,49,18,52]),([w68,w21,w3,w1,w30,w59],[0,7,5,11,78,14,13,37,1,3,105,48,87,102,6]),([w68,w12,w3,w1,w30,w59],[0,5,7,3,87,11,78,28,37,14,1,109,105,48,19,102,6]),([w104,w45,w1,w63,w2,w51],[0,3,6,4,1,24,9,25,41,49,11,39,54,125]),([w70,w3,w11,w52,w2,w30],[0,1,7,3,21,5,9,28,2,109,17,44,108,48,19,10,88,124]),([w21,w11,w2,w53,w58,w51],[0,1,5,49,3,4,96,18,11,46,24,48,39,57,53,6]),([w21,w11,w2,w30,w200,w51],[1,7,10,11,25,44,31,13,4,39,14,6,119]),([w28,w3,w49,w52,w2,w30],[0,1,2,5,9,23,10,3,13,82,7,26,19,22]),([w3,w1,w47,w2,w126,w51],[1,2,3,4,5,7,11,46,68,48,9,6,150]),([w3,w1,w32,w2,w126,w51],[1,2,3,4,7,9,11,5,68,18,23,57]),([w3,w49,w66,w2,w30],[0,1,2,3,4,24,13,9,23,10,5,130,156])]
noncomputable def s9_G5x39 : List StP :=[([w145,w45,w3,w1,w32,w51],[9,4,14,1,7,5,23,13,17,49,10,72,63,29,113,162]),([w45,w3,w98,w32,w51,w59],[0,3,69,1,10,6,5,7,17,20,4,68,9,61,29]),([w3,w1,w49,w2,w331,w30],[3,4,5,6,7,25,9,10,1]),([w3,w49,w2,w331,w30],[1,2,3,4,5,6,7,100,9,10,120]),([w186,w1,w52,w2,w30,w59],[0,3,7,62,4,23,78,2,11,1,87,9,119]),([w1,w63,w32,w30,w51],[1,3,4,9,31,11,6,7,41,13,10,20,27,130,162,126]),([w11,w32,w13,w135,w30,w51],[9,4,14,3,1,7,29,13,23,63,6,101,130,124])]
noncomputable def s9_G5x40 : List StP :=[([w104,w137,w3,w1,w2,w30],[0,1,5,22,9,2,11,24,13,14,4,23,57]),([w107,w21,w3,w1,w2,w30],[1,24,9,56,17,11,10,3,5,30,6,4]),([w107,w12,w3,w1,w2,w30],[1,24,9,10,56,17,11,40,82,3,5,6,41,4]),([w115,w3,w49,w52,w30,w51],[3,4,7,69,35,2,5,1,105,19,23,29,120]),([w206,w3,w159,w54,w30,w51],[3,7,57,5,6,39,35,64,1,108,50,124]),([w298,w3,w1,w13,w30,w51],[1,31,10,5,4,11,6,51,3,7,52,25,41,86,119,133]),([w60,w3,w1,w13,w30,w57],[1,21,5,23,4,3,111,48,19,10,11,51,14,25,119]),([w60,w1,w11,w13,w30,w51],[0,3,11,1,4,32,51,6,29,111,17,7,63,14,98,119]),([w88,w45,w3,w32,w2,w51],[3,4,7,9,2,1,5,35,49,113,61,29,69,131]),([w45,w3,w32,w13,w58,w51],[9,14,49,4,5,29,2,1,3,17,7,61,23,63,25,162]),([w119,w26,w49,w2,w30,w51],[0,7,69,9,10,102,4,33,3,47,5,17,30,97,149]),([w119,w234,w49,w2,w30,w51],[5,7,69,6,4,15,33,3,17,10,84,50,29,97,120]),([w332,w1,w2,w30,w51],[33,2,3,4,5,6,7,25,15,10,75]),([w333,w1,w2,w30,w51],[1,2,3,4,5,6,7,15,25,11,13,84,14]),([w3,w1,w125,w141,w30],[0,1,2,3,4,5,6,7,9,95,28,130]),([w3,w1,w74,w334,w30,w51],[1,2,3,4,7,57,10,11,5]),([w1,w11,w125,w13,w30,w51],[0,7,9,1,28,4,3,11,29,44,5,17,10,6,116,130])]
noncomputable def s9_G5x41 : List StP :=[([w70,w60,w3,w1,w52,w2],[3,21,4,2,11,25,7,28,48,9,29]),([w335,w3,w1,w336,w30,w51],[1,2,7,9,14,4,13,5,3,45,30,6,130]),([w45,w3,w1,w337,w53,w51],[3,4,5,6,1,7,11,25,24,49,48,69,133]),([w45,w3,w1,w338,w53,w51],[3,4,5,6,1,7,11,25,24,49,48,69,133]),([w45,w3,w49,w32,w2,w51],[0,3,4,9,1,7,5,69,10,35,49,68,61,23,29,120]),([w212,w1,w338,w30,w51],[33,2,3,4,5,6,7,25,15,10,75]),([w3,w1,w339,w75,w30,w51],[1,10,11,21,7,13,6,3,5,23,51,52,101,41,4]),([w3,w1,w340,w13,w30,w51],[1,7,9,28,31,6,10,11,3,47,5,23,52,41,4]),([w3,w1,w125,w13,w58,w51],[0,24,11,7,49,28,2,4,1,3,5,63,52,25]),([w3,w1,w341,w30,w51],[1,2,3,4,5,6,7,10,11,25,13]),([w3,w1,w2,w72,w30,w51],[0,1,2,3,4,5,6,9,57,7,10,124])]
noncomputable def s9_G5x42 : List StP :=[([w90,w100,w26,w3,w1,w30],[0,1,3,5,24,21,11,22,23,14,34,35,7,4]),([w90,w100,w3,w1,w13,w30],[0,1,21,11,5,4,23,34,3,24,82,7,19,10,89,52]),([w44,w152,w3,w1,w2,w51],[3,7,49,11,14,4,2,57,25,5,48,27,18,23]),([w107,w342,w3,w1,w2,w30],[1,5,24,21,6,82,10,3,7,22,67,9,23]),([w298,w26,w3,w1,w30,w51],[1,10,11,21,5,3,22,6,35,7,23,51,25,4,119]),([w60,w26,w3,w1,w30,w57],[1,21,5,3,22,23,111,35,48,4,119]),([w100,w45,w3,w2,w58,w51],[3,5,1,49,39,29,90,4,24,7,11,69,2,131]),([w328,w138,w1,w2,w30,w51],[0,5,9,6,1,3,13,25,10,4,17,85,119]),([w45,w26,w3,w32,w58,w51],[9,14,3,5,49,63,1,17,25,2,7,61,4,162]),([w119,w281,w1,w2,w30,w51],[1,5,6,7,9,10,25,13,33,3,17,77,4]),([w28,w1,w47,w13,w30,w51],[0,1,31,3,11,23,6,4,7,13,19,75,51,101,41,130]),([w283,w84,w1,w2,w30,w51],[1,3,5,85,25,39,29,15,10,50,6,4,97]),([w3,w284,w1,w2,w30,w51],[1,5,6,7,8,9,10,4,33,3,17,130]),([w3,w237,w2,w191,w30],[1,3,5,7,57,10,11,101,17,32,21,149,130])]
noncomputable def s9_G5x43 : List StP :=[([w104,w152,w3,w1,w52,w2],[3,49,11,4,25,2,7,18,24,48,29]),([w309,w3,w1,w2,w58,w51],[3,5,39,29,24,25,7,49,1,38,11,66,55,4,124]),([w45,w26,w3,w1,w125,w51],[24,63,9,1,17,7,25,18,13,49,11,4]),([w45,w3,w1,w343,w53,w51],[5,6,60,4,1,7,11,63,111,49,48,69,133]),([w45,w3,w1,w344,w53,w51],[5,6,32,1,7,11,63,4,111,49,48,14,69,25,133]),([w174,w3,w74,w2,w30,w51],[33,4,1,2,13,69,10,11,35]),([w123,w1,w2,w124,w80,w30],[0,5,7,25,3,4,29,33,15,10,50,2,154]),([w3,w1,w2,w345,w30,w51],[1,2,3,4,13,57,23,10,11,5,120]),([w3,w1,w221,w30,w51],[1,31,5,6,7,63,22,10,11,4,133,154]),([w186,w346,w2,w30,w51],[1,2,3,7,54,23,10,6,96,50,150,130])]
noncomputable def s9_G5x44 : List StP :=[([w90,w310,w3,w49,w2,w30],[5,24,9,56,10,6,82,37,34,1,3,17,44,7,23,4]),([w68,w104,w45,w3,w1,w2],[0,3,1,24,19,9,11,4,87,14,5,49,48]),([w347,w60,w3,w1,w2,w51],[0,3,5,21,11,51,32,7,57,2,68,48,39,14,69]),([w104,w11,w2,w13,w58,w51],[0,1,49,3,6,24,25,4,7,12,5,44,11,55,90,124]),([w298,w3,w1,w75,w30,w51],[1,31,10,5,4,11,6,51,3,7,52,25,41,86,154]),([w348,w256,w3,w1,w30,w51],[1,31,3,32,45,51,53,5,46,9,14,29]),([w45,w3,w49,w125,w2,w51],[0,3,4,24,1,7,17,18,9,5,49,29,69]),([w45,w3,w32,w13,w135,w51],[7,9,14,2,4,1,5,29,3,17,13,61,23,63,25]),([w349,w1,w2,w30,w51],[33,2,3,4,5,6,7,25,15,10,75]),([w350,w1,w74,w30,w51],[1,2,3,4,5,6,7,10,11,25,13]),([w292,w84,w1,w210,w2,w30],[1,5,85,10,6,25,15,3,43,17,50,39,52,14,8,125]),([w3,w351,w1,w2,w30,w51],[1,5,6,31,7,9,13,10,3,24,39,4]),([w3,w253,w1,w32,w30,w51],[1,5,9,14,31,4,6,7,34,45,26,27,41,126]),([w3,w1,w47,w13,w58,w51],[0,49,11,4,2,7,13,1,3,111,5,48,51,63,52,14,25]),([w11,w32,w13,w58,w51],[0,49,9,14,3,29,4,1,20,63,18,23,162,124,159])]
noncomputable def s9_G5x45 : List StP :=[([w301,w3,w1,w2,w58,w51],[3,5,39,29,24,25,7,49,20,90,1,11,6]),([w21,w45,w1,w153,w2,w30],[0,15,11,1,3,5,25,17,42,7,21,36,23,10,6,126,130]),([w21,w98,w1,w63,w30,w51],[1,7,9,25,31,17,13,10,11,3,5,15,41,130]),([w60,w28,w1,w13,w30,w51],[0,1,31,3,11,23,6,4,111,13,75,51,25,41,119]),([w60,w352,w1,w13,w30,w51],[1,5,11,32,31,4,51,111,17,13,19,14,25,41,126]),([w119,w311,w49,w2,w30,w51],[5,6,7,9,10,100,4,39,33,1,17,62,120]),([w212,w1,w353,w30,w51],[33,2,3,4,5,6,7,25,15,10,75]),([w3,w354,w2,w64,w30,w51],[1,7,9,39,29,31,34,13,4,24,10,11,120,141]),([w3,w1,w47,w13,w30,w147],[0,1,31,7,11,13,9,10,14,3,5,48,19,23,51]),([w3,w1,w47,w13,w30,w57],[0,1,21,4,5,23,19,10,3,7,48,11,51,14]),([w3,w1,w339,w13,w30,w51],[1,10,11,21,7,13,6,3,5,23,51,52,101,41,4]),([w3,w1,w32,w97,w30,w51],[1,5,22,11,2,4,7,23,29,6,45,48,26,27]),([w3,w1,w32,w355,w30,w51],[1,5,11,4,2,7,23,6,13,29,3,48,27,14]),([w3,w261,w32,w13,w30,w51],[1,70,11,21,7,13,6,3,5,106,51,52,101,41,4]),([w222,w1,w356,w30,w51],[1,2,3,4,7,15,29,25,34,11,13,84,139]),([w1,w270,w13,w30,w51],[1,9,31,3,7,11,32,6,41,13,10,39,20,104,23,130,162,126]),([w1,w11,w47,w13,w30,w51],[0,1,4,3,7,11,29,13,6,17,48,19,51,14,101,130])]
noncomputable def s9_G5x46 : List StP :=[([w104,w45,w3,w98,w1,w52],[0,3,24,19,11,25,4,5,1,35,49,68,48]),([w357,w3,w49,w2,w30,w51],[3,4,5,6,7,9,69,1,70,10,2,134,130]),([w112,w45,w1,w63,w30,w51],[0,3,9,4,6,10,41,11,1,21,22,27,61,63,162]),([w298,w358,w3,w1,w30,w51],[1,10,11,21,3,22,5,35,7,19,23,51,25,4,126]),([w359,w45,w1,w63,w30,w51],[0,3,4,6,19,87,41,25,1,7,21,36,11,39,14]),([w232,w3,w1,w2,w30,w51],[1,3,5,11,31,32,23,7,57,35,46,24,9,14,4,156]),([w45,w3,w118,w32,w2,w51],[0,1,3,4,7,9,5,69,10,35,49,68,61,23,29,131]),([w45,w3,w2,w141,w129,w30],[0,3,5,6,1,4,10,17,69,2,7,36,9,50,130]),([w138,w234,w1,w2,w30,w51],[0,1,3,5,85,25,29,15,84,4,17,10,6,139]),([w28,w1,w125,w13,w30,w51],[1,9,31,6,3,13,4,11,47,5,7,26,104,10,75,41,130]),([w176,w1,w32,w13,w30,w51],[1,15,3,11,21,22,6,2,7,23,75,25,41,4]),([w360,w1,w74,w30,w51],[1,2,3,4,5,6,7,10,11,25,13]),([w3,w1,w65,w2,w30,w51],[0,1,3,5,7,9,31,28,14,29,39]),([w3,w1,w150,w2,w30,w51],[0,1,3,7,11,29,34,14,17,13,48,39,119]),([w3,w1,w336,w141,w30,w58],[3,9,52,4,5,6,21,1,7,49,10,25,159,162]),([w3,w1,w74,w141,w129,w30],[3,7,8,4,5,6,1,10,50,11,2,154,177]),([w3,w49,w148,w2,w51],[1,2,3,4,5,7,100,9,55,23,10,29,171,130]),([w1,w61,w32,w13,w30,w51],[1,9,3,11,32,6,4,7,49,13,107,18,23,10,101,164])]
noncomputable def s9_G5x47 : List StP :=[([w361,w145,w3,w1,w30,w51],[1,102,31,5,6,7,23,11,48,13,27,9,14,162,141]),([w90,w21,w159,w1,w2,w30],[0,1,3,5,24,21,11,22,23,4,35,7,15,6]),([w225,w152,w3,w1,w2,w51],[0,3,49,4,2,5,51,24,57,25,55,14,29]),([w68,w3,w11,w2,w58,w51],[0,1,11,18,14,3,49,63,25,5,48,39,62,64]),([w56,w3,w1,w30,w51],[0,1,31,5,6,7,11,102,13,14,20,141,153]),([w256,w100,w3,w1,w30,w51],[1,31,3,32,5,45,29,53,7,11]),([w100,w45,w3,w98,w1,w51],[0,3,1,5,24,19,25,6,4,35,49,68,11]),([w100,w45,w3,w2,w135,w51],[1,3,5,7,39,29,20,4,2,24,11,69,131]),([w100,w3,w11,w2,w58,w51],[0,1,5,20,29,3,49,12,90,11,39]),([w45,w26,w3,w1,w47,w51],[0,1,7,3,5,11,63,17,14,25,6,111,85,49,68,48,4]),([w45,w26,w3,w32,w135,w51],[7,9,14,2,3,5,1,17,63,25,85,61,4]),([w45,w170,w1,w2,w53,w51],[3,4,5,6,1,7,11,25,24,49,48,69,133]),([w45,w360,w1,w2,w53,w51],[3,4,5,6,1,7,11,25,24,49,48,69,133]),([w45,w360,w1,w2,w127,w51],[3,4,5,6,1,7,20,24,49,14,69,25,133]),([w45,w3,w2,w124,w80,w30],[0,3,5,4,1,10,69,2,17,7,36,87,9,23,50,130]),([w45,w1,w63,w32,w51],[0,3,4,9,63,1,7,10,6,11,13,20,49,162,126]),([w144,w3,w1,w47,w2,w51],[0,3,4,1,7,5,11,57,25,35,46,24,49,68,48,63]),([w144,w3,w1,w32,w2,w51],[3,4,9,11,1,7,5,57,25,35,49,68,23,10]),([w3,w293,w1,w32,w30,w51],[1,5,9,14,31,4,34,7,13,27,23,98,41,126]),([w3,w1,w74,w124,w80,w30],[0,3,7,8,4,5,29,1,10,50,11,2,154]),([w3,w1,w74,w345,w30,w51],[1,2,3,4,13,57,10,11,5]),([w3,w362,w2,w58,w51],[1,3,49,9,23,17,14,29,66,63,11,12,20,150,168]),([w134,w1,w47,w30,w51],[0,1,2,3,4,7,11,6,20,13,34,19,51,130,133]),([w134,w1,w32,w30,w51],[1,2,3,4,15,11,7,6,13,84,20,34,18,126,133,162]),([w1,w270,w61,w13,w30,w51],[1,9,3,11,32,7,49,21,13,107,23,10,6,101,4,126,164])]
noncomputable def s9_G5x48 : List StP :=[([w45,w3,w363,w2,w30,w59],[3,1,5,9,6,4,10,17,24,7,87,80,14,2,120]),([w45,w3,w2,w141,w30,w59],[0,3,5,6,1,4,10,17,69,78,7,36,9,2,130]),([w364,w195,w2,w30,w51],[33,2,3,5,26,25,10,29,14,96,23,159]),([w3,w297,w74,w30,w51],[1,2,3,4,5,6,7,100,10,11]),([w3,w49,w2,w244,w30,w51],[1,2,3,4,5,6,9,7,13,55,120,130]),([w3,w215,w54,w30,w51],[3,7,57,10,1,5,31,6,96,50,35,130,149]),([w3,w365,w74,w30,w51],[1,2,3,5,7,57,10,11,101,39,22,29,130]),([w84,w195,w2,w30,w51],[1,3,5,85,25,10,6,4,96,14,17,50,29,151])]
noncomputable def s9_G5x49 : List StP :=[([w104,w3,w1,w2,w324,w58],[3,5,24,11,25,29,4,7,9,1,26,55]),([w60,w3,w1,w13,w30,w59],[0,111,87,5,4,11,78,23,2,1,3,24,7,10,51,14,88,124]),([w100,w142,w3,w1,w2,w30],[1,3,5,24,20,39,29,31,4,11]),([w45,w3,w299,w2,w30,w51],[1,3,5,10,6,21,61,100,17,37,7,38,120,125]),([w162,w3,w49,w2,w30,w51],[1,2,3,5,10,22,23,6,109,82,7,9,120,130]),([w366,w3,w1,w2,w30,w51],[3,5,7,8,21,10,37,22,23,29,1,38,39,41,130]),([w367,w3,w1,w2,w30,w51],[3,5,7,8,21,10,39,23,37,11,1,64,34,130]),([w3,w95,w1,w2,w30,w51],[0,7,8,21,9,6,10,4,34,1,3,107,41,130]),([w3,w1,w313,w52,w2,w30],[1,3,7,11,5,9,28,14,75,17,46,108,19,10,89,90])]
noncomputable def s9_G5x50 : List StP :=[([w107,w3,w1,w2,w368,w30],[1,3,24,21,22,48,23,55,5,17,46,9,11,4]),([w145,w186,w1,w32,w30,w51],[1,2,9,11,7,13,10,3,27,23,72,6,4]),([w100,w3,w1,w52,w2,w58],[3,11,25,4,7,49,2,28,1,111,24,88]),([w45,w3,w98,w52,w30,w59],[0,3,1,10,5,4,69,6,17,7,21,19,36,23,2,130]),([w45,w3,w47,w2,w191,w51],[3,7,2,4,1,5,17,11,46,24,63,131,134]),([w45,w3,w32,w2,w191,w51],[1,3,7,10,11,2,4,17,61,23,69]),([w45,w3,w2,w124,w30,w59],[3,5,4,1,10,69,78,17,2,7,36,87,9,23,130,131]),([w369,w49,w2,w30,w51],[33,2,3,4,5,102,7,69,9,10,149,150,171]),([w3,w370,w49,w2,w30,w51],[1,5,6,31,7,100,9,10,3]),([w3,w20,w49,w2,w30,w51],[1,5,6,31,7,100,9,10,3]),([w3,w84,w49,w2,w30,w51],[1,5,6,13,69,9,10,17,3]),([w3,w1,w47,w2,w371,w51],[0,3,4,5,49,2,7,28,11,1,46,24,48,63]),([w3,w1,w2,w372,w30,w51],[3,4,5,6,7,21,9,2,13,36,11,55,120]),([w3,w49,w373,w30,w51],[1,3,5,6,7,100,9,31,10,32,40,130,149]),([w3,w49,w2,w43,w30,w51],[1,5,6,31,7,100,9,10,3,120,130]),([w136,w1,w2,w30,w51],[0,3,4,7,62,21,23,10,6,2,37,150,173])]
noncomputable def s9_G5x51 : List StP :=[([w374,w98,w1,w63,w2,w30],[1,7,25,9,17,21,11,15,10,75,3,41,139]),([w104,w115,w3,w49,w52,w30],[0,3,4,7,19,5,35,39,2,1,105,24,87,23,69,120,124,171]),([w104,w157,w3,w1,w2,w30],[0,1,3,5,9,15,70,11,14,7,28,48,19]),([w375,w3,w1,w2,w30,w51],[3,4,5,7,21,9,23,29,1,61,10,11,57,55,124,130]),([w357,w3,w49,w52,w2,w30],[3,4,7,69,5,2,1,19,70,9,10,120,130,156,171]),([w60,w26,w3,w1,w30,w59],[3,5,111,87,11,78,24,10,14,2,1,109,7,51,88,4,124]),([w60,w3,w297,w2,w30,w51],[1,3,5,11,31,32,23,35,46,24,7,9,69,4,130]),([w60,w3,w49,w2,w30,w51],[1,3,5,31,32,23,24,9,29,35,7,69,4,130,120]),([w88,w45,w3,w2,w30,w51],[1,3,4,5,9,61,31,2,35,7,19,70,113,69,131]),([w142,w3,w1,w52,w2,w30],[1,3,48,11,4,2,5,23,24,7,21,22,9,14,29,156]),([w45,w3,w2,w242,w30,w51],[1,3,5,10,4,21,36,69,2,17,7,9,29]),([w45,w3,w2,w85,w53,w59],[0,3,4,1,24,17,18,6,2,5,7,68,9,134]),([w174,w3,w52,w2,w30,w59],[3,13,69,78,4,17,11,2,87,9]),([w119,w28,w49,w2,w30,w51],[5,9,6,10,26,4,100,3,33,17,7,60,23,97,120]),([w28,w3,w376,w2,w30,w51],[1,2,5,9,6,10,23,57,3,7,107,60,141]),([w162,w3,w54,w2,w30,w51],[1,2,3,5,10,22,23,6,109,82,7,50,130,149]),([w41,w3,w49,w2,w30,w51],[1,2,3,5,9,32,23,10,82,7,28,29,41]),([w3,w354,w125,w13,w30,w51],[1,7,9,28,31,6,10,11,3,47,5,52,41,4,130]),([w311,w1,w125,w13,w30,w51],[1,7,9,4,28,31,11,17,39,43,5,10,6,41,130]),([w311,w49,w2,w13,w30,w51],[1,7,100,9,4,31,6,39,47,109,5,10,41,141]),([w1,w313,w2,w13,w30,w51],[1,7,9,4,28,3,39,6,14,47,5,17,10,89,90,130])]
noncomputable def s9_G5x52 : List StP :=[([w45,w3,w2,w331,w30,w59],[3,5,6,1,4,10,17,69,2,7,36,9,50,120,130]),([w45,w3,w2,w126,w30,w59],[1,3,5,9,6,4,24,17,10,50,57,120]),([w119,w42,w49,w2,w30,w51],[5,6,9,10,7,69,33,17,26,22,4,149]),([w377,w3,w1,w2,w30,w51],[1,2,3,4,5,13,57,10,11,23]),([w3,w1,w47,w13,w30,w59],[0,7,78,4,5,11,2,13,1,3,111,48,19,87,10,14]),([w3,w1,w52,w2,w30,w378],[3,7,8,4,11,78,2,1,5,87,9,10,119]),([w3,w1,w2,w141,w30,w128],[0,3,5,6,4,21,9,57,1,7,10,11,69,119,125,130]),([w3,w190,w195,w30,w51],[1,3,5,7,57,10,31,6,96,14,17,50,29,130,149])]
noncomputable def s9_G5x53 : List StP :=[([w196,w3,w1,w2,w141,w58],[0,3,5,24,25,7,49,6,28,9,1,11,62,66,56,4,124]),([w104,w3,w1,w2,w141,w58],[0,3,5,24,25,7,49,6,28,9,1,43,11,66,56,4,124]),([w104,w3,w11,w52,w2,w58],[0,1,11,25,49,3,18,2,24,5,82,19,39,90,88]),([w379,w3,w1,w2,w30,w51],[3,4,5,6,7,9,31,20,2,36,70,11,120]),([w45,w3,w98,w2,w53,w59],[0,3,1,24,17,4,7,31,6,5,27,18,9,124]),([w45,w63,w2,w30,w51,w59],[0,3,6,4,1,10,69,31,17,7,36,9,50,101,130]),([w119,w54,w2,w30,w51],[5,7,69,10,6,33,4,3,96,50,17,149,169,150]),([w176,w3,w49,w2,w30,w51],[1,3,5,6,9,21,22,24,7,15,10,50,120,130]),([w3,w1,w210,w52,w85,w30],[1,3,68,11,4,25,5,19,35,46,7,50,75,29,171]),([w3,w1,w52,w2,w30,w380],[17,7,8,22,11,4,78,10,14,5,87,23,119]),([w3,w1,w2,w141,w30,w381],[1,2,3,4,5,6,9,7,11,57,130]),([w3,w91,w2,w69,w30,w51],[0,1,2,3,4,5,9,23,7,13,29,130,149]),([w3,w91,w2,w30,w51],[1,2,3,4,5,7,100,9,98,10,130,149]),([w3,w346,w2,w30,w51],[1,2,3,5,7,57,10,6,96,50,149,130]),([w3,w54,w2,w30,w51],[1,2,3,5,7,57,10,6,96,50,149,130]),([w3,w376,w2,w30,w51],[1,2,3,5,7,57,9,6,96,10,149,141,171])]
noncomputable def s9_G5x54 : List StP :=[([w45,w12,w3,w2,w53,w59],[0,7,1,24,28,17,82,5,40,31,3,9,6,41,4]),([w45,w3,w52,w85,w30,w59],[0,3,4,1,69,17,10,6,5,68,19,36,87,23,78,2,171]),([w382,w3,w297,w2,w30,w51],[5,6,7,9,10,69,13,33,1,3,17,39]),([w119,w3,w49,w2,w30,w51],[5,6,7,9,10,69,13,33,1,3,17,4]),([w28,w3,w215,w54,w30,w51],[10,1,5,31,6,50,13,23,3,35,82,7,26,22]),([w176,w3,w1,w2,w383,w51],[1,3,5,6,9,21,22,11,7,15,50]),([w3,w1,w2,w141,w72,w30],[0,1,2,3,4,5,6,57,7,9,10,124]),([w3,w384,w2,w30,w51],[1,2,3,5,7,57,10,11,101,39,22,130,149]),([w3,w385,w2,w30,w51],[1,2,3,5,7,57,10,101,32,50,149,130]),([w3,w61,w52,w2,w30,w59],[0,3,1,5,7,78,10,17,22,23,49,21,13,87,9,50,2]),([w11,w52,w13,w191,w30,w51],[7,57,4,1,3,11,107,87,12,16,6,101,130,124])]
noncomputable def s9_G5x55 : List StP :=[([w68,w3,w11,w2,w30,w59],[0,1,7,28,14,3,78,87,10,109,5,48,84,64]),([w112,w3,w93,w49,w30,w51],[0,3,9,1,31,32,5,27,69,35,105,7,19,23,130]),([w60,w226,w26,w3,w1,w30],[1,11,3,5,21,22,23,14,111,35,7,19,87,51,78,4]),([w60,w226,w3,w1,w13,w30],[1,21,11,111,87,5,4,23,3,24,7,19,10,51,52,14,78]),([w88,w3,w11,w2,w30,w51],[0,1,5,7,9,28,3,29,20,31,44,108,10,39,78,2,120]),([w45,w3,w2,w324,w30,w59],[0,3,5,4,1,10,69,31,17,7,36,87,9,23,50,64,130]),([w3,w49,w50,w2,w30,w51],[0,1,7,100,9,6,31,10,3,47,5,41,130,120]),([w3,w49,w2,w69,w30,w51],[1,2,3,4,5,9,23,7,13,29,56,120,130]),([w3,w49,w2,w386,w30,w51],[1,7,100,9,29,31,6,10,3,141,120]),([w1,w49,w50,w2,w30,w51],[0,3,4,7,25,9,6,10,41,1]),([w49,w50,w2,w30,w51],[0,1,3,4,7,69,9,6,31,44,10,41,130])]
noncomputable def s9_G5x56 : List StP :=[([w68,w21,w28,w1,w30,w51],[0,1,11,31,5,13,104,14,23,35,7,22,102,130]),([w104,w60,w26,w3,w1,w30],[0,1,3,5,21,22,23,11,14,35,7,51,4]),([w104,w60,w3,w1,w13,w30],[0,1,21,5,4,23,11,3,24,82,7,19,10,89,51,52]),([w104,w3,w1,w277,w52,w2],[3,11,25,4,5,24,88,1,7,49,87,27,142]),([w21,w28,w1,w2,w53,w57],[0,1,2,5,9,23,3,10,39,112,7,22,6,133]),([w137,w28,w1,w2,w30,w51],[1,2,3,5,11,23,13,22,14,54,4,42]),([w327,w226,w3,w1,w2,w30],[5,24,22,10,4,13,29,11,1,17,23,14,57,78]),([w152,w26,w3,w1,w30,w51],[21,11,51,6,25,14,2,3,39,5,7,29,88,4,119]),([w3,w1,w2,w64,w58,w51],[0,24,39,29,25,34,12,9,7,1,49,13,11,94,55,2]),([w3,w49,w11,w52,w2,w30],[0,1,7,100,3,5,9,10,109,17,44,105,108,19,130]),([w3,w49,w78,w52,w2,w30],[0,7,100,5,9,10,1,3,17,44,108,19,4,130,171])]
noncomputable def s9_G5x57 : List StP :=[([w68,w28,w3,w1,w2,w57],[0,1,2,9,19,10,13,14,3,5,7,48,22,178]),([w104,w45,w3,w1,w2,w124],[3,5,4,29,1,24,9,39,7,49,68,11,69,57,124]),([w301,w45,w3,w1,w2,w51],[3,5,6,39,7,1,20,29,24,85,49,9,11,69,120]),([w21,w161,w1,w2,w30,w51],[1,11,3,5,21,22,23,14,35,24,7,15,54,78,6,125]),([w60,w282,w1,w13,w30,w51],[1,31,3,32,11,51,25,2,111,7,19,14,29,41,119]),([w60,w26,w1,w272,w30,w51],[1,3,5,11,31,32,4,23,111,7,19,51,119]),([w45,w3,w1,w2,w64,w51],[0,24,39,29,25,9,6,1,4,17,7,49,13,11,120]),([w387,w3,w49,w2,w30,w51],[3,4,5,6,7,69,9,10,1]),([w388,w3,w49,w2,w30,w51],[3,4,5,6,7,69,9,10,1]),([w3,w1,w389,w13,w30,w51],[1,7,8,9,31,6,10,3,47,5,11,52,41,4,130]),([w11,w336,w13,w30,w58,w51],[21,9,14,3,29,25,6,1,5,44,7,49,107,4,159])]
noncomputable def s9_G5x58 : List StP :=[([w390,w3,w1,w2,w30,w51],[1,2,5,13,25,22,4,10,11,23,120]),([w152,w3,w1,w13,w30,w51],[0,21,11,51,6,5,4,29,25,2,3,7,23,14,41,88,119]),([w3,w1,w336,w141,w30],[1,2,3,4,5,6,7,8,9,52,10])]
noncomputable def s9_G5x59 : List StP :=[([w44,w325,w3,w1,w58,w51],[3,9,23,29,8,39,6,58,37,1,7,27]),([w196,w45,w3,w1,w2,w141],[0,3,5,6,4,1,24,9,25,49,11,57,62,124]),([w104,w267,w3,w1,w52,w2],[3,1,5,11,25,4,2,7,28,49,48,87,9]),([w104,w45,w3,w1,w52,w391],[3,4,1,24,5,46,9,71,35,7,49,68,19,11,63,57]),([w104,w45,w3,w1,w2,w141],[0,3,5,24,6,9,25,4,1,43,49,48,11,124]),([w21,w45,w1,w149,w30,w51],[0,9,11,1,3,5,102,22,17,7,21,36,10,25,6,126]),([w320,w28,w1,w52,w30,w51],[1,2,3,13,54,4,11,7,22,75,52,29,6,130]),([w155,w45,w1,w2,w53,w51],[0,3,4,5,6,1,7,11,25,24,49,48,69,139]),([w45,w3,w1,w2,w392,w51],[5,6,11,59,25,4,1,7,14,3,17,49,48,13,133]),([w3,w299,w1,w52,w2,w30],[3,7,8,21,11,2,5,10,37,109,87,23,141,177]),([w3,w228,w2,w30,w58,w51],[3,5,21,9,14,6,1,4,17,49,36,25,119])]
noncomputable def s9_G5x60 : List StP :=[([w68,w45,w3,w2,w59],[0,1,3,7,17,28,24,87,4,82,78,6,5,133,124,131]),([w104,w45,w3,w1,w2,w324],[3,5,24,4,11,25,9,29,7,49,68,57]),([w21,w1,w213,w2,w30,w51],[15,25,11,21,20,3,5,39,29,1,42,10,6]),([w393,w28,w1,w74,w30,w51],[1,2,10,11,5,23,3,7,26,13,22,6]),([w60,w234,w1,w13,w30,w51],[1,31,3,11,4,22,51,29,6,111,7,14,25,41,119]),([w160,w45,w1,w2,w30,w51],[0,3,4,5,9,11,1,23,35,85,36,10,25,168]),([w45,w3,w32,w85,w51,w59],[0,3,4,1,10,68,2,17,69,5,7,9,61,23,29]),([w26,w3,w1,w47,w30,w59],[0,3,5,7,78,87,11,10,14,2,1,42,109,111,45,48,19,4])]
noncomputable def s9_G5x61 : List StP :=[([w68,w3,w49,w2,w30],[0,1,3,7,17,28,4,9,19,10,21,87,5,133,141]),([w104,w45,w3,w1,w52,w85],[3,4,11,25,1,24,19,17,7,87,57,2]),([w394,w3,w49,w2,w30],[1,3,105,19,7,9,17,28,4,10,21,39,120,130]),([w309,w45,w3,w1,w2,w51],[3,5,4,29,7,1,25,24,9,49,68,11,39,57,120]),([w390,w3,w1,w74,w30,w51],[1,2,13,25,22,4,10,11,23]),([w45,w3,w47,w52,w2,w59],[0,3,7,2,4,1,17,24,14,29,133]),([w45,w3,w32,w52,w2,w59],[3,7,2,4,1,17,69,24,9,61,23,29,131]),([w3,w159,w164,w1,w2,w30],[1,3,5,6,24,57,39,21,9,50,11]),([w3,w93,w1,w49,w52,w30],[0,3,7,8,19,10,4,5,1,105,148]),([w3,w1,w395,w13,w30,w51],[1,7,8,10,11,21,6,3,5,52,101,41,4,130])]
noncomputable def s9_G5x62 : List StP :=[([w68,w21,w45,w3,w1,w51],[0,11,1,7,17,14,13,5,8,3,49,68,48]),([w68,w21,w3,w1,w58,w51],[0,11,5,7,49,14,13,29,8,1,3,48,63,78,102,6]),([w68,w12,w3,w1,w58,w51],[5,11,3,63,39,29,7,49,8,1,48,19,28,78,102,6]),([w21,w45,w139,w2,w30,w51],[0,1,4,9,11,3,5,21,22,23,49,64,6]),([w21,w45,w140,w2,w30,w51],[0,1,4,15,11,3,5,22,23,31,7,64,6]),([w21,w11,w2,w53,w30,w59],[0,1,5,7,10,14,13,29,3,109,45,24,48,67,9,78,31,6]),([w100,w45,w3,w1,w52,w2],[3,11,4,25,7,1,5,24,9,111,35,49,68,48]),([w138,w28,w1,w2,w30,w51],[0,1,3,5,9,6,10,13,62,4,17,85,23,119]),([w28,w1,w2,w396,w30,w51],[33,2,3,5,10,75,23,7,26,60,22,6,4]),([w397,w131,w1,w2,w30,w51],[0,1,42,5,54,2,3,9,59,43,17,19,23,10,39,119]),([w131,w159,w1,w2,w30,w51],[1,3,42,54,5,39,29,31,9,23,125,150]),([w3,w1,w47,w2,w233,w59],[0,3,4,5,7,78,11,2,1,45,24,48,87,9,178]),([w3,w1,w74,w30,w127],[1,2,3,4,5,6,7,10,11,13,20,150,130]),([w49,w11,w2,w13,w30,w51],[0,1,7,100,9,4,3,6,47,5,17,107,10,79,130]),([w49,w78,w2,w13,w30,w51],[0,7,69,9,1,4,3,6,47,5,17,107,10,39,130])]
noncomputable def s9_G5x63 : List StP :=[([w68,w21,w3,w1,w30,w57],[0,1,21,5,9,48,11,14,3,7,19,102]),([w68,w21,w1,w11,w30,w51],[0,7,11,1,14,5,13,44,29,17,45,48,39]),([w68,w45,w3,w1,w210,w2],[0,3,1,19,9,25,63,4,11,5,49,48,75]),([w68,w12,w3,w1,w30,w57],[1,5,9,21,19,3,22,40,7,48,11,51,58,102]),([w104,w45,w3,w1,w2,w331],[3,5,24,6,9,11,25,4,49,48]),([w70,w11,w2,w13,w30,w51],[0,21,9,1,7,28,4,3,44,96,5,17,19,57,55,124]),([w21,w28,w1,w74,w30,w51],[1,2,10,11,5,23,3,7,26,13,22,6]),([w100,w45,w3,w1,w85,w51],[3,4,25,24,6,5,19,29,7,11,2]),([w3,w1,w2,w398,w30,w57],[1,2,3,4,5,6,48,57,7,11])]
noncomputable def s9_D5 : BTree StP :=(BN (BN (BN (BN (BN (BN (BL s9_G5x0) (BL s9_G5x1)) (BN (BL s9_G5x2) (BL s9_G5x3))) (BN (BN (BL s9_G5x4) (BL s9_G5x5)) (BN (BL s9_G5x6) (BL s9_G5x7)))) (BN (BN (BN (BL s9_G5x8) (BL s9_G5x9)) (BN (BL s9_G5x10) (BL s9_G5x11))) (BN (BN (BL s9_G5x12) (BL s9_G5x13)) (BN (BL s9_G5x14) (BL s9_G5x15))))) (BN (BN (BN (BN (BL s9_G5x16) (BL s9_G5x17)) (BN (BL s9_G5x18) (BL s9_G5x19))) (BN (BN (BL s9_G5x20) (BL s9_G5x21)) (BN (BL s9_G5x22) (BL s9_G5x23)))) (BN (BN (BN (BL s9_G5x24) (BL s9_G5x25)) (BN (BL s9_G5x26) (BL s9_G5x27))) (BN (BN (BL s9_G5x28) (BL s9_G5x29)) (BN (BL s9_G5x30) (BL s9_G5x31)))))) (BN (BN (BN (BN (BN (BL s9_G5x32) (BL s9_G5x33)) (BN (BL s9_G5x34) (BL s9_G5x35))) (BN (BN (BL s9_G5x36) (BL s9_G5x37)) (BN (BL s9_G5x38) (BL s9_G5x39)))) (BN (BN (BN (BL s9_G5x40) (BL s9_G5x41)) (BN (BL s9_G5x42) (BL s9_G5x43))) (BN (BN (BL s9_G5x44) (BL s9_G5x45)) (BN (BL s9_G5x46) (BL s9_G5x47))))) (BN (BN (BN (BN (BL s9_G5x48) (BL s9_G5x49)) (BN (BL s9_G5x50) (BL s9_G5x51))) (BN (BN (BL s9_G5x52) (BL s9_G5x53)) (BN (BL s9_G5x54) (BL s9_G5x55)))) (BN (BN (BN (BL s9_G5x56) (BL s9_G5x57)) (BN (BL s9_G5x58) (BL s9_G5x59))) (BN (BN (BL s9_G5x60) (BL s9_G5x61)) (BN (BL s9_G5x62) (BL s9_G5x63)))))))
set_option maxHeartbeats 0 in theorem s9_C5x0 : K true s9_T s9_t 4 s9_D4 s9_G5x0 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C5x1 : K true s9_T s9_t 4 s9_D4 s9_G5x1 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C5x2 : K true s9_T s9_t 4 s9_D4 s9_G5x2 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C5x3 : K true s9_T s9_t 4 s9_D4 s9_G5x3 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C5x4 : K true s9_T s9_t 4 s9_D4 s9_G5x4 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C5x5 : K true s9_T s9_t 4 s9_D4 s9_G5x5 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C5x6 : K true s9_T s9_t 4 s9_D4 s9_G5x6 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C5x7 : K true s9_T s9_t 4 s9_D4 s9_G5x7 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C5x8 : K true s9_T s9_t 4 s9_D4 s9_G5x8 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C5x9 : K true s9_T s9_t 4 s9_D4 s9_G5x9 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C5x10 : K true s9_T s9_t 4 s9_D4 s9_G5x10 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C5x11 : K true s9_T s9_t 4 s9_D4 s9_G5x11 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C5x12 : K true s9_T s9_t 4 s9_D4 s9_G5x12 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C5x13 : K true s9_T s9_t 4 s9_D4 s9_G5x13 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C5x14 : K true s9_T s9_t 4 s9_D4 s9_G5x14 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C5x15 : K true s9_T s9_t 4 s9_D4 s9_G5x15 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C5x16 : K true s9_T s9_t 4 s9_D4 s9_G5x16 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C5x17 : K true s9_T s9_t 4 s9_D4 s9_G5x17 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C5x18 : K true s9_T s9_t 4 s9_D4 s9_G5x18 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C5x19 : K true s9_T s9_t 4 s9_D4 s9_G5x19 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C5x20 : K true s9_T s9_t 4 s9_D4 s9_G5x20 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C5x21 : K true s9_T s9_t 4 s9_D4 s9_G5x21 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C5x22 : K true s9_T s9_t 4 s9_D4 s9_G5x22 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C5x23 : K true s9_T s9_t 4 s9_D4 s9_G5x23 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C5x24 : K true s9_T s9_t 4 s9_D4 s9_G5x24 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C5x25 : K true s9_T s9_t 4 s9_D4 s9_G5x25 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C5x26 : K true s9_T s9_t 4 s9_D4 s9_G5x26 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C5x27 : K true s9_T s9_t 4 s9_D4 s9_G5x27 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C5x28 : K true s9_T s9_t 4 s9_D4 s9_G5x28 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C5x29 : K true s9_T s9_t 4 s9_D4 s9_G5x29 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C5x30 : K true s9_T s9_t 4 s9_D4 s9_G5x30 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C5x31 : K true s9_T s9_t 4 s9_D4 s9_G5x31 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C5x32 : K true s9_T s9_t 4 s9_D4 s9_G5x32 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C5x33 : K true s9_T s9_t 4 s9_D4 s9_G5x33 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C5x34 : K true s9_T s9_t 4 s9_D4 s9_G5x34 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C5x35 : K true s9_T s9_t 4 s9_D4 s9_G5x35 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C5x36 : K true s9_T s9_t 4 s9_D4 s9_G5x36 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C5x37 : K true s9_T s9_t 4 s9_D4 s9_G5x37 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C5x38 : K true s9_T s9_t 4 s9_D4 s9_G5x38 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C5x39 : K true s9_T s9_t 4 s9_D4 s9_G5x39 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C5x40 : K true s9_T s9_t 4 s9_D4 s9_G5x40 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C5x41 : K true s9_T s9_t 4 s9_D4 s9_G5x41 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C5x42 : K true s9_T s9_t 4 s9_D4 s9_G5x42 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C5x43 : K true s9_T s9_t 4 s9_D4 s9_G5x43 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C5x44 : K true s9_T s9_t 4 s9_D4 s9_G5x44 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C5x45 : K true s9_T s9_t 4 s9_D4 s9_G5x45 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C5x46 : K true s9_T s9_t 4 s9_D4 s9_G5x46 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C5x47 : K true s9_T s9_t 4 s9_D4 s9_G5x47 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C5x48 : K true s9_T s9_t 4 s9_D4 s9_G5x48 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C5x49 : K true s9_T s9_t 4 s9_D4 s9_G5x49 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C5x50 : K true s9_T s9_t 4 s9_D4 s9_G5x50 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C5x51 : K true s9_T s9_t 4 s9_D4 s9_G5x51 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C5x52 : K true s9_T s9_t 4 s9_D4 s9_G5x52 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C5x53 : K true s9_T s9_t 4 s9_D4 s9_G5x53 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C5x54 : K true s9_T s9_t 4 s9_D4 s9_G5x54 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C5x55 : K true s9_T s9_t 4 s9_D4 s9_G5x55 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C5x56 : K true s9_T s9_t 4 s9_D4 s9_G5x56 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C5x57 : K true s9_T s9_t 4 s9_D4 s9_G5x57 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C5x58 : K true s9_T s9_t 4 s9_D4 s9_G5x58 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C5x59 : K true s9_T s9_t 4 s9_D4 s9_G5x59 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C5x60 : K true s9_T s9_t 4 s9_D4 s9_G5x60 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C5x61 : K true s9_T s9_t 4 s9_D4 s9_G5x61 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C5x62 : K true s9_T s9_t 4 s9_D4 s9_G5x62 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C5x63 : K true s9_T s9_t 4 s9_D4 s9_G5x63 = true := by decide +kernel
theorem s9_I5 : LevelNT true s9_T 5 s9_D5 := (LN (LN (LN (LN (LN (LN (LL s9_B s9_W s9_I4 s9_C5x0) (LL s9_B s9_W s9_I4 s9_C5x1)) (LN (LL s9_B s9_W s9_I4 s9_C5x2) (LL s9_B s9_W s9_I4 s9_C5x3))) (LN (LN (LL s9_B s9_W s9_I4 s9_C5x4) (LL s9_B s9_W s9_I4 s9_C5x5)) (LN (LL s9_B s9_W s9_I4 s9_C5x6) (LL s9_B s9_W s9_I4 s9_C5x7)))) (LN (LN (LN (LL s9_B s9_W s9_I4 s9_C5x8) (LL s9_B s9_W s9_I4 s9_C5x9)) (LN (LL s9_B s9_W s9_I4 s9_C5x10) (LL s9_B s9_W s9_I4 s9_C5x11))) (LN (LN (LL s9_B s9_W s9_I4 s9_C5x12) (LL s9_B s9_W s9_I4 s9_C5x13)) (LN (LL s9_B s9_W s9_I4 s9_C5x14) (LL s9_B s9_W s9_I4 s9_C5x15))))) (LN (LN (LN (LN (LL s9_B s9_W s9_I4 s9_C5x16) (LL s9_B s9_W s9_I4 s9_C5x17)) (LN (LL s9_B s9_W s9_I4 s9_C5x18) (LL s9_B s9_W s9_I4 s9_C5x19))) (LN (LN (LL s9_B s9_W s9_I4 s9_C5x20) (LL s9_B s9_W s9_I4 s9_C5x21)) (LN (LL s9_B s9_W s9_I4 s9_C5x22) (LL s9_B s9_W s9_I4 s9_C5x23)))) (LN (LN (LN (LL s9_B s9_W s9_I4 s9_C5x24) (LL s9_B s9_W s9_I4 s9_C5x25)) (LN (LL s9_B s9_W s9_I4 s9_C5x26) (LL s9_B s9_W s9_I4 s9_C5x27))) (LN (LN (LL s9_B s9_W s9_I4 s9_C5x28) (LL s9_B s9_W s9_I4 s9_C5x29)) (LN (LL s9_B s9_W s9_I4 s9_C5x30) (LL s9_B s9_W s9_I4 s9_C5x31)))))) (LN (LN (LN (LN (LN (LL s9_B s9_W s9_I4 s9_C5x32) (LL s9_B s9_W s9_I4 s9_C5x33)) (LN (LL s9_B s9_W s9_I4 s9_C5x34) (LL s9_B s9_W s9_I4 s9_C5x35))) (LN (LN (LL s9_B s9_W s9_I4 s9_C5x36) (LL s9_B s9_W s9_I4 s9_C5x37)) (LN (LL s9_B s9_W s9_I4 s9_C5x38) (LL s9_B s9_W s9_I4 s9_C5x39)))) (LN (LN (LN (LL s9_B s9_W s9_I4 s9_C5x40) (LL s9_B s9_W s9_I4 s9_C5x41)) (LN (LL s9_B s9_W s9_I4 s9_C5x42) (LL s9_B s9_W s9_I4 s9_C5x43))) (LN (LN (LL s9_B s9_W s9_I4 s9_C5x44) (LL s9_B s9_W s9_I4 s9_C5x45)) (LN (LL s9_B s9_W s9_I4 s9_C5x46) (LL s9_B s9_W s9_I4 s9_C5x47))))) (LN (LN (LN (LN (LL s9_B s9_W s9_I4 s9_C5x48) (LL s9_B s9_W s9_I4 s9_C5x49)) (LN (LL s9_B s9_W s9_I4 s9_C5x50) (LL s9_B s9_W s9_I4 s9_C5x51))) (LN (LN (LL s9_B s9_W s9_I4 s9_C5x52) (LL s9_B s9_W s9_I4 s9_C5x53)) (LN (LL s9_B s9_W s9_I4 s9_C5x54) (LL s9_B s9_W s9_I4 s9_C5x55)))) (LN (LN (LN (LL s9_B s9_W s9_I4 s9_C5x56) (LL s9_B s9_W s9_I4 s9_C5x57)) (LN (LL s9_B s9_W s9_I4 s9_C5x58) (LL s9_B s9_W s9_I4 s9_C5x59))) (LN (LN (LL s9_B s9_W s9_I4 s9_C5x60) (LL s9_B s9_W s9_I4 s9_C5x61)) (LN (LL s9_B s9_W s9_I4 s9_C5x62) (LL s9_B s9_W s9_I4 s9_C5x63)))))))
noncomputable def s9_G6x0 : List StP :=[([w224,w34,w3,w1,w30,w51],[0,1,3,7,29,8,23,11,17,34,39,31,28,22,19,9,130,125,172]),([w90,w3,w1,w32,w2,w399,w51],[1,5,22,4,11,13,2,14,17,57,3,82,7,21,74,9,23,53,25,20,119]),([w90,w3,w1,w2,w69,w51],[0,1,3,5,57,4,13,2,11,23,14,29,25,21,20,24,26,9,139,119,175]),([w90,w3,w73,w2,w30,w51],[1,3,5,2,6,11,25,22,39,21,23,14,20,29,66,24,7,9,139,149,132,141,150]),([w400,w3,w1,w2,w30,w51],[1,2,5,13,25,22,11,4,14,6,23,133,132,138]),([w280,w3,w11,w2,w58,w51],[1,5,9,18,29,3,14,25,21,11,32,2,6,66,20,49,4,150,168,149]),([w401,w3,w1,w11,w2,w30,w51],[5,7,11,6,13,14,1,3,29,32,44,48,31,4,141,120,149,150]),([w44,w3,w1,w52,w2,w30,w59],[0,3,78,7,11,4,10,23,2,1,5,48,27,18,9,6,131,154]),([w92,w3,w1,w2,w30,w51],[0,1,3,5,11,4,2,57,23,14,21,22,29,25,20,24,7,9,139,124,130,149]),([w112,w3,w1,w74,w30,w51],[0,1,3,10,11,31,5,4,27,8,29,22,2,7,23,124,133,154,130,120]),([w298,w3,w1,w74,w30,w51],[0,1,3,10,11,31,4,5,57,29,22,25,2,7,23,51,142,130,133,139,177]),([w100,w26,w3,w1,w30,w51],[0,1,7,31,5,3,19,6,29,32,10,20,18,17,13,23,39,34,11,4,130,135]),([w100,w3,w1,w13,w30,w51],[0,1,31,7,5,4,19,6,29,13,20,10,23,34,3,11,41,141,135]),([w402,w3,w1,w2,w30,w51],[3,5,6,9,1,2,14,25,32,20,10,11,39,8,7,21,4,139,125,119,130]),([w403,w3,w1,w2,w30,w51],[1,3,5,6,9,2,14,25,22,21,39,20,11,8,7,139,125,132]),([w404,w3,w1,w2,w30,w51],[3,4,5,6,9,1,7,8,10,31,11,17,13,2,149,151,124]),([w405,w3,w1,w2,w13,w30,w51],[0,1,7,8,10,11,17,6,4,21,34,3,5,9,57,31,41,130,119,120]),([w45,w28,w175,w1,w2,w30,w51],[5,9,1,11,6,4,3,10,8,17,21,26,36,60,22,23,25,34,149,125]),([w45,w3,w1,w2,w13,w53,w51],[0,1,7,11,25,28,17,14,8,6,3,5,24,49,48,69,41,4,147,149]),([w45,w3,w139,w2,w30,w51],[0,1,3,5,6,9,21,25,10,17,11,32,2,39,8,49,36,97,150,125,149]),([w45,w3,w140,w2,w30,w51],[0,1,3,5,6,9,69,31,10,17,11,32,8,2,7,36,97,149,125,150]),([w197,w162,w3,w1,w2,w30,w51],[0,1,2,5,3,11,22,23,14,82,7,9,10,57,6,132,125,133]),([w406,w3,w1,w2,w30,w51],[1,2,3,13,23,10,11,29,18,39,8,6,22,135,136,126]),([w42,w407,w1,w2,w30,w51],[1,5,6,9,2,14,3,42,22,25,39,85,37,11,13,32,139,125,126]),([w408,w3,w1,w2,w30,w51],[1,3,5,6,9,2,14,25,39,20,10,11,42,7,21,22,139,125,126]),([w409,w3,w1,w2,w30,w51],[0,1,3,5,6,9,2,14,7,25,39,37,11,42,13,22,139,125,126]),([w176,w3,w1,w2,w53,w51],[1,3,5,6,7,2,11,25,28,39,14,20,21,22,24,48,59,130,146,125]),([w176,w3,w1,w2,w30,w51],[1,3,5,6,9,2,14,25,22,21,39,20,37,11,7,139,125,126]),([w3,w159,w1,w2,w53,w30],[0,1,3,5,6,11,2,7,10,28,39,14,22,24,48,67,130,136,125,150]),([w3,w1,w410,w11,w2,w30,w51],[5,6,7,11,1,3,32,13,14,29,17,44,48,9,39,57,149,138,150]),([w3,w1,w61,w32,w2,w30,w51],[0,1,3,9,11,5,32,17,7,49,68,21,13,18,23,10,126,150,164,125]),([w3,w1,w213,w2,w30,w51],[0,3,5,9,25,6,21,39,11,20,10,29,22,8,1,149,125,119,130]),([w3,w1,w2,w43,w53,w30,w51],[1,5,6,31,4,7,11,13,14,3,48,9,57,130,133]),([w3,w1,w2,w216,w30,w51],[0,7,8,21,9,39,29,34,11,2,4,10,79,125,159,120,130]),([w3,w1,w2,w182,w53,w30,w51],[3,5,4,2,34,7,11,29,39,1,48,10,25,130,142,149]),([w3,w1,w2,w135,w53,w30,w51],[3,5,4,2,34,7,11,29,39,1,48,18,9,25,130,120,149]),([w1,w411,w13,w30,w51],[0,1,7,25,9,31,6,3,11,39,44,22,10,41,5,126,124,130,194])]
noncomputable def s9_G6x1 : List StP :=[([w90,w28,w3,w159,w1,w2,w30],[0,1,5,21,6,3,23,11,10,57,24,82,13,22,9,75,54,125,120]),([w90,w28,w1,w2,w13,w30,w51],[0,1,3,6,21,11,4,54,2,5,82,13,9,75,14,25,41,83,153,133]),([w401,w3,w1,w2,w30,w51],[1,2,3,4,5,6,7,11,28,14,20,133,138,119,130]),([w44,w45,w360,w1,w2,w51],[0,9,1,3,4,23,6,14,17,7,25,10,13,11,20,5,49,18,62,150,151,133]),([w44,w3,w1,w32,w43,w30,w51],[1,9,14,31,5,7,13,6,4,3,35,45,23,51,41,34,126]),([w104,w3,w1,w47,w2,w30],[0,1,3,4,2,5,11,7,14,28,9,10,29,23,39,24,48,19,130,156,119,141]),([w104,w3,w1,w125,w52,w30],[0,1,3,9,16,4,2,5,7,11,28,39,23,46,48,130,141,131,156]),([w104,w3,w49,w52,w2,w30],[0,3,4,1,2,5,9,7,28,10,39,23,46,24,19,11,69,130,120,141,156]),([w267,w60,w3,w1,w2,w30,w51],[0,3,5,11,1,32,2,23,46,24,21,10,57,4,142,132,149]),([w217,w45,w3,w1,w2,w53,w51],[0,3,4,1,7,5,11,25,29,32,24,49,68,48,63,69,6,131,124,149]),([w112,w405,w3,w1,w2,w30,w51],[0,3,4,1,10,5,21,11,22,35,7,27,18,9,23,57,31,131,119,130]),([w112,w45,w3,w1,w2,w53,w51],[0,3,4,1,18,5,11,25,22,29,45,24,7,21,36,27,63,69,142,149,131]),([w60,w45,w3,w1,w2,w30,w51],[0,3,5,11,4,1,23,22,29,25,24,21,9,69,57,131,149,124,132,142]),([w60,w3,w352,w1,w2,w30,w51],[0,1,5,11,2,23,22,14,57,25,21,3,24,13,9,132,125]),([w60,w3,w1,w277,w2,w30,w51],[0,3,5,11,4,57,29,25,23,21,22,1,24,10,78,142,149]),([w227,w162,w3,w1,w2,w30,w51],[0,3,5,10,11,1,22,23,17,21,57,25,66,6,136,164,149]),([w405,w3,w84,w1,w2,w30,w51],[0,5,6,1,13,25,10,11,17,4,3,9,57,149,139]),([w45,w412,w3,w1,w2,w30,w51],[3,4,5,6,10,1,25,14,7,21,36,9,134,130,133]),([w45,w413,w3,w1,w2,w30,w51],[3,4,5,6,9,10,25,1,36,14,20,31,124,133]),([w45,w41,w3,w1,w2,w30,w51],[0,3,5,9,10,1,22,23,11,17,21,28,99,25,8,41,151,120,126,149]),([w45,w3,w84,w1,w2,w53,w51],[0,5,6,1,11,25,17,14,8,13,3,24,7,85,69,4,137]),([w45,w3,w1,w32,w2,w43,w51],[9,1,7,5,14,17,13,8,4,3,49,68,10,99,11,63,25,94,162]),([w45,w3,w1,w125,w2,w30,w51],[3,4,9,11,1,29,17,25,5,7,21,36,10,53,131,150,130,122,135]),([w45,w3,w1,w2,w244,w51],[0,3,4,5,6,9,25,1,7,10,11,17,8,20,49,36,124,125]),([w162,w3,w1,w414,w2,w30,w51],[3,5,10,11,6,57,39,8,22,23,1,21,25,136,149]),([w176,w3,w1,w32,w2,w30,w51],[0,1,3,9,11,2,5,22,21,7,15,23,53,25,20,126,130,139]),([w3,w259,w1,w2,w30,w51],[0,1,3,4,5,6,9,7,10,25,31,11,17,13,2,125,124,120,130]),([w3,w1,w210,w2,w30,w415,w51],[1,3,4,9,18,23,25,17,34,39,5,45,7,10,50,31,134,130,133]),([w3,w1,w270,w61,w2,w30,w51],[0,1,3,9,11,5,32,17,7,49,68,21,13,23,10,164,125,126,130]),([w3,w1,w410,w2,w30,w51],[1,3,5,6,7,11,32,21,28,14,20,17,39,9,57,78,31,130,146,119,149]),([w3,w1,w416,w2,w30,w51],[1,3,5,6,10,11,7,32,17,28,39,20,49,21,57,150,164,146]),([w3,w1,w417,w2,w30,w51],[1,3,5,6,9,21,14,32,20,10,17,11,39,7,150,126,146]),([w3,w1,w125,w52,w30,w51],[1,2,3,4,5,7,11,29,28,20,23,16,46,9,53,130,131,141,133]),([w3,w1,w2,w124,w80,w30,w51],[3,5,7,8,4,29,2,1,10,124,130,119,126]),([w3,w1,w2,w141,w129,w30,w51],[3,5,7,8,6,4,2,1,10,124,130,119,125]),([w3,w1,w2,w418,w53,w30,w51],[1,2,3,4,5,34,11,7,48,18,9,20,150,131]),([w3,w1,w2,w53,w419,w51],[1,2,3,4,5,6,7,48,58,25,28,20,9,57,133,130,149]),([w3,w255,w2,w30,w51,w59],[0,3,5,7,100,31,6,17,4,10,40,37,2,47,9,50,133,149,125,130,122]),([w3,w61,w11,w2,w58,w51],[5,9,14,1,3,18,6,49,25,29,96,11,66,20,90,21,13,39,150,168,149])]
noncomputable def s9_G6x2 : List StP :=[([w104,w21,w3,w1,w2,w58,w51],[0,24,25,7,49,5,4,29,13,9,1,3,30,11,62,66,55,6,140,150]),([w104,w45,w3,w98,w1,w2,w51],[0,3,1,24,9,25,17,6,4,5,7,49,27,18,11,39,20,134]),([w104,w12,w3,w1,w2,w58,w51],[24,25,7,49,28,9,5,8,29,3,1,11,39,66,55,6,41,4,145,149]),([w22,w3,w49,w2,w30,w51],[0,1,3,4,7,9,8,5,10,34,31,18,35,17,29,130,150,119,141]),([w405,w28,w3,w1,w2,w30,w51],[5,6,1,10,11,21,3,23,7,26,13,22,9,57,31,119,125]),([w45,w197,w3,w1,w2,w53,w51],[0,5,6,1,7,3,11,8,39,82,85,49,48,25,62,32,100,136,149]),([w45,w28,w3,w1,w2,w53,w51],[0,5,6,1,13,3,11,8,23,39,42,82,7,21,26,61,100,25,62,136,149]),([w45,w162,w3,w1,w2,w30,w51],[0,3,5,10,11,6,1,22,23,17,21,57,100,25,8,136,119,149]),([w45,w3,w98,w1,w32,w30,w51],[0,3,9,14,4,5,1,6,35,45,7,21,36,10,25,150,119]),([w45,w3,w32,w2,w135,w51],[0,3,7,9,11,4,2,1,5,17,25,29,13,10,39,8,61,23,131,150,129]),([w37,w3,w1,w32,w2,w58,w51],[0,9,49,3,2,11,39,5,10,29,1,28,63,25,62,8,4,155,162]),([w26,w3,w1,w52,w30,w59],[0,7,25,3,5,87,78,11,10,2,13,39,22,23,6,1,19,4,144,154,124,177]),([w28,w3,w1,w74,w30,w51],[0,1,2,5,10,11,6,3,13,8,23,39,7,26,22,177,130,133,139]),([w176,w3,w1,w213,w2,w30,w51],[3,5,9,6,14,21,22,39,25,20,29,1,50,8,125,139]),([w3,w1,w420,w2,w30,w51],[1,3,5,9,34,7,14,32,17,10,13,18,11,39,29,20,49,21,28,150,126,119,120,130,186]),([w3,w1,w410,w61,w2,w30,w51],[1,3,5,6,32,11,7,17,49,21,48,13,9,150,149,125,141]),([w3,w1,w47,w32,w2,w58,w51],[0,3,4,49,2,7,11,5,29,1,48,26,18,9,23,25,133,131]),([w3,w1,w47,w2,w58,w51],[0,3,4,5,49,11,29,2,7,28,14,25,20,39,8,1,24,63,57,131,133,142,156]),([w3,w1,w148,w2,w58,w51],[0,3,5,9,4,21,11,25,29,20,90,10,23,39,8,2,1,7,124,131,159]),([w3,w1,w421,w2,w30,w58,w51],[3,4,5,11,21,25,29,2,39,1,7,49,9,23,16,156,131,142]),([w3,w1,w201,w2,w30,w51],[0,3,5,21,9,25,4,11,20,29,31,10,39,23,8,2,131,159]),([w3,w1,w74,w13,w30,w51],[0,1,7,8,10,11,31,6,4,34,2,3,5,41,177,147,154,133,139]),([w3,w1,w2,w244,w30,w58,w51],[0,3,5,9,6,14,4,21,2,39,29,1,7,49,25,124]),([w3,w11,w32,w2,w58,w51],[0,9,14,5,1,3,49,29,25,20,2,66,40,11,12,18,23,39,168,159,124,150])]
noncomputable def s9_G6x3 : List StP :=[([w224,w104,w28,w3,w1,w2,w30],[0,1,19,3,9,16,21,10,13,11,5,7,26,22,28,75,14,57,130,139,135]),([w224,w3,w159,w1,w2,w30],[0,1,3,7,8,11,17,29,10,34,39,18,21,22,5,19,9,130,136,125]),([w90,w37,w3,w1,w2,w30,w51],[0,1,2,3,5,11,22,6,21,82,7,9,23,75,57,25,4,132,130,120]),([w422,w222,w1,w2,w30,w51],[0,1,2,15,29,11,22,7,34,4,25,37,3,26,13,139,126,125]),([w104,w21,w1,w11,w2,w30,w51],[0,1,5,3,29,7,9,4,12,13,17,44,45,24,10,11,39,57,6,125,130]),([w423,w60,w3,w1,w2,w30,w51],[1,5,11,31,23,3,4,29,24,13,22,9,57,132,125,141,142]),([w424,w3,w1,w32,w2,w30,w51],[1,2,3,4,9,11,5,7,13,29,45,18,150]),([w424,w3,w1,w2,w30,w51],[1,2,3,4,5,7,9,11,29,13,10,18,20,126,120,141,150,184]),([w60,w28,w3,w1,w2,w30,w51],[0,1,5,11,31,23,3,14,57,35,82,13,22,9,54,25,132,125,142]),([w425,w3,w1,w52,w30,w58,w51],[3,4,11,21,25,2,29,5,39,35,49,27,9,23,16,156,131]),([w256,w3,w1,w30,w51],[0,1,31,3,5,6,45,51,9,14,32,10,39,119,133,150,124]),([w155,w98,w1,w2,w30,w51],[1,7,9,25,3,4,17,10,6,11,31,13,5,130,151,125]),([w426,w3,w1,w2,w30,w51],[3,4,1,5,7,8,10,11,31,34,17,29,9,57,6,2,141,150,130]),([w427,w3,w428,w1,w2,w30,w51],[9,1,5,14,31,34,7,13,3,35,28,6,4,130,119,168]),([w429,w3,w1,w148,w2,w30,w51],[0,3,4,5,9,11,1,23,31,35,21,25,124,149]),([w429,w3,w1,w2,w30,w51],[3,4,5,9,1,11,25,31,34,10,20,17,29,8,7,21,6,149,151,124]),([w430,w3,w1,w2,w30,w51],[1,3,4,5,9,11,21,25,23,29,20,31,17,14,8,34,7,149,124,119,125]),([w431,w3,w1,w32,w2,w30,w51],[3,4,9,17,11,31,5,7,13,10,1,45,28,23,162,149]),([w432,w45,w3,w2,w30,w51],[33,4,1,35,6,9,21,25,10,11,17,8,31,7,36,150,124,125,149]),([w45,w26,w3,w2,w30,w58,w51],[0,9,14,6,3,1,17,21,25,8,2,5,30,49,36,11,4,125]),([w45,w234,w3,w2,w30,w58,w51],[0,5,3,9,11,6,1,21,29,25,8,31,17,49,36,15,10,39,125,133]),([w45,w42,w84,w1,w2,w30,w51],[5,6,9,10,1,25,4,3,42,17,85,22,61,11,8,149,119,179]),([w45,w3,w1,w32,w85,w30,w51],[0,3,4,9,11,1,5,6,35,45,68,36,23,10,25,2,150,130]),([w45,w3,w1,w433,w30,w51],[3,4,5,6,9,10,25,1,11,17,8,68,36,64,149,124,125]),([w45,w3,w434,w2,w30,w51],[1,3,4,5,9,21,25,11,34,17,10,29,8,31,49,36,64,150,124,126,149]),([w45,w3,w435,w2,w30,w51],[1,3,4,5,9,25,31,10,34,17,14,8,7,36,64,149,124,126]),([w45,w436,w1,w2,w30,w51],[3,4,5,6,9,10,25,1,11,17,8,85,36,2,149,124,125]),([w28,w131,w1,w2,w30,w51],[0,1,5,9,2,23,11,3,26,10,62,39,29,17,42,13,22,126,119,125,133]),([w28,w3,w1,w275,w2,w30,w51],[1,5,9,31,34,10,3,28,23,35,13,22,18,11,54,150,124]),([w28,w3,w1,w125,w2,w30,w51],[0,1,2,9,29,3,13,11,28,10,5,7,26,22,135,130,125]),([w437,w3,w1,w2,w30,w51],[0,1,3,9,2,5,7,11,25,32,29,13,37,39,14,18,23,41,4,130,126,120,149]),([w438,w3,w1,w2,w30,w51],[1,3,5,9,2,11,25,22,23,39,21,29,20,37,14,7,41,139,126,120,149]),([w3,w1,w271,w32,w2,w30,w51],[0,3,9,2,5,7,10,11,39,29,1,42,45,28,23,159,162,130]),([w3,w1,w270,w2,w30,w51],[0,1,3,9,5,7,11,31,32,29,10,18,17,13,39,20,28,23,4,2,130,126,186,119]),([w3,w1,w149,w30,w51],[1,3,5,6,7,8,9,31,10,11,39,17,22,126,125,130,149]),([w3,w1,w11,w47,w2,w30,w51],[0,5,7,11,1,3,28,14,29,17,44,48,9,39,57,6,125,119,130,149]),([w3,w1,w47,w32,w2,w30,w57],[0,1,2,3,4,5,29,7,48,23,53,133,178]),([w3,w1,w47,w148,w2,w30,w51],[1,2,3,4,5,23,11,46,7,9,55,20,133,130,131,132]),([w3,w1,w47,w2,w30,w51],[1,2,3,4,5,7,11,28,14,29,20,23,9,57,6,141,131,130,132]),([w3,w1,w47,w2,w30,w147],[0,1,2,3,4,5,7,11,65,9,10,14,20,13,29,57,6,130,131,142]),([w3,w1,w47,w2,w30,w57],[0,1,2,3,4,5,23,48,11,9,10,14,29,7,19,57,156,133,131,178]),([w3,w1,w439,w2,w30,w51],[1,2,3,4,9,11,5,7,29,18,13,23,37,14,20,28,6,141,131,126]),([w3,w1,w339,w2,w30,w51],[0,1,2,3,4,10,11,5,7,28,29,20,23,57,130,131,119,125,133,142]),([w3,w1,w32,w66,w30,w51],[0,1,2,3,4,5,11,7,23,14,29,20,13,45,27,65,130,131,126,132]),([w3,w1,w32,w2,w96,w51],[1,2,3,4,7,11,5,18,14,29,20,13,28,45,27,130,131,153]),([w3,w1,w148,w2,w53,w51],[1,2,3,4,5,7,11,20,28,14,29,23,48,9,53,141,131,119]),([w3,w1,w395,w2,w30,w200,w51],[3,7,8,10,11,4,31,2,39,1,5,29,133,119]),([w3,w1,w336,w2,w53,w58,w51],[0,3,4,49,2,11,29,7,25,1,5,24,68,48,26,18,52,20,133,131]),([w3,w1,w52,w13,w30,w57],[0,1,21,48,8,4,11,19,5,10,23,2,3,7,14,29,161,147,139,141,132]),([w3,w1,w211,w13,w30,w51],[0,1,7,8,9,31,6,4,5,10,11,34,2,3,23,41,161,147,130,133,139]),([w3,w1,w2,w244,w53,w30,w51],[1,2,3,4,5,6,11,7,48,13,9,20,120,130]),([w3,w261,w32,w2,w30,w51],[0,1,2,3,4,70,11,5,7,29,13,20,45,106,57,130,131,193,133]),([w3,w440,w2,w30,w51],[1,2,3,4,5,6,7,8,9,10,11,125,126,133]),([w3,w61,w73,w2,w30,w51],[3,5,9,11,6,96,1,7,17,18,10,39,29,20,49,21,25,150,164,146,141]),([w3,w11,w336,w2,w30,w58,w51],[0,9,14,3,21,29,25,1,2,47,42,5,40,7,49,11,39,79,159,125,150]),([w3,w11,w52,w2,w191,w30,w51],[0,7,57,1,3,2,5,11,44,46,108,10,39,12,16,130,120,154,169]),([w441,w1,w32,w2,w30,w51],[1,2,3,4,15,11,5,7,29,13,84,14,20,45,76,6,130,126,131]),([w1,w11,w52,w13,w30,w51],[0,7,25,1,4,3,11,6,32,41,17,107,19,29,177,147,119,130,140])]
noncomputable def s9_G6x4 : List StP :=[([w90,w100,w3,w1,w32,w2,w30],[0,1,3,5,4,9,11,2,10,14,20,24,7,23,53,55,31,130,120]),([w90,w41,w3,w1,w2,w30,w51],[0,1,3,5,2,22,23,11,21,14,82,28,9,57,25,41,120,153]),([w442,w3,w1,w74,w30,w51],[0,1,2,5,10,11,6,7,22,25,4,3,26,13,133,139,150,130]),([w443,w3,w195,w2,w30,w51],[0,3,5,10,6,21,32,7,14,2,28,50,29,20,1,36,57,4,150,155,120,130]),([w68,w170,w1,w2,w30,w51],[0,1,7,11,2,3,4,14,6,18,17,20,13,34,5,133,153,125,130,174]),([w104,w21,w28,w1,w2,w30,w51],[0,1,2,5,3,9,23,39,29,13,10,82,7,26,22,11,54,6,125,139]),([w21,w159,w1,w2,w30,w51],[0,1,7,62,3,5,2,4,10,39,29,13,22,23,15,6,130,135,125]),([w112,w3,w1,w66,w30,w51],[1,3,11,31,5,4,27,8,23,29,14,22,17,7,6,132,142,130,133,156]),([w112,w3,w1,w2,w53,w57],[0,1,3,31,5,4,9,48,18,29,10,11,22,17,24,7,23,51,178,142,133]),([w298,w3,w1,w2,w30,w51],[0,1,3,5,10,31,11,4,57,29,22,25,17,7,9,23,51,142,119,130,133,125]),([w60,w3,w1,w2,w53,w51],[1,3,5,7,31,4,11,57,28,29,14,25,17,22,23,24,48,51,130,142,141]),([w60,w3,w1,w2,w30,w51],[1,3,5,11,31,4,57,23,29,22,14,25,17,24,7,9,132,142,130,156]),([w60,w3,w1,w2,w30,w57],[0,1,3,5,21,4,23,9,11,57,10,14,25,17,22,29,24,48,156,132,142]),([w327,w3,w1,w52,w2,w30,w51],[1,2,13,25,22,4,5,11,23,46,14,29,126]),([w100,w3,w1,w47,w2,w30],[0,1,3,4,11,2,5,7,14,28,9,10,29,20,31,23,39,24,19,130,131,141]),([w444,w3,w1,w2,w30,w51],[0,1,3,7,11,8,17,14,16,6,31,18,39,22,5,4,130,144,124,133]),([w445,w3,w1,w2,w30,w51],[1,3,4,7,9,8,17,11,29,34,31,18,5,149,130,135,124,125]),([w22,w3,w255,w2,w30,w51],[1,3,4,7,9,8,17,5,10,34,31,11,40,47,35,61,124,130]),([w45,w234,w3,w1,w32,w2,w51],[0,1,7,5,25,3,9,29,8,20,17,85,49,68,15,61,23,10,37,11,39,131,162]),([w45,w3,w32,w2,w58,w51],[0,3,9,11,4,5,49,2,1,17,25,29,10,39,8,7,61,23,124,122,168,120,131]),([w412,w3,w1,w2,w30,w51],[1,3,4,5,6,7,31,8,10,58,20,17,9,130,134,141]),([w413,w3,w1,w2,w30,w51],[1,3,4,5,6,9,25,31,14,20,17,10,8,134,151]),([w446,w3,w1,w2,w30,w51],[1,2,3,7,10,11,28,29,34,39,8,22,5,4,130,135,120,149]),([w28,w3,w1,w47,w2,w30,w51],[0,1,2,5,11,3,23,13,14,7,26,22,9,57,6,132,125,130,131]),([w364,w3,w1,w32,w2,w58,w51],[9,5,49,39,29,14,25,10,8,1,3,7,26,13,28,23,2,168,162]),([w42,w3,w1,w74,w30,w51],[0,1,5,6,10,11,2,3,7,25,37,39,42,13,22,139,136,150,130]),([w360,w1,w2,w30,w51,w447],[1,2,3,4,7,23,29,25,14,13,6,9,130,133]),([w3,w1,w318,w2,w30,w51],[1,3,5,10,11,31,34,32,57,4,17,29,7,150,142,141,125,130]),([w3,w1,w11,w125,w2,w30,w51],[0,7,9,28,1,3,11,40,29,10,16,5,17,44,39,125,130,119,131]),([w3,w1,w448,w2,w30,w51],[1,3,5,6,9,31,14,32,18,17,10,11,39,7,150,126,149,130]),([w3,w1,w32,w2,w449,w51],[1,2,3,4,9,11,45,7,29,18,10,13,74,28,20,23,57,130,131,122]),([w3,w1,w125,w2,w30,w51],[1,2,3,4,7,9,11,28,29,10,16,20,5,130,135,131]),([w3,w1,w66,w13,w30,w51],[0,1,7,8,11,31,6,4,23,14,17,34,3,5,41,132,147,130,139,141]),([w3,w1,w74,w75,w30,w51],[0,1,7,8,10,11,31,6,4,34,2,3,5,41,177,147,130,133,139]),([w3,w1,w2,w122,w69,w30,w51],[0,1,2,3,4,5,23,11,46,7,13,9,132,130]),([w3,w1,w2,w450,w30,w51],[1,2,3,4,5,7,9,25,11,29,10,13,130,139,126]),([w3,w1,w2,w71,w244,w30,w51],[0,1,2,3,4,5,6,11,7,48,13,9,132,130]),([w3,w1,w2,w71,w141,w30],[0,1,2,3,4,5,6,7,11,28,14,9,57,130,125,132]),([w3,w1,w2,w244,w245,w30,w51],[0,3,5,9,6,14,4,7,2,39,29,1,70,25,124,149]),([w3,w1,w2,w97,w30,w51],[0,1,7,8,22,23,11,6,31,4,14,17,9,132,147,130]),([w3,w11,w2,w53,w30,w200,w51],[5,1,3,31,6,96,7,11,29,44,48,13,10,39,14,25,120,130]),([w3,w11,w2,w53,w30,w58,w51],[5,3,21,6,96,1,2,11,44,108,7,49,9,39,25,120,141,149,150])]
noncomputable def s9_G6x5 : List StP :=[([w90,w3,w159,w1,w2,w30],[0,1,3,5,6,24,11,21,10,57,22,39,14,23,17,55,7,9,136,130,125]),([w267,w3,w1,w2,w30,w51],[0,3,5,10,11,4,1,2,57,34,25,29,7,21,9,6,149,119,131,125,150]),([w451,w3,w1,w2,w30,w51],[1,3,5,11,4,2,57,34,21,22,23,14,25,29,24,7,9,149,132,130,150]),([w328,w175,w1,w2,w30,w51],[0,5,9,1,3,26,8,11,96,6,4,39,34,17,22,10,7,21,149,151,150]),([w328,w3,w73,w2,w30,w51],[0,5,9,3,1,25,11,6,17,96,10,39,29,66,7,21,13,149,151,150]),([w427,w3,w84,w1,w2,w30,w51],[9,1,5,14,34,17,13,25,4,3,28,10,6,149,119,168]),([w452,w3,w1,w2,w30,w51],[3,4,7,9,8,1,5,10,34,31,18,11,29,17,6,130,150,119,125]),([w45,w175,w3,w1,w2,w53,w51],[0,5,6,1,11,25,17,14,8,7,34,3,24,49,48,26,13,69,4,125]),([w45,w114,w3,w1,w2,w53,w51],[0,5,6,1,7,3,11,25,39,24,85,49,48,59,69,8,32,136,139,149]),([w45,w42,w3,w1,w2,w53,w51],[0,5,6,1,7,3,11,25,39,24,85,49,48,13,36,60,59,69,8,146,149]),([w45,w176,w3,w1,w2,w30,w51],[3,5,6,9,14,1,22,17,21,37,69,25,8,20,125,139,149]),([w45,w3,w1,w149,w30,w51],[0,3,5,6,9,10,25,1,17,11,32,39,8,7,21,36,149,125,126,130,150]),([w45,w3,w1,w32,w2,w399,w51],[9,1,42,4,5,14,17,13,8,3,45,7,21,74,23,10,99,11,25,162]),([w45,w3,w1,w2,w127,w51],[0,3,4,5,6,1,7,14,25,20,17,28,58,8,24,49,69,134,133,124,150,131]),([w45,w3,w1,w2,w453,w51],[3,4,5,6,9,1,14,25,20,17,10,8,7,21,36,150,124,134,126]),([w454,w3,w1,w2,w30,w51],[3,4,5,6,7,8,1,10,58,17,20,21,9,31,130,150,141]),([w455,w3,w1,w2,w30,w51],[3,4,5,6,9,25,1,10,20,17,14,8,21,149,124,151]),([w456,w3,w1,w2,w30,w51],[3,4,5,6,7,8,1,10,11,17,20,21,9,31,130,138]),([w457,w3,w1,w2,w30,w51],[3,4,5,6,9,25,1,10,20,11,17,8,21,149,125,119,130]),([w174,w3,w1,w32,w2,w30,w51],[3,4,9,17,11,5,13,10,1,45,7,28,23,29,151,162,149,122]),([w28,w3,w1,w32,w2,w58,w51],[0,9,3,5,21,11,10,8,39,29,1,42,45,7,49,28,23,25,62,2,124,162,168]),([w212,w42,w1,w2,w30,w51],[0,33,5,6,9,2,3,7,25,10,75,39,26,22,139,125,126]),([w212,w408,w1,w2,w30,w51],[0,33,5,6,15,2,10,25,3,75,39,20,42,7,22,139,125,126]),([w34,w3,w1,w2,w30,w51,w57],[1,3,2,23,32,9,57,20,17,10,5,7,48,11,41,4,135,130,133,172]),([w94,w3,w1,w30,w51],[1,3,5,6,7,8,9,31,39,11,17,22,37,14,126,125,130,172]),([w3,w186,w1,w2,w53,w30,w51],[1,2,23,6,7,28,11,14,3,48,9,57,130,133]),([w3,w186,w1,w2,w30,w127,w51],[1,2,7,23,6,28,14,20,58,3,9,130,133]),([w3,w134,w1,w2,w53,w30,w51],[1,2,6,7,11,28,14,3,5,48,9,57,141,133,130]),([w3,w98,w1,w32,w30,w51],[0,1,3,5,9,14,4,7,6,31,29,17,13,10,20,45,27,101,130,151,158,126]),([w3,w1,w458,w2,w30,w51],[3,4,5,6,7,8,9,10,1,17,11,21,149,124,125]),([w3,w1,w277,w2,w30,w51],[0,3,4,5,10,11,57,21,29,25,34,31,1,150,142,119,125]),([w3,w1,w139,w32,w2,w30,w51],[0,3,9,21,5,13,10,11,39,29,2,1,45,7,26,28,23,159,162]),([w3,w1,w140,w32,w2,w30,w51],[0,3,9,31,5,7,10,11,2,20,1,42,45,18,23,39,77,162,139,126]),([w3,w1,w459,w2,w30,w51],[3,5,28,9,25,21,10,29,39,34,11,2,22,1,126,150,149]),([w3,w1,w460,w2,w30,w51],[3,5,7,8,9,10,31,34,39,29,22,58,2,1,6,4,139,126,150]),([w3,w1,w340,w2,w30,w51],[0,1,2,3,4,7,9,11,28,5,10,29,20,23,130,131,119,125,133]),([w3,w1,w125,w2,w58,w51],[0,3,24,11,4,7,49,28,2,29,25,16,39,8,20,1,5,131,122]),([w3,w1,w2,w69,w251,w30,w51],[0,3,5,9,4,11,21,13,23,29,39,1,10,25,124,149]),([w3,w1,w2,w43,w135,w30,w51],[5,7,8,9,14,2,34,29,4,1,3,70,155,168,124,149]),([w3,w1,w2,w461,w418,w30,w51],[1,2,3,4,5,34,11,7,48,18,9,149,150]),([w462,w1,w2,w30,w51],[1,2,3,4,5,6,7,8,9,10,11,125,126,133]),([w186,w1,w2,w53,w30,w51],[0,1,2,3,4,23,6,7,11,104,14,48,9,54,133,130]),([w186,w1,w2,w30,w127,w51],[0,1,2,3,4,7,23,6,14,20,104,9,133,130]),([w134,w1,w2,w53,w30,w51],[0,1,2,3,4,6,7,11,18,14,34,48,15,54,133,130,126,141])]
noncomputable def s9_G6x6 : List StP :=[([w463,w197,w1,w2,w30,w51],[0,1,2,5,3,7,15,11,62,6,32,4,39,13,22,84,10,25,141,126,133]),([w464,w45,w3,w1,w2,w51],[0,60,9,23,6,25,4,1,10,7,11,17,8,20,5,49,13,36,150,124,125]),([w104,w45,w3,w1,w2,w53],[0,3,5,6,4,1,24,9,11,7,14,17,28,39,29,49,48,25,120,150]),([w60,w3,w1,w52,w13,w30,w51],[0,1,31,11,4,5,23,57,2,3,7,51,14,29,25,6,141,132,126,142,147]),([w152,w3,w1,w2,w30,w58,w51],[0,3,5,11,4,29,25,21,2,39,49,9,23,57,156,131]),([w227,w3,w1,w2,w30,w51],[0,3,5,10,11,6,1,57,25,17,39,22,7,21,9,4,149,151,150,125]),([w161,w3,w1,w2,w30,w51],[0,1,3,5,11,6,21,57,22,39,23,14,25,17,24,7,9,78,149,130,126,119,150]),([w465,w3,w49,w2,w30,w51],[5,6,7,9,8,10,3,17,31,13,32,33,1,4,141,150,171]),([w427,w3,w1,w85,w30,w51],[0,3,4,9,1,64,11,5,68,34,8,10,6,29,18,2,150,151,149]),([w243,w3,w1,w2,w30,w51],[3,4,5,9,1,13,25,10,34,17,11,29,7,21,6,149,124,151]),([w45,w246,w1,w2,w30,w51],[0,3,4,5,9,11,1,25,34,17,10,29,8,7,21,36,149,124,151]),([w45,w3,w1,w47,w2,w53,w51],[0,3,4,1,7,5,11,29,49,68,48,53,25,20,6,131,149]),([w45,w3,w1,w47,w2,w30,w51],[0,3,4,5,11,1,23,29,7,21,36,9,25,6,131,130,149,153]),([w45,w3,w1,w32,w2,w53,w51],[0,3,4,1,7,5,11,29,25,49,68,48,18,9,61,23,53,20,131,149]),([w45,w3,w1,w148,w2,w30,w51],[0,3,4,5,9,11,1,23,35,21,10,25,20,124,149]),([w45,w3,w1,w2,w69,w51],[0,3,4,5,9,25,1,13,11,17,10,29,23,8,21,74,61,124,139,151]),([w45,w3,w73,w2,w30,w51],[0,1,3,5,9,11,6,25,17,32,10,39,29,8,7,21,36,96,149,151,125]),([w45,w3,w52,w2,w191,w30,w51],[0,3,4,1,69,2,5,11,17,46,7,36,23,10,81,130,120,150]),([w28,w3,w159,w1,w2,w53,w30],[0,1,5,6,31,11,10,3,13,23,7,26,22,75,57,125,136]),([w28,w1,w52,w13,w30,w51],[0,1,31,3,13,4,11,62,6,23,39,34,2,7,19,29,41,126,141,177]),([w212,w1,w32,w2,w30,w51],[33,2,3,4,15,75,5,7,10,29,20,45,18,23,126,131,133]),([w310,w3,w49,w2,w30,w51],[0,5,7,100,9,6,17,4,37,31,34,10,1,3,44,141,171,150,120]),([w409,w222,w1,w2,w30,w51],[0,1,15,29,34,2,11,3,7,25,39,84,42,13,22,139,125,126]),([w176,w1,w2,w13,w30,w51],[0,1,15,3,6,25,4,21,11,20,2,22,39,84,34,5,7,41,126,130,125,139]),([w3,w1,w466,w2,w30,w399,w51],[1,5,34,31,9,14,17,13,22,8,32,3,42,7,10,124,149]),([w3,w1,w414,w2,w30,w51],[3,5,6,10,11,57,25,39,21,2,22,1,150,159,149]),([w3,w1,w339,w74,w30,w51],[0,1,2,3,4,10,11,5,7,29,13,20,45,23,57,130,131,133,139,142,177]),([w3,w1,w32,w74,w30,w51],[1,2,3,4,5,10,11,7,29,13,20,45,27,23,130,131,154,126,133,177]),([w3,w1,w467,w2,w30,w51],[1,2,3,4,7,9,11,5,18,10,13,16,20,23,130,155,166]),([w3,w1,w2,w69,w30,w58,w51],[0,3,5,9,4,11,21,23,29,39,1,13,10,25,124,149]),([w3,w6,w2,w30,w51,w59],[3,5,7,8,31,4,1,10,98,29,37,2,107,9,50,108,149,124,150,119]),([w3,w468,w2,w30,w51,w59],[3,5,7,57,31,40,10,101,39,29,22,50,2,47,44,9,78,139,150,154]),([w3,w195,w2,w30,w229,w51],[0,3,5,10,14,29,57,21,96,6,2,50,25,1,7,49,4,149,159,150]),([w1,w61,w2,w13,w30,w51],[0,1,9,3,6,7,4,11,32,18,17,10,39,20,41,5,49,13,182,125,130,164])]
noncomputable def s9_G6x7 : List StP :=[([w442,w45,w3,w1,w2,w53,w51],[0,5,6,1,60,4,11,7,17,14,25,3,24,49,48,13,69,8,133]),([w442,w212,w1,w2,w30,w51],[0,1,2,5,15,6,7,25,22,11,4,10,3,13,133,126,125]),([w463,w45,w3,w1,w2,w53,w51],[0,5,6,1,7,11,17,13,14,25,3,24,49,48,69,62,8,32,133]),([w225,w3,w1,w52,w2,w30,w59],[0,3,78,7,4,5,11,2,1,45,24,48,9,10,57,6,131,135,154]),([w104,w60,w3,w1,w2,w30],[0,1,3,5,21,11,4,9,24,23,14,10,29,17,82,22,39,88,7,57,156,130]),([w86,w3,w1,w2,w30,w51],[0,1,3,5,11,31,6,4,57,22,23,14,25,17,24,7,9,132,130,120,149]),([w60,w3,w1,w11,w2,w30,w51],[0,5,11,57,1,3,14,22,23,29,17,44,24,7,9,39,25,125,119,149]),([w60,w3,w1,w47,w2,w30,w51],[0,1,3,4,2,5,11,23,21,22,46,130,133,131]),([w60,w3,w1,w32,w2,w30,w51],[0,1,3,11,4,2,5,21,22,46,7,9,23,57,130,132,142]),([w60,w3,w1,w2,w272,w30,w51],[0,1,5,11,31,57,4,23,3,35,46,82,7,9,14,29,25,93,141,125,132]),([w469,w3,w1,w2,w30,w200,w51],[0,3,7,10,11,8,39,29,31,2,5,17,4,133,131]),([w425,w3,w1,w2,w53,w58,w51],[0,3,4,49,2,11,29,18,25,5,17,24,7,27,28,52,57,133,122,131]),([w470,w84,w1,w2,w30,w51],[0,5,6,9,1,3,85,25,10,97,39,11,4,17,22,13,149,125,151]),([w427,w28,w3,w1,w2,w30,w51],[9,1,5,10,21,34,3,13,23,35,82,7,26,22,28,6,2,151,125]),([w45,w3,w1,w52,w13,w30,w51],[0,11,4,1,25,5,6,34,3,17,7,21,19,36,23,29,62,41,147,151,126,141]),([w45,w3,w1,w2,w30,w471,w51],[3,4,5,6,11,1,25,7,21,36,9,8,133,130,120,150]),([w28,w3,w1,w2,w53,w57],[0,1,2,5,6,3,9,10,48,13,39,14,23,82,7,22,136,133,178,141]),([w162,w3,w1,w2,w53,w51],[1,2,3,5,7,6,11,57,28,39,14,22,23,8,82,48,54,130,136,119]),([w131,w1,w2,w30,w51],[0,1,3,4,42,54,5,9,6,2,11,17,23,10,119,133,150,125]),([w42,w84,w1,w2,w30,w51],[0,1,5,6,9,3,85,25,10,4,17,11,39,13,22,151,125,179]),([w3,w204,w1,w2,w30,w51],[1,3,5,6,9,31,14,32,25,17,37,11,39,7,126,125,130,120]),([w3,w1,w32,w13,w30,w51,w147],[0,1,31,7,4,5,9,29,20,6,13,3,10,11,51,101,41,130,141]),([w3,w1,w32,w13,w30,w51,w57],[0,1,31,4,5,9,29,20,6,3,7,48,23,10,11,51,53,101,41,135,126]),([w3,w1,w472,w2,w30,w51],[1,2,3,4,7,9,11,29,18,10,13,16,20,5,130,126,131]),([w3,w1,w336,w52,w30,w58,w51],[3,4,5,11,29,21,25,2,39,1,46,7,49,9,23,156,119]),([w3,w1,w52,w2,w30,w233,w51],[1,2,3,4,5,11,23,57,46,7,9,6,130,142]),([w3,w1,w74,w2,w30,w473,w51],[1,2,3,4,10,11,57,7,23,130,124,142]),([w3,w1,w2,w69,w53,w30,w51],[0,1,2,3,4,5,23,11,46,7,13,9,132,130,120]),([w3,w1,w2,w141,w30,w130,w51],[1,2,3,4,5,6,57,7,9,130,132,147]),([w222,w1,w32,w2,w30,w51],[1,2,3,4,15,11,7,29,13,84,16,20,74,18,6,130,126,131])]
noncomputable def s9_G6x8 : List StP :=[([w224,w3,w49,w2,w30],[0,1,3,7,17,28,4,9,19,29,10,21,69,5,120,171,130,133,149]),([w104,w45,w281,w3,w1,w2,w51],[5,6,1,24,9,17,7,13,25,3,49,39,59,14,29,8,20,146]),([w60,w226,w3,w1,w2,w30],[0,3,5,4,10,24,1,11,21,57,23,29,14,22,17,37,7,9,78,142,130,156]),([w22,w3,w2,w191,w30,w51],[1,3,7,57,10,4,11,2,5,31,34,39,35,50,81,120,150,124]),([w405,w3,w2,w53,w30,w59],[3,5,6,4,1,7,17,28,10,31,21,37,2,24,38,50,120,130,141,122]),([w45,w3,w2,w53,w30,w59],[0,3,5,6,1,4,31,10,17,37,2,24,7,36,9,50,133,150,122]),([w26,w3,w1,w32,w30,w51,w57],[0,1,2,3,5,32,9,29,6,20,7,48,72,11,51,53,4,133,135]),([w3,w1,w255,w52,w2,w30,w51],[0,3,4,7,25,17,5,11,1,47,46,9,16,134,130,149]),([w3,w1,w2,w474,w30,w51],[1,2,3,4,5,7,8,34,11,14,29,9,149,130])]
noncomputable def s9_G6x9 : List StP :=[([w113,w3,w1,w2,w53,w30],[0,3,4,5,6,31,7,11,9,28,14,2,48,38,10,55,133,120,122]),([w112,w3,w1,w2,w30,w198,w51],[1,3,31,32,5,18,11,16,25,35,7,27,9,23,4,131,130]),([w197,w3,w1,w2,w53,w30,w59],[0,5,31,3,6,7,11,37,14,1,42,82,48,9,10,84,50,39,32,130,139]),([w28,w3,w159,w54,w2,w30,w51],[5,1,2,6,3,13,39,57,23,7,26,22,10,50,125,149]),([w28,w3,w1,w2,w53,w30,w59],[0,5,31,3,11,6,10,13,37,23,14,1,82,7,26,22,9,50,39,136,150]),([w83,w3,w1,w2,w30,w51],[0,3,5,6,21,10,11,57,25,39,2,22,1,159,136]),([w234,w475,w1,w2,w30,w58,w51],[5,9,21,75,39,25,29,3,8,31,6,17,7,49,10,12,125,133]),([w476,w3,w1,w2,w30,w58,w51],[3,5,9,39,29,25,21,58,8,31,1,7,49,23,10,41,126,139]),([w281,w3,w49,w2,w30,w51],[0,1,2,5,6,7,9,28,10,39,69,3,141,122,171,120,149]),([w3,w1,w2,w13,w30,w198,w51],[1,7,8,31,11,6,4,14,3,47,5,9,41,130,133,141])]
noncomputable def s9_G6x10 : List StP :=[([w104,w45,w12,w3,w1,w2,w51],[1,24,3,5,9,25,7,28,40,8,29,17,49,11,57,6,41,4,124]),([w104,w3,w1,w2,w64,w30,w51],[0,1,39,29,34,31,4,9,7,13,24,10,20,141,135]),([w26,w3,w1,w2,w53,w58,w51],[0,49,11,3,6,2,7,14,25,18,8,39,1,5,24,30,48,57,4]),([w26,w3,w1,w2,w30,w200,w51],[7,10,11,25,3,31,6,39,2,1,42,5,30,4,119,130]),([w28,w3,w1,w2,w30,w198,w51],[1,2,5,6,11,3,13,12,8,23,7,26,22,9,136,130])]
noncomputable def s9_G6x11 : List StP :=[([w68,w3,w1,w241,w2,w30,w51],[0,3,7,11,4,18,14,17,6,34,1,5,48,133,120]),([w347,w3,w1,w52,w2,w30,w51],[0,3,4,21,7,2,5,11,23,1,46,48,36,9,57,16,130,120,133]),([w104,w119,w3,w49,w2,w30,w51],[0,5,6,7,9,10,4,1,29,33,3,17,24,26,69,120,133,137]),([w104,w3,w1,w52,w13,w30],[0,1,7,11,19,4,21,5,13,10,23,2,3,24,48,29,89,141,135,147]),([w21,w3,w49,w2,w30,w51],[0,1,2,7,9,8,5,4,10,13,29,23,3,30,6,141,171,150,120]),([w217,w3,w1,w2,w53,w30,w59],[0,3,31,5,32,7,11,2,10,14,4,1,45,24,48,87,9,50,6,131]),([w112,w226,w3,w1,w2,w53,w30],[0,3,4,1,11,10,5,21,22,18,29,24,7,38,27,23,31,142,130]),([w112,w3,w1,w2,w53,w30,w59],[0,3,31,5,11,32,10,18,2,14,4,1,24,7,27,9,23,50,133,122,131]),([w100,w3,w1,w118,w2,w30,w51],[0,3,5,7,4,9,29,20,10,39,31,1,45,130,131]),([w26,w3,w1,w2,w53,w30,w57],[0,1,2,3,6,32,48,9,11,14,10,5,30,7,57,4,178]),([w26,w3,w1,w2,w287,w30,w51],[1,2,10,11,7,3,18,22,6,5,30,57,4,119,130]),([w364,w3,w1,w2,w30,w198,w51],[1,2,5,6,13,25,11,39,3,9,14,133,130]),([w12,w3,w49,w2,w30,w51],[0,1,7,100,9,2,10,5,3,40,32,29,23,6,41,4,130,141,150,171]),([w292,w3,w49,w2,w30,w51],[0,1,5,6,7,100,2,3,10,22,43,9,39,130,120,150,125,141]),([w3,w1,w49,w2,w391,w30,w51],[0,3,4,7,25,9,29,10,16,1,5,46,131,149,119,130]),([w3,w1,w2,w230,w30,w58,w51],[0,5,9,39,11,4,21,29,25,10,1,49,13,23,124,149]),([w3,w1,w2,w13,w53,w30,w59],[0,7,31,10,11,28,14,2,4,6,1,3,5,24,48,9,84,50,41,133]),([w3,w49,w2,w391,w30,w51],[0,1,2,3,4,7,100,9,29,10,5,105,130,171,120,122])]
noncomputable def s9_G6x12 : List StP :=[([w90,w3,w49,w2,w30],[0,1,3,5,21,6,22,9,24,56,10,4,23,17,7,120,150,122]),([w104,w3,w1,w52,w2,w233],[0,1,3,11,25,4,2,5,7,9,28,10,23,39,24,19,130,156,141,148]),([w104,w3,w1,w2,w13,w53,w30],[0,1,31,6,4,11,7,28,9,14,3,47,5,24,48,10,41,141,119,133]),([w21,w28,w1,w2,w30,w51,w59],[0,5,13,62,4,3,10,31,39,29,1,7,22,9,23,84,50,6,169]),([w477,w3,w2,w191,w30,w51],[3,7,57,4,1,5,10,11,31,34,2,17,39,50,81,149,120,141,150]),([w226,w26,w3,w1,w52,w30],[0,7,87,1,11,3,5,57,17,10,25,6,39,21,22,23,78,4,130,144,124]),([w26,w3,w1,w52,w30,w58,w51],[0,3,5,11,6,21,25,39,2,8,1,46,7,49,19,73,4,130,144,119]),([w114,w3,w1,w2,w53,w30,w59],[0,5,6,31,3,7,11,10,14,1,42,24,48,67,37,39,78,32,136,150]),([w42,w3,w1,w2,w53,w30,w59],[0,5,6,31,11,3,10,7,37,14,1,42,24,48,13,22,9,50,39,120,150]),([w3,w93,w49,w2,w30,w51],[0,3,7,100,9,4,10,6,1,31,47,5,17,130,150,171,120]),([w3,w1,w32,w2,w198,w58,w51],[0,3,4,5,49,2,11,7,16,25,1,48,26,18,9,23,29,20,124,131]),([w3,w1,w2,w478,w30,w51],[3,5,17,7,9,4,11,28,29,2,10,39,34,40,20,1,150,131,135]),([w3,w210,w49,w2,w30,w51],[3,5,7,100,6,4,1,9,17,39,29,21,10,50,31,130,149]),([w3,w237,w195,w2,w30,w51],[3,5,7,57,6,1,96,14,17,21,29,10,78,31,130,149])]
noncomputable def s9_G6x13 : List StP :=[([w226,w3,w1,w32,w13,w30,w51],[7,4,1,10,5,6,29,20,34,21,13,3,38,18,9,23,84,31,41,130,141]),([w3,w159,w54,w2,w30,w51],[0,3,5,7,57,6,1,2,10,39,22,50,130,125,141,149]),([w3,w1,w2,w30,w235,w51],[0,3,17,7,23,10,58,31,4,6,20,28,40,5,133,134,119,125,130]),([w3,w1,w2,w30,w479,w51],[1,2,3,4,5,6,7,8,14,58,9,130,133])]
noncomputable def s9_G6x14 : List StP :=[([w234,w3,w1,w2,w135,w30,w51],[5,7,25,29,3,9,2,11,1,42,15,10,37,39,34,168,139]),([w269,w3,w1,w2,w30,w58,w51],[0,3,5,9,11,39,29,25,21,8,31,6,49,20,125]),([w3,w1,w297,w52,w2,w30,w51],[0,3,4,7,25,5,11,1,46,9,16,134,130,149]),([w3,w1,w49,w2,w53,w30],[0,3,4,5,6,7,9,10,11,28,14,1,24,48,150,120,122]),([w3,w1,w480,w2,w30,w51,w59],[0,3,7,8,4,5,10,31,2,1,9,23,50,29,126,130,119,120]),([w3,w297,w52,w2,w30,w51],[0,1,2,3,4,7,100,5,11,23,46,9,81,141,130,150,134,156]),([w3,w49,w52,w2,w30,w51],[0,1,2,3,4,7,100,5,23,105,9,29,141,120,150,130]),([w3,w49,w2,w53,w30],[0,1,2,3,4,5,6,7,9,28,10,24,130,122,141,150,120,133])]
noncomputable def s9_G6x15 : List StP :=[([w90,w104,w3,w1,w2,w13,w30],[0,1,21,6,4,11,24,9,55,14,3,47,5,82,7,10,57,41,133]),([w21,w45,w3,w2,w30,w51,w59],[0,1,10,69,31,17,5,4,3,30,7,36,9,23,84,50,29,62,64,6,133,141,149,169]),([w144,w3,w1,w52,w2,w30,w51],[0,3,4,57,1,5,11,25,35,46,21,9,23,16,148,150,124]),([w226,w3,w1,w52,w2,w30,w233],[3,4,1,11,5,21,23,10,57,35,7,87,70,71,25,78,161,130,142]),([w226,w3,w1,w2,w30,w127],[3,4,5,6,7,10,1,14,20,21,28,17,37,58,38,31,150,130,120]),([w360,w1,w255,w2,w30,w51],[3,4,5,6,7,9,25,10,17,11,13,1,150,151,133,130]),([w3,w1,w47,w2,w53,w30,w59],[0,3,4,31,5,7,11,2,14,1,45,48,65,10,78,20,6,130,133,142]),([w3,w1,w32,w2,w53,w30,w59],[0,3,4,31,11,5,10,7,2,14,1,45,48,18,9,23,50,20,133,131]),([w3,w1,w2,w30,w127,w59],[0,3,5,7,6,4,10,31,14,20,28,58,37,2,1,9,50,150,133,130,131,134]),([w3,w11,w2,w53,w30,w59],[0,5,1,3,31,7,6,14,28,10,96,29,50,2,109,24,48,9,78,150,120,130])]
noncomputable def s9_G6x16 : List StP :=[([w481,w3,w73,w2,w30,w51],[0,3,5,7,66,6,39,31,11,14,29,22,2,1,38,9,139,149,170,150,146,128]),([w224,w186,w1,w2,w30,w51],[0,1,3,7,62,4,2,11,6,17,28,34,19,9,23,133,126,173]),([w300,w3,w1,w2,w244,w30,w51],[0,1,3,5,6,4,2,11,7,48,9,57,153,125,120]),([w90,w3,w1,w2,w244,w30,w51],[0,1,3,5,6,4,2,11,21,7,9,57,55,20,132,120,125,130]),([w44,w45,w3,w1,w210,w2,w51],[0,3,1,23,9,25,6,39,7,63,5,17,85,49,18,10,62,55,20,150,124]),([w68,w217,w3,w1,w30,w51],[0,1,3,31,5,7,19,32,14,63,29,6,18,17,23,39,34,87,20,130,126,133,141]),([w68,w112,w3,w1,w30,w51],[0,1,3,11,31,5,18,63,32,6,29,14,17,39,34,7,23,133,153,126]),([w68,w359,w3,w1,w30,w51],[1,3,7,31,5,19,32,14,6,28,20,17,87,23,39,34,11,29,130,134,126,133,141]),([w104,w3,w1,w2,w96,w30],[0,1,3,5,19,4,2,11,18,9,14,10,28,39,29,24,120,130,133]),([w107,w3,w1,w2,w53,w30],[0,1,3,5,6,4,2,11,48,14,21,22,23,24,7,9,133,120]),([w112,w45,w3,w98,w1,w30,w51],[0,3,9,1,14,6,4,5,25,35,21,22,27,61,23,10,63,149,119,158]),([w359,w45,w3,w98,w1,w30,w51],[0,3,19,1,14,25,6,4,5,35,7,21,36,23,10,11,39,29,149,119]),([w328,w45,w3,w1,w32,w2,w51],[0,9,5,25,3,10,1,13,17,11,7,26,74,61,23,94,4,151,131,162,168,186]),([w405,w3,w2,w30,w200,w51],[3,5,6,1,4,7,8,10,11,17,31,21,39,29,2,50,66,120,141]),([w45,w175,w3,w2,w30,w58,w51],[5,9,11,4,6,1,17,25,8,34,3,49,21,36,10,96,125]),([w45,w3,w1,w32,w85,w51],[0,3,4,9,1,11,25,6,5,68,17,10,29,74,7,23,2,124,188,150,151,158]),([w45,w3,w1,w2,w53,w482,w51],[5,6,1,7,11,17,13,14,8,3,82,49,48,59,100,25,32,133]),([w45,w3,w1,w2,w53,w399,w51],[5,6,1,42,4,11,13,17,14,8,3,82,7,21,100,25,133]),([w45,w3,w2,w53,w200,w51],[0,3,5,7,2,4,1,6,11,17,25,14,13,39,29,8,24,69,120,133,149]),([w45,w3,w2,w53,w58,w51],[0,3,5,6,4,49,11,1,2,17,25,14,39,29,8,24,7,69,149,133,120]),([w45,w3,w2,w30,w200,w51],[0,1,3,5,10,6,4,11,31,25,17,39,29,8,2,7,36,50,120,150]),([w226,w3,w2,w53,w30,w200],[3,5,11,2,6,1,4,7,17,10,28,21,37,39,29,24,38,120,130]),([w197,w3,w1,w2,w53,w30,w57],[0,1,2,5,6,3,22,7,15,9,10,57,32,139]),([w483,w3,w1,w2,w96,w30,w51],[0,1,2,5,11,6,3,18,13,22,76,9,75,153,125,139,136]),([w484,w3,w1,w2,w287,w30,w51],[1,2,5,10,11,23,3,7,85,22,57,6,133,139]),([w28,w3,w1,w466,w2,w30,w51],[1,5,31,34,9,3,13,39,8,23,35,7,26,22,10,130,149]),([w28,w3,w1,w2,w53,w30,w51],[1,2,5,6,3,11,13,23,7,26,22,9,75,57,133,130,122]),([w28,w3,w1,w2,w53,w30,w485],[1,2,5,6,3,13,10,23,11,48,26,9,75,57,32,125,130,122]),([w28,w3,w1,w2,w96,w30,w51],[0,1,2,5,11,6,3,28,13,22,18,9,75,104,136,153,125]),([w28,w3,w1,w2,w287,w30,w51],[1,2,5,10,11,23,3,7,26,13,22,57,6,133,119,125]),([w28,w3,w1,w2,w30,w127,w51],[1,2,5,6,14,3,13,39,23,7,26,22,9,57,132,130,133,122]),([w162,w3,w1,w2,w53,w30,w51],[1,2,3,5,6,22,11,23,7,10,75,57,130,133,136]),([w486,w3,w1,w2,w30,w200,w51],[5,7,10,11,25,29,39,31,1,3,85,6,149,146]),([w364,w3,w1,w2,w53,w58,w51],[0,5,6,49,11,39,25,13,8,31,1,3,24,7,26,28,14,57,149,136]),([w281,w3,w1,w49,w2,w30,w51],[0,5,6,7,9,10,39,25,13,12,1,3,141,136,149]),([w3,w84,w2,w30,w58,w51],[0,5,9,14,6,1,25,17,21,4,66,2,11,29,3,13,125,179,168,137]),([w3,w1,w487,w2,w53,w30,w51],[1,2,3,5,34,32,11,7,13,9,57,150,125]),([w3,w1,w125,w2,w386,w30,w51],[1,7,9,28,2,11,29,4,21,3,10,6,130,135]),([w3,w1,w421,w2,w30,w51],[1,2,3,4,7,8,5,11,14,29,23,9,16,141,131,130,132]),([w3,w1,w2,w71,w30,w51],[0,1,2,3,4,5,6,7,11,28,14,20,9,57,130,125,132,149]),([w3,w1,w2,w488,w30,w51],[1,2,3,4,5,6,9,11,7,18,37,14,20,13,141,125,126]),([w3,w1,w2,w245,w30,w51],[3,5,7,8,9,6,39,2,11,10,29,4,1,149,124,125]),([w3,w49,w2,w17,w30,w51],[0,3,17,7,100,9,4,5,34,10,39,2,40,1,47,29,149,171,150,120,122]),([w3,w49,w2,w489,w30,w51],[0,3,7,100,9,4,5,17,34,10,2,40,1,47,6,149,171,150,120]),([w291,w1,w2,w30,w51],[1,2,3,4,5,6,7,62,9,10,11,125,126,133])]
noncomputable def s9_G6x17 : List StP :=[([w44,w45,w3,w1,w52,w2,w51],[0,3,4,1,7,25,11,17,23,5,49,48,18,9,65,63,62,150,124,131]),([w44,w45,w3,w2,w51,w59],[0,3,1,10,7,23,17,6,69,4,2,8,13,37,5,18,9,133,150,131]),([w104,w45,w3,w1,w2,w391,w51],[0,3,4,1,24,7,17,18,25,9,29,5,49,39,63,14,57,131,124]),([w70,w21,w3,w1,w2,w30,w51],[0,21,9,7,5,4,13,23,10,29,1,3,30,36,11,57,55,6,139,120,150,125,141]),([w70,w12,w3,w1,w2,w30,w51],[21,9,7,3,5,28,10,22,23,29,1,36,11,39,57,55,6,41,4,130,126,145,150]),([w60,w3,w1,w2,w30,w399,w51],[1,5,11,31,23,22,14,17,4,57,3,82,13,9,25,94,153]),([w328,w3,w1,w2,w53,w30,w51],[5,6,1,3,32,11,13,17,7,21,9,57,4,136,130,149,150,153]),([w432,w3,w1,w2,w53,w30,w51],[3,4,5,6,21,7,11,31,13,1,48,9,57,150,124,149]),([w45,w28,w3,w1,w32,w2,w51],[0,9,1,13,3,5,8,10,17,11,42,45,7,21,26,74,23,99,25,62,124,162]),([w45,w3,w98,w1,w32,w51],[0,3,9,25,10,6,4,5,1,7,17,29,11,13,20,49,68,124,158,162]),([w45,w3,w253,w1,w2,w30,w51],[0,9,6,4,10,25,34,1,11,3,17,7,21,36,62,41,125,133,151]),([w45,w3,w1,w2,w69,w30,w51],[0,3,4,5,9,11,1,23,35,21,13,36,10,25,124,149]),([w45,w186,w1,w2,w30,w51],[0,3,4,9,23,6,10,62,1,11,17,7,21,36,150,125,130,119,133]),([w174,w3,w1,w2,w53,w30,w51],[3,4,5,6,17,13,11,14,1,7,9,57,133,137]),([w26,w3,w1,w32,w30,w51,w59],[0,3,5,7,6,10,31,20,37,2,1,42,45,18,9,72,50,39,4,154,126,130]),([w197,w3,w1,w2,w53,w58,w51],[0,5,49,3,2,39,6,7,1,82,48,27,11,57,25,62,8,32,146]),([w197,w3,w1,w2,w30,w200,w51],[0,5,3,7,8,37,11,39,29,31,1,10,25,6,32,130,146]),([w28,w3,w1,w2,w53,w58,w51],[0,5,3,21,11,8,39,29,23,31,6,1,42,82,7,49,13,57,25,62,149,122]),([w28,w3,w1,w2,w30,w200,w51],[5,10,11,31,3,13,8,39,29,23,1,7,26,22,6,136,149,146]),([w162,w3,w1,w2,w30,w58,w51],[3,5,10,11,21,22,23,39,29,1,57,25,66,8,6,146,149]),([w486,w3,w1,w2,w53,w30,w51],[1,2,5,6,39,7,11,3,85,48,9,14,57,133,130,139]),([w364,w3,w1,w2,w53,w30,w51],[1,2,5,6,39,13,11,3,7,26,9,14,57,133,130,122]),([w3,w1,w490,w2,w53,w30,w51],[3,5,6,31,32,7,11,39,1,48,9,57,130,146,149]),([w3,w1,w139,w2,w53,w30,w51],[3,5,6,21,32,13,11,39,31,1,7,9,57,136,130,149]),([w3,w1,w395,w2,w30,w51],[0,1,2,3,4,7,8,10,11,29,5,130,150,119,125,142]),([w3,w1,w2,w244,w58,w51],[0,3,5,9,6,4,49,11,25,7,2,10,39,29,8,20,1,13,124,125])]
noncomputable def s9_G6x18 : List StP :=[([w361,w3,w1,w2,w43,w30,w51],[0,1,5,6,31,7,57,11,14,4,3,28,9,125,153]),([w90,w3,w1,w2,w43,w30,w51],[0,1,5,6,21,11,57,14,20,4,3,82,7,9,31,132,125,141]),([w217,w3,w1,w2,w53,w30,w57],[0,1,3,31,32,5,23,35,7,19,9,57,6,4,131]),([w491,w3,w1,w2,w287,w30,w51],[0,1,3,10,11,31,22,5,35,7,68,23,57,4,133,131]),([w112,w3,w1,w2,w287,w30,w51],[0,1,3,10,11,31,22,5,35,7,27,18,23,57,4,133,119,130]),([w60,w3,w1,w2,w53,w30,w51],[1,3,5,31,32,23,11,29,7,57,4,130,133,142,156]),([w256,w3,w1,w32,w30,w51],[0,1,3,9,14,31,4,5,45,74,29,2,22,10,53,7,27,23,119,124,133,150]),([w328,w3,w2,w30,w58,w51],[5,9,3,11,6,1,25,17,21,96,2,10,39,29,66,49,13,4,150,168,149,119]),([w427,w3,w98,w1,w30,w51],[3,9,10,7,8,4,5,1,34,31,6,17,11,29,27,91,130,124,149,151]),([w427,w3,w1,w2,w43,w30,w51],[9,1,5,14,31,34,7,13,4,3,35,28,6,2,130,164]),([w427,w3,w2,w135,w30,w51],[3,9,11,4,1,5,7,8,31,34,2,17,10,39,29,66,91,130,124,168]),([w404,w3,w1,w2,w244,w30,w51],[3,4,5,6,9,11,1,31,25,2,124,149]),([w45,w3,w84,w1,w32,w2,w51],[9,1,5,14,25,17,8,13,4,3,7,85,74,61,23,10,11,162,168]),([w37,w3,w1,w2,w135,w30,w51],[9,3,5,7,8,10,29,39,11,2,1,23,25,34,4,130,155]),([w26,w3,w1,w2,w53,w30,w59],[0,7,31,3,6,10,11,14,18,37,2,1,42,5,24,30,48,9,50,39,4]),([w492,w3,w1,w2,w135,w30,w51],[5,7,9,25,29,10,39,2,11,1,3,85,34,149,159]),([w364,w11,w2,w30,w58,w51],[5,21,9,39,29,25,3,11,1,96,23,40,10,14,66,2,44,13,149,168,125]),([w234,w3,w1,w275,w2,w30,w51],[0,1,5,31,34,18,3,9,22,29,37,7,15,10,11,39,150,124]),([w212,w1,w2,w30,w493,w51],[0,33,2,5,15,6,75,22,25,4,10,20,3,7,60,133,126,125]),([w41,w3,w1,w2,w53,w30,w51],[0,1,2,3,5,32,23,11,46,7,28,9,57,41,132,130,120]),([w3,w1,w275,w2,w53,w30,w51],[1,3,5,31,34,32,11,35,7,18,9,57,150,124]),([w3,w1,w47,w2,w43,w30,w51],[1,2,5,7,11,28,14,4,17,3,48,9,23,57,6,130,139,141]),([w3,w1,w47,w2,w182,w30,w51],[0,3,4,5,7,11,29,2,39,1,45,48,10,25,34,130,131]),([w3,w1,w47,w2,w135,w30,w51],[0,3,4,5,7,11,29,2,39,1,45,48,18,9,25,34,130,131]),([w3,w1,w32,w2,w182,w30,w51],[0,3,10,11,4,2,5,7,29,39,1,45,18,23,131,130]),([w3,w1,w148,w2,w183,w30,w51],[0,3,5,9,4,11,21,23,29,20,39,1,10,25,124,149]),([w3,w1,w74,w30,w399,w51],[0,1,5,6,10,11,2,13,22,8,4,3,42,7,133,136,177,130]),([w3,w1,w2,w13,w53,w30,w57],[0,1,31,6,4,48,9,11,14,3,47,5,7,10,57,41,133,178]),([w3,w1,w2,w13,w287,w30,w51],[0,1,10,11,31,7,28,6,4,3,47,5,57,41,119,133,125]),([w3,w1,w2,w182,w30,w51],[3,5,7,8,10,11,4,29,2,39,34,1,149,131,119,125]),([w3,w1,w2,w183,w30,w51],[3,5,9,25,4,21,11,20,29,10,39,34,2,8,1,149,124,159]),([w3,w1,w108,w53,w30,w51],[0,1,31,3,102,5,6,7,11,28,14,48,9,57,130,125,132]),([w3,w11,w32,w2,w135,w30,w51],[0,9,14,1,3,2,5,7,29,13,44,45,23,39,25,130,159,120,168]),([w3,w11,w2,w135,w30,w51],[1,5,7,66,9,14,3,29,2,101,32,40,11,44,39,149,159,150]),([w1,w11,w2,w13,w53,w30,w51],[0,1,4,3,6,32,7,11,28,14,47,5,17,48,107,9,57,130,124])]
noncomputable def s9_G6x19 : List StP :=[([w104,w3,w1,w32,w13,w30,w51],[0,1,4,5,2,9,29,7,13,6,3,18,23,10,11,55,20,41,161,162,141]),([w21,w3,w1,w49,w2,w30,w51],[0,7,9,8,5,10,4,29,13,1,3,30,6,141,149,126,120]),([w217,w3,w1,w2,w53,w58,w51],[0,3,49,5,31,32,29,7,39,1,24,48,11,63,57,25,6,4,131]),([w217,w3,w1,w2,w30,w200,w51],[0,3,5,7,8,10,11,39,29,31,32,2,1,6,4,131]),([w112,w3,w1,w2,w53,w58,w51],[0,3,5,21,11,2,32,18,25,39,29,1,45,24,7,63,57,4,131,122]),([w112,w3,w1,w2,w30,w200,w51],[0,3,10,11,31,5,18,8,39,29,22,2,1,7,27,23,4,131,119]),([w60,w3,w1,w2,w30,w58,w51],[3,5,11,21,32,23,29,39,2,25,1,24,9,57,66,4,156,131]),([w243,w3,w1,w2,w69,w30,w51],[0,3,4,5,9,11,1,23,35,21,13,10,25,124,149]),([w405,w45,w3,w1,w32,w2,w51],[0,3,4,5,25,10,11,7,1,35,49,68,48,9,61,23,20,120,124]),([w45,w3,w1,w210,w2,w53,w30],[3,5,6,11,4,9,1,14,7,21,36,25,150,120,149]),([w45,w3,w1,w125,w2,w51],[0,3,4,24,11,7,1,17,28,29,25,9,16,8,20,5,49,131,122]),([w45,w3,w1,w2,w30,w127,w51],[3,4,5,6,14,1,25,7,21,36,9,133,150,130,120]),([w234,w1,w52,w13,w30,w51],[0,1,7,25,31,3,4,6,11,34,22,2,19,75,29,41,130,147,119]),([w41,w3,w1,w2,w30,w58,w51],[3,5,9,21,11,32,23,10,39,29,1,28,25,66,8,41,168,155]),([w12,w3,w1,w49,w2,w30,w51],[7,8,9,10,5,3,29,39,1,6,41,4,130,126,119,120,149]),([w94,w3,w1,w53,w30,w51],[0,1,3,5,6,31,32,7,11,28,14,17,39,48,9,57,130,125,141,172]),([w3,w20,w1,w2,w53,w30,w51],[1,5,6,31,4,7,11,13,3,48,9,14,57,130,133]),([w3,w84,w1,w2,w53,w30,w51],[0,1,5,6,4,13,11,17,14,3,7,85,9,57,137,125,133,151]),([w3,w1,w494,w2,w53,w30,w51],[3,4,5,31,34,7,11,29,1,48,9,57,130,131,149]),([w3,w1,w434,w2,w53,w30,w51],[3,4,5,21,34,18,11,29,31,1,7,9,57,142,130,149]),([w3,w1,w495,w2,w30,w51],[1,3,5,6,7,8,11,32,17,14,21,39,9,78,31,130,149,119]),([w3,w1,w47,w32,w30,w415,w51],[0,1,2,3,4,11,14,45,7,18,9,23,65,53,6,132]),([w3,w1,w47,w30,w496,w51],[0,1,2,3,4,5,7,65,11,53,29,6,13,23,34,9,57,141,133]),([w3,w1,w32,w2,w43,w58,w51],[9,5,49,14,2,7,13,4,29,1,3,28,63,25,94,8,162,168]),([w3,w1,w125,w2,w497,w30,w51],[3,7,9,4,11,18,17,29,16,39,2,1,5,130,120]),([w3,w1,w2,w13,w53,w58,w51],[0,49,11,7,25,28,2,14,4,6,1,3,5,24,48,57,62,41,133]),([w3,w1,w2,w13,w30,w200,w51],[0,7,8,10,11,31,6,4,2,1,3,5,41,119,133,125]),([w3,w1,w2,w461,w30,w51],[1,2,3,4,5,34,7,11,28,14,20,29,9,57,130,131,141,149]),([w3,w1,w2,w178,w30,w51],[1,2,3,4,5,10,11,34,7,28,29,20,57,150,131,119,125]),([w11,w2,w13,w30,w58,w51],[0,21,9,1,25,3,6,11,4,96,44,14,5,7,49,79,168,147,159])]
noncomputable def s9_G6x20 : List StP :=[([w224,w3,w1,w2,w30,w294],[1,3,7,8,4,2,11,52,14,34,17,18,5,9,130,133,125,150]),([w44,w45,w3,w1,w32,w51],[0,3,9,14,1,4,23,6,5,7,17,29,10,13,20,49,68,25,150,158,162]),([w104,w3,w1,w49,w52,w2,w30],[0,3,4,5,9,7,10,39,1,45,46,24,19,11,25,120,130,135,156]),([w104,w3,w195,w2,w30,w51],[0,1,3,5,2,6,7,10,79,29,28,22,50,24,14,57,150,130,141]),([w290,w3,w98,w1,w30,w51],[0,3,9,1,5,27,8,10,34,4,6,91,17,11,29,7,21,149,151,150]),([w359,w45,w3,w2,w30,w58,w51],[0,3,5,9,14,4,1,21,39,25,31,35,49,19,36,23,11,29,2,133,119]),([w498,w3,w1,w32,w2,w30,w51],[1,2,9,39,11,4,5,7,13,29,43,45,18,23,120]),([w45,w3,w84,w2,w30,w58,w51],[5,9,14,6,1,17,25,8,3,21,36,66,4,97,125]),([w45,w3,w1,w47,w2,w51],[0,3,4,1,7,5,11,25,29,28,17,14,20,8,24,49,63,69,131,134]),([w45,w3,w1,w148,w2,w51],[0,3,4,5,9,25,1,20,11,17,10,29,23,8,21,36,124,131,151]),([w45,w3,w1,w2,w244,w30,w51],[0,3,4,5,6,9,11,1,7,21,10,25,124,149]),([w45,w3,w2,w135,w30,w51],[1,3,5,9,11,4,25,2,34,17,10,39,29,8,7,36,91,149,124,130,150,168,129]),([w499,w3,w2,w30,w51,w59],[3,5,18,31,8,6,1,4,10,37,2,35,9,50,133,154,124]),([w226,w3,w52,w2,w191,w30],[0,3,7,57,11,2,4,1,5,17,10,21,23,37,39,87,70,120,141]),([w26,w1,w52,w272,w30,w51],[0,1,5,4,7,25,2,3,11,39,6,17,22,34,19,73,130,177]),([w28,w1,w2,w13,w53,w30,w51],[0,1,31,6,3,4,11,13,47,5,7,26,104,9,75,14,54,41,130,119,133]),([w283,w3,w1,w2,w53,w30],[0,1,2,3,5,11,6,7,9,14,28,39,22,37,29,82,48,15,130,132,150]),([w114,w3,w1,w2,w53,w58,w51],[0,5,6,49,3,39,31,7,1,24,48,27,11,59,25,8,20,32,136,149]),([w114,w3,w1,w2,w30,w200,w51],[5,6,3,7,10,11,39,25,29,31,1,42,37,8,32,136,149]),([w42,w3,w1,w2,w53,w58,w51],[0,5,6,3,49,11,39,25,7,31,1,24,48,13,60,27,59,8,20,120,149]),([w42,w3,w1,w2,w30,w200,w51],[5,10,11,6,31,3,7,39,25,37,29,1,42,13,22,136,119,149]),([w176,w3,w1,w2,w30,w58,w51],[3,5,9,6,14,21,22,39,31,29,1,25,8,20,90,125]),([w500,w3,w1,w2,w30,w200,w51],[5,7,8,10,11,6,31,37,39,29,3,17,149,136]),([w475,w3,w1,w2,w53,w58,w51],[0,5,6,49,11,39,25,7,8,31,3,17,24,85,48,13,27,14,20,149,120]),([w3,w253,w1,w2,w30,w51],[0,1,7,8,9,6,4,31,10,34,11,17,3,41,125,151,120,130]),([w3,w1,w210,w2,w53,w30],[1,3,5,11,6,4,7,9,14,21,28,17,39,29,48,50,25,120,130,141,122]),([w3,w1,w61,w2,w53,w30,w51],[1,3,5,6,32,11,7,17,49,21,48,13,9,20,150,146,141]),([w3,w1,w47,w2,w30,w399,w51],[1,2,5,11,22,23,14,4,17,13,3,42,7,9,57,6,132,156]),([w3,w1,w336,w52,w30,w51],[1,2,3,4,5,7,8,11,29,23,46,9,130,131,126,133,162]),([w3,w1,w2,w69,w58,w51],[0,3,5,9,4,21,11,25,29,13,10,2,23,39,8,1,7,49,124,139,159]),([w3,w1,w2,w216,w30,w58,w51],[0,9,39,29,34,11,4,21,25,2,7,49,10,124]),([w3,w1,w2,w141,w30,w58],[0,3,5,9,6,4,11,21,25,10,2,8,1,7,49,124,125,130,159]),([w3,w1,w2,w251,w30,w51],[3,5,13,25,9,4,29,21,11,10,39,34,2,1,150,159,149]),([w3,w1,w2,w30,w501,w51],[1,5,6,7,8,22,11,4,2,14,17,133,141]),([w3,w73,w2,w30,w58,w51],[3,5,9,11,39,29,25,21,6,2,107,10,66,1,7,49,149,159,150])]
noncomputable def s9_G6x21 : List StP :=[([w308,w3,w1,w2,w69,w30,w51],[0,1,3,5,4,2,23,11,21,46,13,9,57,153,139,126]),([w90,w3,w1,w2,w69,w30,w51],[0,1,3,5,4,2,23,11,21,46,13,9,57,56,139,153,126]),([w104,w45,w3,w1,w2,w85,w51],[0,3,4,1,24,25,17,9,6,5,7,68,18,11,39,57,2,134,124]),([w21,w226,w28,w1,w2,w30,w51],[5,13,1,10,54,21,29,4,3,39,7,38,22,9,23,84,31,6,130]),([w21,w28,w1,w2,w30,w51,w57],[0,1,2,5,3,23,9,39,10,54,13,22,11,29,25,6,133,141]),([w112,w3,w98,w1,w30,w51],[0,1,3,9,31,5,27,8,32,10,6,29,17,11,39,7,23,151,130,150,126]),([w60,w3,w1,w47,w2,w51],[0,1,3,4,7,2,5,11,28,14,29,57,25,21,20,22,23,24,51,130,132,141]),([w60,w3,w1,w32,w2,w51],[0,1,3,7,11,4,2,5,57,14,29,25,21,13,20,22,45,24,23,130,132]),([w152,w3,w1,w2,w30,w51],[0,3,4,5,21,11,57,29,2,25,14,23,7,9,88,142,153,125,156]),([w359,w3,w98,w1,w30,w51],[0,1,3,7,8,31,5,19,39,10,6,17,20,22,23,14,11,29,130,126,124,151]),([w226,w3,w1,w52,w13,w30],[0,7,57,1,11,87,21,4,5,6,10,23,25,3,29,78,141,124,147,119,177]),([w282,w1,w52,w13,w30,w51],[0,1,7,25,2,3,11,39,6,4,21,22,34,19,73,41,130,177,119,120]),([w28,w3,w1,w2,w135,w30,w51],[5,9,2,3,13,8,10,29,39,23,11,1,7,26,22,34,168,124,155]),([w234,w3,w1,w32,w2,w58,w51],[5,49,3,9,29,25,7,2,8,20,1,26,18,15,23,10,11,39,131,162]),([w114,w3,w1,w2,w53,w30,w57],[0,1,5,6,31,3,22,7,67,9,10,25,32,136,150]),([w502,w3,w1,w2,w287,w30,w51],[1,5,6,10,11,31,3,37,7,85,22,25,150,136]),([w42,w3,w1,w2,w287,w30,w51],[1,5,6,10,11,31,3,37,7,85,13,22,25,150,136,119]),([w176,w3,w1,w2,w53,w30,w51],[1,3,5,6,31,22,11,21,7,9,75,25,130,133,139]),([w475,w11,w2,w30,w58,w51],[5,9,14,21,25,29,39,3,44,6,96,79,11,66,2,1,7,4,150,159,149]),([w3,w1,w503,w2,w53,w30,w51],[3,4,5,6,1,7,11,14,17,48,13,9,25,133,120]),([w3,w1,w504,w2,w53,w30,w51],[3,4,5,6,1,7,11,13,14,17,48,10,25,133,120]),([w3,w1,w505,w2,w53,w30,w51],[3,5,6,7,11,39,32,29,1,48,10,25,149,146,150]),([w3,w1,w73,w2,w53,w30,w51],[3,5,6,7,11,39,32,29,1,48,13,9,25,150,146,149]),([w3,w1,w52,w2,w30,w127],[0,1,2,3,4,7,11,5,14,28,20,23,58,46,52,130,153,150,122]),([w3,w1,w2,w122,w30,w51],[0,1,2,3,4,5,7,11,28,14,29,23,48,9,57,6,141,124,130,139,149]),([w3,w1,w2,w141,w53,w30],[0,1,2,3,4,5,6,11,7,28,14,9,57,130,125,150,132,122]),([w3,w61,w2,w30,w58,w51],[0,3,5,9,11,6,96,1,17,49,21,2,10,39,29,90,7,25,125,150,146,168]),([w3,w505,w2,w53,w30,w51],[1,2,3,5,6,96,7,11,28,14,39,29,48,10,25,130,149,141,150,146]),([w3,w73,w2,w53,w30,w51],[1,2,3,5,6,96,7,11,14,18,39,29,48,9,25,141,149,153,150,146])]
noncomputable def s9_G6x22 : List StP :=[([w90,w3,w186,w1,w2,w30,w51],[0,1,23,6,21,11,57,20,14,3,82,7,9,31,133,153,125]),([w90,w186,w1,w2,w30,w51],[0,1,3,23,6,4,2,54,11,20,21,22,14,62,82,7,9,133,173,119,125,130]),([w225,w45,w3,w1,w52,w2,w51],[0,3,4,1,7,5,11,25,35,46,24,49,68,48,63,57,62,131,150,134]),([w104,w21,w45,w3,w1,w2,w51],[0,1,24,5,4,7,25,17,13,9,29,3,30,49,68,11,57,62,6,140,150]),([w100,w3,w1,w32,w13,w30,w51],[1,31,7,4,5,9,29,20,13,2,3,19,18,23,10,11,6,130,119,126,141]),([w100,w3,w1,w2,w53,w30],[0,1,3,5,11,31,4,7,9,14,28,29,10,17,23,39,24,48,19,130,131,141,150]),([w45,w37,w3,w1,w32,w2,w51],[0,9,1,7,3,10,5,8,17,11,85,49,68,63,25,62,4,99,119,124,162]),([w45,w3,w1,w47,w32,w2,w51],[0,3,4,1,7,11,5,29,49,68,48,18,9,61,23,25,131]),([w45,w3,w2,w13,w30,w58,w51],[0,9,11,4,6,1,21,25,2,17,3,5,49,36,10,62,41,133,125]),([w364,w3,w1,w336,w2,w30,w51],[1,2,13,25,9,39,11,10,29,3,5,159,162,130]),([w114,w1,w2,w30,w482,w51],[0,1,5,6,3,7,94,67,14,2,39,32,4,17,22,9,57,130,133]),([w42,w1,w2,w30,w482,w51],[1,5,6,9,3,7,94,14,32,2,39,4,17,37,11,13,22,141,125]),([w3,w1,w11,w2,w30,w127,w51],[0,5,7,6,14,1,3,32,20,13,58,17,44,9,39,150,130,120,133,153]),([w3,w1,w11,w2,w30,w236,w51],[5,7,6,11,1,3,32,20,13,29,17,44,9,4,138,130,149,150]),([w3,w1,w47,w2,w53,w30,w57],[0,1,2,3,4,5,23,7,9,65,20,6,133,142]),([w3,w1,w47,w2,w96,w30,w51],[0,1,2,3,4,11,5,18,46,7,27,23,6,130,131,142]),([w3,w1,w339,w2,w287,w30,w51],[1,2,3,4,10,11,5,7,68,23,20,133,142]),([w3,w1,w32,w2,w96,w30,w51],[0,1,2,3,4,11,5,46,7,18,9,6,133,131,119,130]),([w3,w1,w32,w2,w506,w30,w51],[1,2,3,4,9,11,5,45,7,13,18,23,126,130]),([w3,w1,w32,w2,w287,w30,w51],[1,2,3,4,10,11,5,7,68,18,23,20,133,119,130]),([w3,w1,w148,w2,w53,w30,w51],[1,2,3,4,5,23,11,46,7,9,20,130,133,131]),([w3,w1,w336,w2,w507,w30,w51],[1,7,8,9,2,14,29,21,4,3,11,6,130,159]),([w3,w1,w389,w2,w30,w51],[0,1,2,3,4,7,8,9,11,29,10,5,130,150,119,125]),([w3,w1,w201,w2,w30,w58,w51],[0,3,5,9,11,39,29,25,21,31,4,49,23,20,124]),([w3,w1,w2,w181,w30,w58],[0,3,5,9,4,11,21,29,25,10,39,2,23,8,1,7,49,124,156,159,130]),([w3,w1,w2,w124,w30,w58],[0,3,5,9,4,11,21,29,25,10,39,2,23,8,1,7,49,124,156,159,130]),([w3,w1,w2,w53,w453,w51],[1,2,3,4,5,6,7,48,58,20,28,9,57,133,130,149]),([w3,w1,w2,w30,w508,w51],[1,2,3,4,5,6,7,14,20,28,58,9,133,130,149]),([w3,w1,w2,w30,w207,w51],[0,1,2,3,4,5,6,7,11,20,28,14,9,133,130]),([w3,w1,w2,w30,w208,w51],[0,1,2,3,4,5,6,7,14,28,58,48,9,57,133,130,119]),([w3,w1,w2,w30,w127,w51],[1,2,3,4,5,6,7,14,20,28,58,9,133,130,134]),([w3,w1,w2,w30,w236,w51],[1,2,3,4,5,6,7,11,20,28,58,9,133,130,149]),([w3,w1,w2,w30,w509,w51],[1,5,6,13,22,11,2,18,14,4,8,17,3,133,137,126]),([w186,w1,w2,w30,w51],[1,2,3,4,7,62,9,23,6,10,11,126,125,122]),([w134,w1,w2,w30,w51],[0,1,2,3,4,7,62,15,6,11,84,34,126,125,133])]
noncomputable def s9_G6x23 : List StP :=[([w90,w28,w3,w1,w32,w2,w51],[0,1,2,13,11,3,20,5,57,14,82,21,26,74,22,9,23,54,53,55,132]),([w68,w3,w1,w47,w30,w51],[0,1,3,4,5,2,7,11,29,28,14,6,20,17,23,34,19,51,130,133,141,119]),([w68,w3,w1,w32,w30,w51],[0,1,3,5,11,4,2,7,6,29,14,20,17,13,34,45,19,18,130,133,126,141]),([w104,w3,w1,w125,w13,w30,w51],[0,1,4,7,9,28,31,29,6,3,47,5,24,10,11,20,41,141,135]),([w104,w3,w49,w2,w13,w30,w51],[0,1,7,9,28,31,6,4,3,47,5,24,10,69,41,141,171,120,124]),([w155,w45,w98,w1,w2,w30,w51],[0,9,3,4,1,11,25,17,10,6,5,7,21,36,151,125,130,182]),([w45,w3,w32,w2,w135,w30,w51],[3,9,11,4,1,2,5,17,45,7,36,23,25,130,129,150]),([w226,w3,w1,w47,w2,w30],[3,4,1,11,5,7,10,29,21,28,14,20,17,23,37,24,87,70,78,130,131,141,142]),([w28,w3,w1,w336,w2,w30,w51],[1,2,9,29,14,3,13,8,10,5,7,26,22,11,159,130,162]),([w34,w3,w1,w32,w30,w51],[0,1,3,5,9,2,7,23,11,32,29,10,17,13,39,20,45,27,41,119,130,125,122]),([w3,w159,w1,w54,w2,w30,w51],[3,5,7,8,6,39,10,1,37,125,130,135]),([w3,w93,w1,w49,w2,w30,w51],[0,3,7,8,9,10,4,6,1,5,149,148]),([w3,w1,w47,w2,w53,w58,w51],[0,3,4,49,2,5,7,29,1,48,26,11,53,25,20,6,133,142,156]),([w3,w1,w47,w2,w30,w200,w51],[0,3,4,5,7,11,29,31,39,2,1,45,48,10,25,20,6,130,131,124]),([w3,w1,w47,w2,w30,w58,w51],[0,3,4,5,11,21,29,2,23,39,1,7,49,9,25,6,156,142]),([w3,w1,w32,w2,w53,w58,w51],[0,3,4,5,49,2,11,7,29,25,1,48,26,18,9,23,53,20,133,131]),([w3,w1,w32,w2,w30,w200,w51],[0,3,10,11,4,31,5,7,29,39,2,1,45,18,23,20,131,124]),([w3,w1,w148,w2,w30,w58,w51],[0,3,5,9,4,11,21,23,29,31,39,1,25,20,90,124]),([w3,w1,w52,w13,w30,w58,w51],[0,11,4,5,6,21,25,2,1,3,7,49,19,23,29,62,41,141,126,147,159]),([w3,w1,w2,w124,w53,w30],[0,1,2,3,4,5,11,7,28,14,29,23,48,9,65,57,141,142,130,150]),([w3,w1,w2,w497,w30,w51],[3,5,7,8,9,4,29,17,11,10,39,34,2,40,1,149,131,119,125]),([w3,w1,w2,w30,w510,w51],[0,1,2,5,7,22,10,11,25,6,4,13,3,133,154,138]),([w3,w1,w2,w30,w278,w51],[0,3,5,7,8,10,58,6,4,31,2,1,29,133,119,125,130,149,134]),([w3,w1,w2,w30,w511,w51],[0,3,5,7,8,10,11,6,4,31,2,1,39,133,154,138]),([w3,w1,w2,w127,w58,w51],[0,3,5,39,6,7,49,14,25,2,20,28,58,8,4,1,24,133,134,131]),([w3,w11,w32,w2,w30,w58,w51],[0,9,14,3,21,5,29,1,107,2,44,45,7,49,23,39,25,155,168,150,159]),([w3,w11,w2,w53,w58,w51],[0,5,1,3,49,11,6,2,18,14,25,96,29,66,24,48,39,57,149,120,150]),([w3,w11,w2,w30,w200,w51],[0,1,5,7,66,10,11,31,3,29,6,96,14,40,2,44,39,149,155,120,150])]
noncomputable def s9_G6x24 : List StP :=[([w90,w3,w1,w2,w141,w30],[1,3,5,6,4,2,11,57,55,21,22,23,14,25,7,9,147,132,133,130,161]),([w44,w3,w1,w52,w2,w58,w51],[0,3,7,49,25,4,2,11,23,1,5,48,26,27,9,65,63,62,66,133,131]),([w45,w476,w3,w1,w2,w30,w51],[3,5,9,1,25,39,29,37,8,7,21,36,23,10,58,41,126,139,120,130,149]),([w45,w512,w3,w1,w2,w30,w51],[3,4,5,6,37,1,25,11,8,7,21,36,9,138,130,133]),([w45,w513,w3,w1,w2,w30,w51],[3,4,5,6,9,37,25,1,8,36,11,20,31,125,133]),([w514,w3,w1,w2,w30,w58,w51],[3,5,9,39,29,25,21,10,11,8,40,49,28,23,41,159,149]),([w269,w3,w1,w2,w30,w51],[0,3,5,21,9,25,6,39,11,2,8,20,29,22,37,14,139,125,119,130]),([w3,w1,w210,w2,w85,w30,w51],[0,1,3,18,4,9,6,25,17,39,5,7,68,10,50,2,149,130,120,171]),([w3,w1,w356,w2,w30,w51],[1,2,3,4,7,9,25,11,5,10,13,23,130,126,120,149]),([w3,w1,w2,w30,w471,w59],[3,5,7,25,4,6,10,31,11,58,13,37,2,1,9,50,133,154,150])]
noncomputable def s9_G6x25 : List StP :=[([w90,w283,w3,w1,w2,w30],[1,3,5,2,82,20,11,9,6,14,22,39,21,23,37,29,7,10,139,130,150,132]),([w177,w3,w1,w2,w30,w51],[0,1,2,5,7,9,39,11,4,29,13,10,18,23,12,141,124,149,130]),([w45,w234,w175,w1,w2,w30,w51],[5,15,1,11,25,4,6,3,8,17,7,21,36,10,37,39,29,34,149,125]),([w45,w3,w2,w85,w30,w51,w59],[0,3,4,1,10,69,17,6,2,5,36,18,9,50,31,64,134,171]),([w226,w3,w1,w343,w30,w51],[5,6,7,22,4,51,1,10,21,37,63,38,9,31,150,124,141])]
noncomputable def s9_G6x26 : List StP :=[([w90,w3,w1,w2,w124,w30],[1,3,5,4,2,11,57,55,23,14,21,22,29,25,7,9,142,132,130,161]),([w104,w45,w3,w49,w2,w51],[0,3,5,6,4,24,9,1,7,69,17,28,39,29,8,49,120,150]),([w21,w11,w2,w30,w51,w59],[0,7,57,1,10,5,31,3,44,29,32,13,23,4,9,39,78,6,139,169,119]),([w60,w234,w3,w1,w2,w30,w51],[0,1,5,31,57,3,11,29,22,23,25,82,7,9,75,39,14,132,139]),([w226,w3,w1,w338,w30,w51],[3,4,5,6,7,25,1,10,17,20,21,13,37,38,9,31,130,189]),([w26,w3,w1,w74,w30,w51],[0,1,2,7,10,11,6,25,3,32,13,39,34,5,30,4,130,154]),([w360,w1,w2,w30,w51,w59],[0,3,5,7,25,4,6,10,31,13,37,2,1,9,50,133,154,150]),([w3,w1,w47,w32,w2,w30,w59],[0,3,4,78,11,2,7,14,1,5,45,48,18,9,23,133,131]),([w3,w1,w47,w2,w124,w30],[0,1,2,3,4,5,7,11,28,14,29,23,48,9,57,141,124,130,131,132]),([w3,w1,w47,w2,w30,w59],[0,3,4,5,7,78,11,2,14,28,10,20,23,37,29,1,24,87,9,131,133,142,156]),([w3,w1,w52,w13,w30,w59],[0,7,8,78,4,5,87,11,2,10,23,6,1,3,19,29,177,147,154,124,139])]
noncomputable def s9_G6x27 : List StP :=[([w361,w100,w3,w1,w2,w30],[0,1,3,5,24,11,13,19,31,9,10,14,4,20,17,39,29,18,23,130,149]),([w90,w104,w26,w3,w1,w2,w30],[0,1,3,6,2,9,11,24,10,14,56,5,30,7,57,4,130]),([w90,w100,w3,w1,w2,w30],[0,1,3,5,24,11,21,9,20,4,14,23,10,29,31,17,82,22,39,7,131,130]),([w45,w26,w3,w1,w2,w53,w51],[0,1,7,11,25,17,14,18,8,3,6,5,24,30,85,49,48,69,4,124]),([w45,w1,w63,w2,w30,w51],[0,3,4,9,6,11,1,25,41,10,17,7,21,36,125,130,126,173,160]),([w26,w3,w1,w52,w30,w57],[0,1,2,3,5,48,19,10,11,25,22,23,39,57,7,14,4,144,161,130,132]),([w26,w3,w1,w211,w30,w51],[1,2,7,9,6,25,3,5,10,11,32,13,39,34,72,4,130,161]),([w83,w3,w1,w2,w30,w58,w51],[0,3,5,10,11,6,39,25,21,8,29,49,57,146,149]),([w3,w1,w153,w2,w30],[0,1,3,5,6,7,8,9,10,17,11,39,21,22,125,126,130,149]),([w3,w495,w73,w2,w30,w51],[3,5,7,66,6,1,96,11,17,14,21,39,29,9,78,31,141,149,165])]
noncomputable def s9_G6x28 : List StP :=[([w224,w100,w3,w1,w2,w30],[0,1,3,7,19,16,11,17,28,9,31,4,10,39,20,5,14,130,131,119]),([w226,w28,w3,w1,w2,w53,w30],[5,6,1,11,21,10,37,3,13,23,82,7,38,26,22,75,31,136,130]),([w34,w3,w1,w2,w30,w51,w59],[3,7,8,23,10,31,37,1,5,9,50,39,64,41,4,169,130,119,125,172]),([w3,w311,w1,w125,w2,w30,w51],[0,1,2,7,9,28,11,39,10,29,3,5,135,125,130]),([w3,w354,w125,w2,w30,w51],[0,1,2,3,4,7,9,11,28,29,10,20,5,130,131,122,125,141]),([w1,w63,w2,w30,w51],[0,1,3,4,7,25,9,6,31,11,17,10,41,126,125,130,173])]
noncomputable def s9_G6x29 : List StP :=[([w224,w104,w3,w311,w1,w2,w30],[0,1,7,17,28,19,9,10,29,11,3,43,5,49,39,58,57,141,119]),([w515,w3,w1,w2,w30,w51],[1,3,7,11,8,4,2,14,6,17,18,34,5,133,126,120,130,149]),([w209,w3,w1,w2,w30,w51],[0,1,2,7,11,6,32,28,14,4,20,34,3,5,9,133,153,125,149]),([w104,w115,w3,w49,w2,w30,w51],[0,3,4,7,9,6,17,39,2,1,35,5,24,27,69,120,130,124,133,171]),([w104,w3,w1,w52,w2,w191,w30],[0,3,5,7,11,4,2,10,39,1,45,46,24,48,87,9,50,120,124,156]),([w21,w1,w237,w2,w30,w51],[0,1,7,25,3,5,14,4,32,17,16,21,13,23,29,15,78,6,141,183,119,140]),([w60,w3,w1,w2,w30,w59],[0,3,5,24,10,11,78,4,23,14,2,57,22,37,29,1,7,88,142,124,131,156]),([w516,w3,w1,w52,w2,w30],[1,3,48,8,4,11,2,5,14,23,21,22,58,9,52,120,132,156]),([w405,w3,w1,w210,w2,w30],[3,5,6,10,11,4,1,7,8,17,9,21,39,29,50,55,130,120,141]),([w45,w12,w3,w2,w30,w51,w59],[0,1,10,69,31,3,5,40,37,100,17,7,36,9,23,50,29,64,6,41,4,169,130]),([w45,w3,w1,w210,w2,w53],[0,3,5,9,25,6,11,4,1,7,14,17,28,39,29,49,48,120,149]),([w45,w3,w1,w2,w141,w30],[0,3,4,5,6,9,10,25,1,11,17,8,7,21,36,124,125,130]),([w513,w3,w1,w2,w30,w51],[1,2,3,4,5,6,9,25,11,8,20,37,139,125,119,130]),([w3,w1,w52,w2,w126,w30,w51],[0,1,2,3,4,57,5,11,46,7,9,23,6,142,119]),([w3,w1,w343,w30,w51,w59],[0,5,7,63,22,6,4,10,31,37,2,1,9,50,133,154,124,126])]
noncomputable def s9_G6x30 : List StP :=[([w104,w26,w3,w1,w52,w30],[0,1,19,2,11,7,3,5,10,39,13,18,22,23,46,24,48,4,130,135,144]),([w157,w3,w1,w52,w2,w30,w51],[1,2,3,4,7,57,5,11,13,46,14,29,126,120]),([w60,w282,w3,w1,w2,w30,w51],[0,1,2,3,5,11,57,32,23,21,25,46,82,7,9,14,29,4,161]),([w425,w3,w1,w2,w30,w198,w51],[3,4,17,31,18,11,29,25,5,7,27,9,52,133,130]),([w498,w3,w1,w2,w30,w51],[1,2,5,7,9,39,11,4,29,13,10,18,23,12,20,141,131]),([w45,w26,w3,w1,w52,w30,w51],[0,3,5,11,6,1,25,34,17,8,46,7,21,19,36,75,73,4,151,126,130,144]),([w45,w3,w1,w2,w124,w30],[0,3,4,5,9,11,1,25,17,10,29,23,8,7,21,36,124,151,130,156,142]),([w26,w3,w1,w66,w30,w51],[1,2,7,11,6,25,3,23,14,32,13,39,34,30,4,130,132,144]),([w3,w1,w32,w13,w30,w51,w59],[0,7,4,5,6,10,31,20,13,29,1,3,18,9,23,84,50,101,41,119,126]),([w3,w1,w338,w30,w51,w59],[0,3,5,7,25,4,6,10,31,13,37,2,1,9,50,133,154,150]),([w3,w1,w52,w2,w517,w30,w51],[1,2,3,4,13,57,5,11,23,46,10,126,191]),([w3,w1,w52,w2,w30,w233,w59],[0,3,4,5,78,11,23,57,2,1,7,87,9,10,69,142,161,156]),([w3,w1,w52,w2,w30,w371,w51],[0,3,4,21,57,2,5,11,39,1,46,7,9,23,69,16,142,156]),([w186,w1,w32,w2,w30,w51],[0,1,2,3,4,9,11,7,10,13,20,74,104,23,130,119,125,150,122])]
noncomputable def s9_G6x31 : List StP :=[([w225,w3,w1,w52,w2,w58,w51],[0,3,7,49,4,2,28,25,11,1,5,46,24,48,63,62,66,131,133]),([w107,w3,w1,w2,w30],[0,1,3,5,24,9,21,6,48,4,10,11,17,82,22,23,120,133,122]),([w86,w3,w1,w2,w141,w30],[0,1,3,5,6,4,2,11,57,21,22,23,14,25,24,7,9,132,130,124,161]),([w60,w26,w3,w1,w52,w30,w51],[0,1,2,3,5,11,32,23,21,57,46,7,51,14,29,73,6,4,130,132,144]),([w60,w3,w1,w2,w124,w30],[0,1,3,5,4,2,11,57,23,14,21,22,29,25,24,7,9,132,142,130,156]),([w45,w3,w98,w2,w30,w51,w59],[0,3,1,10,69,4,17,31,6,5,7,36,9,78,91,2,134,130]),([w45,w3,w1,w153,w2,w30],[0,3,5,6,9,10,25,1,17,11,32,39,8,7,21,36,149,125,126,130,150]),([w45,w3,w1,w2,w202,w30],[0,3,4,5,9,11,1,25,34,17,10,29,8,7,21,36,149,124,151]),([w45,w3,w2,w53,w59],[0,3,5,7,2,4,1,6,17,24,82,13,9,120,133,149]),([w226,w360,w1,w2,w30,w51],[3,4,5,6,7,25,1,10,17,20,21,13,37,38,9,31,130,174]),([w226,w3,w1,w2,w13,w53,w30],[0,1,11,7,10,28,21,14,6,37,3,47,5,24,48,38,31,41,4,141,147]),([w226,w3,w1,w2,w30,w471],[3,4,5,6,7,10,1,11,25,17,20,21,13,37,58,38,31,130,138]),([w358,w3,w1,w74,w30,w51],[0,1,2,7,10,11,25,3,6,32,13,39,34,5,30,4,130,177,133]),([w310,w3,w1,w49,w2,w30,w51],[5,7,8,9,6,10,4,37,34,3,17,149,137]),([w3,w1,w52,w2,w30,w518,w51],[1,2,3,4,57,5,11,23,46,7,9,16,130,142,133]),([w3,w1,w2,w230,w30,w51],[0,1,2,5,13,25,9,39,11,4,29,10,23,159,120,124,130])]
noncomputable def s9_G6x32 : List StP :=[([w519,w3,w1,w2,w13,w30,w51],[0,1,7,8,9,31,6,4,3,47,5,10,11,57,41,119,141,120,125,171]),([w104,w45,w28,w3,w1,w2,w51],[5,1,3,82,13,39,29,9,23,10,6,42,7,21,26,61,11,57,25,8,136,149]),([w104,w3,w1,w2,w43,w30,w51],[0,1,5,6,31,4,7,9,13,29,3,82,10,11,57,125,119,120,130]),([w21,w3,w98,w1,w30,w51],[0,1,7,9,8,31,5,4,10,6,11,29,13,17,23,3,34,151,124,130,125]),([w112,w186,w1,w30,w51],[1,31,3,9,32,27,23,63,6,10,11,39,7,126,133,150,122,185]),([w45,w3,w98,w2,w30,w58,w51],[0,3,9,14,6,4,1,17,25,5,49,21,36,11,91,2,123]),([w45,w3,w1,w2,w30,w294,w51],[3,4,5,6,14,1,8,7,21,36,9,25,133,130,120,150]),([w226,w3,w1,w2,w124,w30],[3,4,5,7,10,57,1,29,21,17,23,37,25,70,9,78,130,142,124]),([w364,w292,w1,w2,w30,w58,w51],[5,6,10,14,39,3,21,25,29,8,33,49,26,9,12,149,146]),([w283,w3,w1,w2,w30,w58,w51],[0,3,5,9,39,29,25,21,31,6,1,42,7,49,10,8,146,130]),([w41,w3,w1,w2,w30,w51,w59],[0,3,5,28,10,31,8,32,23,37,29,1,7,9,50,39,41,169,119,120]),([w12,w3,w98,w1,w30,w51],[0,1,5,7,8,9,10,3,6,31,40,39,29,22,23,11,102,41,130,125,124,149]),([w3,w299,w1,w2,w30,w51],[0,3,5,7,8,21,10,6,37,39,2,23,1,22,125,136,119,130,133]),([w3,w311,w1,w49,w2,w30,w51],[5,6,7,8,9,10,39,12,1,3,141,125,120,149]),([w3,w1,w32,w13,w53,w30,w51],[1,31,4,5,6,11,7,13,3,48,18,9,23,52,14,20,101,41,153,126,133,141]),([w3,w1,w337,w53,w30,w51],[0,1,2,3,4,5,6,7,11,14,13,18,48,10,25,133,130]),([w3,w1,w338,w53,w30,w51],[0,1,2,3,4,5,6,7,11,14,13,18,48,9,25,133,130]),([w3,w1,w2,w69,w30,w51,w285],[0,1,2,3,4,5,23,13,9,11,29,57,139,130]),([w3,w1,w2,w69,w30,w51,w57],[0,1,2,3,4,5,23,9,13,11,29,57,139,141]),([w3,w237,w11,w2,w30,w59],[5,7,57,1,3,14,6,10,78,96,29,50,9,31,109,149,169,150]),([w11,w2,w13,w30,w51,w59],[0,7,57,31,1,10,3,6,4,96,44,5,107,9,78,169,147,119])]
noncomputable def s9_G6x33 : List StP :=[([w44,w45,w3,w1,w32,w2,w51],[0,3,9,4,1,11,17,7,14,49,10,124,150,151]),([w68,w226,w3,w1,w2,w30],[0,3,7,4,10,87,1,11,17,28,14,6,21,37,20,5,78,130,134,141]),([w104,w45,w3,w1,w125,w2,w51],[0,3,4,1,24,7,17,18,9,39,29,5,49,11,53,25,20,131,150]),([w104,w45,w3,w1,w2,w13,w51],[0,1,24,7,25,28,17,9,6,8,3,5,49,11,57,41,4,147,150]),([w70,w3,w1,w2,w13,w30,w51],[0,21,9,7,28,6,4,2,1,3,5,36,10,11,57,55,41,119,125,133,171]),([w100,w45,w3,w1,w32,w2,w51],[0,3,4,1,7,5,29,20,9,39,24,49,68,18,61,23,10,11,25,131]),([w100,w3,w1,w2,w30,w399,w51],[1,5,9,31,13,22,29,23,32,17,3,42,82,7,11,57,4,135,131,130]),([w328,w3,w2,w30,w51,w59],[0,5,1,10,3,13,69,31,6,17,96,2,50,7,9,78,4,149,169,150]),([w22,w176,w3,w1,w2,w30,w51],[0,3,9,11,1,5,21,34,22,25,35,17,7,15,37,29,139,124,125,130]),([w45,w3,w32,w2,w30,w51,w59],[0,3,4,1,10,31,5,2,17,45,7,36,9,23,50,29,69,131,130,133]),([w174,w3,w2,w30,w51,w59],[0,3,5,13,69,31,6,17,4,10,37,2,33,9,50,133,125]),([w3,w1,w49,w52,w2,w30],[0,3,4,7,8,5,9,10,11,23,1,19,105,120,154,130,171,124,156]),([w3,w1,w32,w13,w30,w58,w51],[0,9,4,5,14,21,29,2,1,3,45,7,49,23,63,6,41,155,162,133,159]),([w3,w1,w2,w141,w30,w58,w51],[0,3,5,6,4,21,25,2,1,7,49,9,130,119,133,147,125]),([w3,w49,w52,w2,w30],[0,1,2,3,4,7,100,5,9,10,23,19,141,130,120,171,156]),([w3,w11,w52,w2,w30,w58,w51],[0,1,25,3,21,2,5,11,96,44,46,108,7,49,9,23,39,29,150,159,120,125])]
noncomputable def s9_G6x34 : List StP :=[([w104,w112,w45,w3,w1,w2,w51],[0,3,1,5,24,18,39,29,22,9,4,45,7,21,36,27,11,69,57,131,124,149]),([w104,w3,w354,w2,w13,w30,w51],[0,1,7,9,28,31,6,4,3,47,5,24,10,11,57,41,141,180,120,125,171]),([w104,w3,w1,w2,w244,w30,w51],[0,1,3,5,6,4,2,9,39,29,7,13,11,55,20,120,124,130,161]),([w21,w3,w1,w2,w53,w30,w59],[0,7,31,5,4,10,11,14,13,1,3,45,24,30,48,9,84,50,29,6,120,133,150]),([w100,w3,w1,w2,w30,w58,w51],[0,3,5,9,39,29,21,31,4,23,25,1,24,7,49,11,131,130]),([w88,w3,w1,w32,w2,w30,w51],[0,3,4,9,31,2,7,5,20,45,18,70,11,29,131,133]),([w22,w186,w1,w2,w30,w51],[3,4,7,9,54,1,11,23,31,10,34,62,17,64,6,150,187]),([w45,w26,w3,w1,w32,w30,w51],[0,9,14,1,3,5,6,34,17,22,45,7,21,36,10,72,63,4,151,162]),([w45,w175,w3,w2,w30,w51,w59],[0,5,1,10,69,6,17,37,100,31,34,3,7,36,9,78,96,4,125,141]),([w45,w42,w3,w2,w30,w51,w59],[0,5,6,1,10,31,3,37,69,17,42,7,22,9,61,50,100,136,141]),([w226,w186,w1,w2,w30,w51],[3,4,7,23,6,54,1,10,21,17,37,62,38,9,31,130,150,125]),([w26,w3,w1,w125,w30,w51],[0,1,2,7,9,6,3,29,10,18,11,32,13,39,16,20,34,30,4,130,135]),([w28,w3,w1,w32,w2,w51,w57],[0,1,2,3,5,9,57,10,29,39,20,7,22,28,23,11,54,53,139]),([w12,w3,w1,w2,w53,w30,w59],[0,7,31,3,5,10,11,28,37,58,1,24,48,9,50,39,14,29,6,41,4,120,150]),([w34,w3,w1,w2,w30,w58,w51],[0,3,9,23,11,21,8,39,2,1,5,7,49,60,25,41,4,150,155,120,130]),([w3,w186,w1,w255,w2,w30,w51],[7,8,9,23,6,10,17,40,1,3,150,124,119,125]),([w3,w84,w2,w30,w51,w59],[0,5,13,69,6,1,10,17,31,4,50,2,3,9,137,169,179]),([w3,w1,w343,w53,w30,w51],[0,1,31,5,6,22,4,7,11,28,14,48,9,51,133,141]),([w3,w1,w344,w53,w30,w51],[0,1,31,5,6,32,7,11,13,4,14,48,19,51,133,141,119,126]),([w186,w1,w255,w2,w30,w51],[3,4,7,62,9,23,6,10,17,11,1,150,160,130,133])]
noncomputable def s9_G6x35 : List StP :=[([w104,w45,w3,w84,w1,w2,w51],[5,6,1,24,9,25,17,8,3,7,85,13,11,29,57,4,125,179]),([w115,w3,w1,w49,w2,w30,w51],[0,3,4,7,9,25,10,6,5,17,149,134]),([w477,w28,w3,w1,w2,w30,w51],[0,1,5,10,11,21,3,13,23,57,35,7,26,22,9,29,34,2,125,119,130]),([w45,w12,w3,w2,w30,w58,w51],[9,11,3,5,1,21,25,40,8,39,49,36,23,64,6,41,4,168]),([w45,w292,w3,w2,w30,w58,w51],[0,5,6,1,3,10,21,25,8,17,14,43,49,38,36,9,39,149,119]),([w226,w3,w1,w2,w141,w30],[0,3,4,5,6,7,10,57,1,21,17,37,25,70,9,78,130,147]),([w3,w1,w210,w2,w30,w399,w51],[1,5,34,9,17,13,22,8,32,3,42,7,10,50,31,137,130,133]),([w3,w1,w49,w32,w2,w30,w51],[0,3,4,9,5,7,10,29,1,45,18,23,55,20,131,149,119,130,122]),([w3,w1,w74,w2,w30,w399,w51],[0,1,10,11,2,13,22,57,4,3,42,5,7,130,124,120,125]),([w3,w1,w2,w181,w30,w58,w51],[0,3,5,4,29,25,21,2,39,1,7,49,9,23,142,130,131,156]),([w3,w1,w2,w124,w30,w58,w51],[0,3,5,4,29,25,21,2,39,1,7,49,9,23,142,130,131,156]),([w3,w49,w11,w2,w30,w51],[0,1,5,7,100,9,6,3,10,29,32,40,17,44,39,149,150,119,120,130,171]),([w3,w49,w78,w2,w30,w51],[0,5,7,100,9,6,1,3,10,32,40,17,44,4,149,150,171,120,130]),([w3,w49,w32,w2,w30,w51],[0,1,2,3,4,9,5,7,10,29,13,45,18,23,55,130,122,120,141,149])]
noncomputable def s9_G6x36 : List StP :=[([w44,w45,w3,w84,w1,w2,w51],[9,1,17,14,23,6,25,8,3,5,7,13,28,10,4,85,168]),([w44,w45,w186,w1,w2,w51],[0,9,1,3,4,23,6,10,17,7,62,14,13,11,20,49,28,25,150,151,160]),([w104,w3,w354,w52,w2,w30],[0,3,4,1,2,5,9,7,11,28,10,39,23,24,48,19,71,130,120,141,124,156]),([w301,w3,w1,w2,w244,w30,w51],[0,1,3,5,6,31,4,7,20,39,29,2,13,9,11,120,130]),([w60,w226,w3,w1,w52,w2,w30],[0,3,4,1,11,5,21,23,22,57,35,24,7,10,71,14,29,25,78,92,130,142]),([w359,w3,w1,w336,w30,w51],[1,3,7,8,31,5,4,9,29,52,39,20,2,23,10,11,16,130,159,150]),([w100,w3,w1,w2,w43,w30,w51],[1,5,7,31,9,28,29,4,20,3,23,10,11,135,125,130,131]),([w100,w3,w1,w2,w135,w30,w51],[0,3,5,7,39,29,9,2,20,4,1,45,18,70,11,131,130,149]),([w226,w3,w1,w2,w324,w30],[0,3,4,5,7,10,57,1,11,29,21,17,23,37,25,38,31,130,140,124]),([w26,w3,w1,w32,w58,w51],[0,9,14,49,3,5,63,39,29,2,7,25,13,10,20,6,1,18,4,162,124,159]),([w26,w3,w49,w2,w30,w51],[0,1,2,7,9,69,3,10,6,32,13,34,5,30,4,130,171]),([w234,w3,w49,w2,w30,w51],[0,1,2,5,7,69,6,3,9,29,13,22,37,15,10,39,130,120,150,141]),([w292,w1,w2,w30,w482,w51],[1,5,6,7,8,3,67,14,32,2,4,17,22,9,39,141,133]),([w3,w186,w1,w2,w30,w51,w447],[1,2,7,57,23,6,14,58,3,9,130,133]),([w3,w1,w49,w125,w2,w30,w51],[0,3,4,7,9,29,10,18,16,1,5,24,20,131,149,130,122,135]),([w3,w1,w66,w2,w30,w399,w51],[1,11,2,14,13,22,57,4,17,23,3,42,5,7,132,130]),([w3,w1,w2,w43,w30,w51,w147],[1,5,6,31,7,57,9,4,3,10,11,130,120]),([w3,w1,w2,w43,w30,w51,w57],[0,1,5,6,31,4,9,57,20,3,7,48,10,11,135,120,125]),([w3,w1,w2,w62,w30,w51],[0,7,8,21,10,6,4,2,37,34,3,5,9,41,107,124,147,125,133,154]),([w3,w1,w2,w30,w520,w59],[3,5,7,8,6,4,10,31,11,37,2,1,9,50,133,124,154]),([w3,w49,w125,w2,w30,w51],[0,1,2,3,4,7,9,28,29,10,5,24,130,122,120,171]),([w3,w11,w32,w2,w30,w51,w59],[0,1,10,3,31,5,7,2,13,20,43,44,45,108,18,9,23,39,29,78,139,119,125]),([w186,w1,w2,w30,w51,w447],[1,2,3,4,7,62,23,6,14,9,133,130])]
noncomputable def s9_G6x37 : List StP :=[([w90,w26,w3,w1,w32,w30,w51],[0,1,2,3,5,6,22,11,21,14,20,7,9,72,51,53,55,4,132,130]),([w104,w45,w175,w3,w1,w2,w51],[5,1,24,25,6,9,17,8,82,34,3,7,49,26,13,11,29,20,4,125]),([w104,w45,w42,w3,w1,w2,w51],[5,6,1,3,24,9,7,39,29,85,49,13,36,60,11,69,8,20,146,149]),([w104,w3,w1,w2,w69,w30,w51],[0,1,3,5,4,2,9,23,29,39,7,13,11,56,139,120,124,130]),([w104,w3,w1,w2,w386,w30,w51],[0,1,29,34,31,9,7,13,4,3,24,10,11,57,135,125,141]),([w145,w3,w1,w32,w30,w51],[0,1,2,9,4,14,5,7,23,13,29,10,20,27,72,6,119,124,130,122]),([w45,w28,w3,w2,w30,w51,w59],[0,5,1,10,31,6,3,37,100,17,23,13,36,60,22,9,50,69,125,120,122]),([w45,w12,w3,w98,w1,w30,w51],[0,9,10,3,6,5,25,1,17,8,40,7,21,36,23,11,41,4,149,151]),([w45,w3,w1,w32,w13,w51],[0,9,1,7,63,4,5,10,13,29,6,17,11,25,20,3,49,23,162,151]),([w45,w3,w2,w85,w30,w58,w51],[0,3,9,11,4,1,17,25,6,5,21,36,66,64,2,123,119]),([w45,w3,w2,w13,w30,w51,w59],[0,1,10,69,31,6,4,2,17,3,5,7,36,9,84,50,100,41,133,125,171]),([w26,w3,w1,w47,w30,w51],[0,1,2,3,5,7,11,6,14,32,29,18,20,13,23,39,34,19,51,4,102,130,132,141]),([w26,w1,w32,w43,w30,w51],[1,5,4,9,14,2,3,7,6,39,13,17,22,10,20,34,28,72,119,130,162]),([w3,w1,w2,w324,w30,w58,w51],[0,3,5,4,29,11,25,21,31,1,7,49,9,23,139,130,126,133]),([w3,w1,w2,w53,w521,w51],[1,2,3,4,5,6,7,14,57,28,8,48,9,25,133,130,149]),([w3,w1,w2,w30,w392,w51],[0,1,5,6,7,11,32,2,14,13,17,4,18,3,48,133,141,119]),([w3,w1,w2,w30,w522,w51],[1,5,6,7,9,39,2,14,13,17,32,18,37,11,20,4,3,133,141,119,134]),([w3,w1,w2,w30,w523,w51],[1,2,3,4,5,6,7,8,11,14,9,133,130]),([w3,w1,w2,w30,w294,w51],[1,2,3,4,5,6,7,8,14,9,130,133]),([w3,w1,w2,w30,w524,w51],[1,2,3,4,5,6,7,8,14,9,130,133])]
noncomputable def s9_G6x38 : List StP :=[([w104,w45,w3,w1,w32,w2,w51],[0,3,4,1,5,9,7,29,10,39,24,49,68,18,61,23,11,25,20,131,149]),([w70,w3,w1,w52,w2,w30],[0,3,4,21,5,9,7,11,23,2,28,10,48,19,36,88,120,156,124,119]),([w21,w234,w1,w2,w30,w58,w51],[0,5,15,3,29,25,21,11,4,31,1,42,7,49,23,10,39,62,6,125,139]),([w21,w11,w2,w30,w58,w51],[0,9,11,21,1,25,5,3,29,44,32,4,23,14,7,49,39,6,168,140,159]),([w309,w3,w1,w2,w69,w30,w51],[0,1,3,5,4,2,13,29,23,9,39,7,11,161,124,130]),([w112,w45,w3,w2,w30,w51,w59],[0,3,1,10,31,4,5,69,2,17,22,18,9,61,23,50,63,29,131,122]),([w238,w3,w1,w2,w141,w30],[0,3,4,5,6,7,57,1,10,21,17,37,25,70,9,2,130,125]),([w45,w3,w84,w2,w30,w51,w59],[0,5,6,1,10,69,17,37,100,3,13,36,9,50,31,4,97,137,125]),([w45,w3,w98,w1,w32,w2,w51],[0,3,9,4,1,11,17,25,10,7,5,49,61,6,124,151]),([w45,w3,w1,w47,w52,w2,w51],[0,3,4,1,7,5,11,25,35,46,49,68,48,14,29,69,134,131]),([w45,w3,w1,w32,w52,w2,w51],[0,3,4,1,7,25,11,5,35,46,49,68,48,9,61,23,29,131,150]),([w226,w41,w3,w1,w2,w30,w51],[3,5,28,1,10,21,29,32,23,57,37,39,7,38,9,31,41,120,130]),([w3,w252,w1,w2,w30,w58,w51],[0,3,5,6,39,10,25,21,8,29,1,7,49,38,9,136,130,149]),([w3,w1,w255,w32,w2,w30,w51],[3,4,9,17,11,5,7,10,1,47,45,23,29,25,124,130,149,122]),([w3,w1,w49,w2,w13,w30,w51],[0,7,8,9,10,6,4,34,1,3,5,41,149,171,120,125]),([w3,w1,w118,w32,w2,w30,w51],[0,3,4,9,31,5,7,10,20,29,1,45,18,23,131,130,149]),([w3,w1,w52,w2,w178,w30,w51],[0,1,2,3,4,7,5,11,23,46,48,10,29,57,131,130,150]),([w3,w503,w2,w30,w51,w59],[3,5,7,100,31,6,1,4,10,40,37,2,44,9,50,133,154,149]),([w3,w49,w2,w13,w30,w51],[0,1,7,100,9,31,6,4,10,17,34,3,5,41,171,120,130,150,141]),([w3,w73,w2,w30,w51,w59],[0,3,5,7,66,31,10,6,39,29,22,50,2,1,107,9,78,150,154,139]),([w3,w73,w2,w30,w51,w525],[0,3,5,7,66,9,31,6,39,29,107,10,2,1,11,78,139,150,154])]
noncomputable def s9_G6x39 : List StP :=[([w519,w3,w1,w52,w2,w30],[0,3,4,1,2,5,9,7,8,11,10,39,23,48,19,71,130,120,119,141,156]),([w44,w45,w28,w3,w1,w2,w51],[9,1,3,23,6,10,17,13,14,42,5,7,21,26,28,25,62,124,150,151]),([w100,w3,w1,w32,w30,w415,w51],[0,1,3,31,32,9,5,45,23,29,53,7,19,18,11,6,4,2]),([w239,w3,w1,w2,w124,w30],[0,3,4,5,7,57,29,1,10,21,17,23,37,25,70,9,2,130,124,141,142]),([w45,w3,w52,w2,w30,w58,w51],[0,3,4,1,5,11,21,25,2,17,46,49,36,9,23,29,156,119]),([w226,w3,w1,w2,w30,w294],[3,4,5,6,7,10,57,1,14,21,17,37,8,38,31,130,137]),([w281,w3,w354,w2,w30,w51],[1,2,5,6,7,9,14,28,39,10,20,3,141,146,180,122]),([w170,w1,w2,w53,w30,w51],[0,1,2,3,4,5,6,7,11,14,13,18,48,10,25,133,130]),([w360,w1,w2,w53,w30,w51],[0,1,2,3,4,5,6,7,11,14,13,18,48,9,25,133,130]),([w360,w1,w2,w30,w127,w51],[0,1,2,3,4,5,6,7,14,20,13,18,9,133,130]),([w3,w1,w47,w2,w233,w51],[0,1,2,3,4,5,7,11,53,28,57,25,20,9,6,130,141,156,188]),([w3,w1,w32,w2,w233,w51],[0,1,2,3,4,9,11,5,7,57,53,10,25,13,20,18,23,130,122,161]),([w3,w1,w32,w13,w135,w30,w51],[0,9,7,4,5,14,29,2,13,34,1,3,70,23,63,6,101,41,159,126]),([w3,w1,w52,w2,w182,w30,w51],[3,7,8,4,2,5,11,39,1,46,10,29,130,120]),([w3,w1,w52,w2,w135,w30,w51],[3,7,8,4,2,5,11,39,1,46,9,29,106,130,120]),([w3,w1,w2,w244,w30,w51,w247],[0,1,2,3,4,5,6,7,20,9,11,57,120,130]),([w3,w1,w2,w244,w30,w51,w57],[0,1,2,3,4,5,6,9,7,48,11,57,20,120,135]),([w3,w61,w2,w30,w51,w59],[0,3,5,6,1,10,7,31,96,17,20,18,50,2,21,13,9,78,150,146,125])]
noncomputable def s9_G6x40 : List StP :=[([w90,w104,w21,w3,w1,w2,w30],[0,1,5,21,4,11,24,9,14,56,3,35,30,7,23,10,57,6,120]),([w90,w104,w12,w3,w1,w2,w30],[0,1,3,5,24,9,11,10,40,58,56,39,82,7,23,57,6,41,4]),([w90,w360,w1,w2,w30,w51],[1,3,5,6,4,2,11,25,21,22,23,14,20,24,7,9,139,150,130,119,174]),([w44,w3,w1,w74,w30,w51],[0,1,3,23,10,11,4,2,7,6,13,20,47,5,68,71,51,150,130,120,139,177]),([w44,w222,w1,w2,w30,w51],[0,1,3,15,4,2,7,6,58,17,11,13,84,20,34,18,51,29,130,126,134]),([w86,w3,w1,w2,w141,w30,w51],[1,3,5,6,31,4,57,22,23,2,7,11,130,147,133]),([w157,w3,w1,w2,w30,w51],[0,1,2,3,4,5,7,11,8,14,29,13,23,140,126,133]),([w60,w3,w1,w2,w124,w30,w51],[1,3,5,4,2,23,29,57,21,22,7,11,130,142]),([w60,w3,w1,w13,w30,w51],[0,1,31,11,5,4,51,6,23,29,25,14,34,3,24,7,41,132,141]),([w526,w3,w1,w2,w30,w51],[1,3,4,5,7,57,29,10,31,34,17,37,9,2,150,124,141]),([w405,w3,w1,w2,w85,w30,w51],[3,4,1,18,10,11,17,6,5,7,68,9,57,25,2,149,134]),([w45,w3,w527,w1,w2,w30,w51],[3,4,5,6,9,10,25,1,40,8,36,28,11,119,168]),([w45,w3,w1,w2,w85,w53,w51],[0,3,4,1,11,25,17,14,18,6,5,24,7,68,69,2,148,134]),([w28,w3,w1,w52,w2,w30,w57],[0,1,2,5,3,23,9,10,39,57,48,13,19,22,14,54,141]),([w28,w3,w1,w211,w2,w30,w51],[0,1,2,9,5,3,13,11,10,57,7,26,22,23,161,130,125]),([w528,w3,w1,w2,w30,w51],[0,1,3,7,8,2,5,10,11,39,22,23,9,29,41,4,130,126,148,119,149]),([w316,w3,w1,w2,w30,w51],[0,1,3,5,7,8,2,10,39,29,22,23,9,41,130,135,120,149,190]),([w3,w252,w1,w2,w30,w51],[0,1,3,5,6,7,8,39,2,10,22,9,130,136]),([w3,w204,w1,w52,w2,w30,w51],[0,1,3,2,25,5,11,32,23,21,46,7,9,29,130,132,148,125]),([w3,w529,w1,w2,w30,w51],[0,1,3,4,5,6,7,8,10,31,17,9,2,130,125,133,147]),([w3,w1,w530,w2,w30,w51],[1,3,5,7,8,31,34,39,9,4,17,29,10,130,149]),([w3,w1,w531,w2,w30,w51],[1,3,5,6,7,8,31,39,14,17,22,9,130,149]),([w3,w1,w125,w13,w30,w51],[0,1,7,9,31,6,28,4,29,11,10,17,16,20,34,3,5,41,135,130,141,133])]
noncomputable def s9_G6x41 : List StP :=[([w44,w212,w1,w2,w30,w51],[0,33,3,15,4,2,7,23,58,6,40,10,20,75,5,27,18,150,126,133]),([w68,w3,w1,w52,w30,w51],[0,1,3,5,7,4,2,11,6,28,17,20,23,34,46,19,51,130,134,141,133]),([w104,w3,w11,w2,w58,w51],[0,1,5,29,3,49,24,25,18,12,2,6,82,66,11,39,55,90,150,120]),([w21,w45,w3,w1,w2,w53,w51],[0,1,7,11,25,17,14,13,5,8,3,24,30,49,68,48,69,6,4,124]),([w45,w283,w3,w1,w2,w30,w51],[0,3,5,6,9,1,25,39,37,29,42,7,21,36,10,8,136,139,149]),([w45,w3,w1,w338,w30,w51],[0,3,4,5,6,9,10,25,1,11,17,7,21,36,150,151,133,130]),([w45,w3,w1,w2,w124,w30,w51],[0,3,4,5,1,25,29,7,21,36,9,23,142,130,124,149,131]),([w174,w3,w1,w52,w2,w30,w51],[0,3,4,13,25,17,5,11,1,46,9,29,177,149,120,130]),([w28,w3,w1,w210,w2,w30,w51],[1,5,9,34,21,3,13,39,8,23,35,7,26,22,10,50,31,136,130,139,122]),([w28,w3,w1,w74,w2,w30,w51],[0,1,2,10,11,3,13,57,5,7,26,22,177,130,154]),([w234,w3,w1,w2,w30,w233,w51],[0,1,2,5,6,57,3,9,22,11,25,7,15,10,39,161,139]),([w3,w1,w139,w52,w2,w30,w51],[3,13,25,21,2,39,5,11,1,46,9,29,177,130,120,149,159]),([w3,w1,w411,w52,w30,w51],[1,3,5,7,8,11,29,31,39,40,22,23,46,9,81,130,145,125,150]),([w3,w1,w2,w126,w30,w51],[0,1,2,3,4,5,6,9,57,11,25,7,148,135,125,192])]
noncomputable def s9_G6x42 : List StP :=[([w44,w3,w1,w411,w30,w51],[1,3,9,23,14,7,29,31,6,40,32,13,10,39,20,68,51,130,126,150]),([w267,w3,w1,w52,w2,w30,w51],[0,3,4,1,2,57,5,11,46,7,21,23,10,29,148,119,126,150]),([w309,w3,w1,w2,w30,w51],[0,1,3,5,7,4,2,9,29,28,10,39,23,24,11,57,130,135,120,149]),([w112,w3,w1,w210,w2,w30,w51],[1,3,9,32,5,21,18,29,25,7,27,23,10,50,31,4,131,171,130]),([w298,w3,w1,w74,w2,w30,w51],[1,3,10,11,4,2,57,21,22,5,7,130,148,124]),([w60,w26,w3,w1,w30,w51],[0,1,11,31,5,3,51,6,32,25,29,23,14,17,39,34,24,7,4,132,130]),([w532,w3,w1,w2,w30,w51],[0,1,3,5,6,7,57,2,39,10,22,37,9,150,130,125]),([w45,w3,w533,w1,w2,w30,w51],[3,4,5,6,10,1,25,14,8,7,21,36,9,137,130,133]),([w45,w3,w228,w1,w2,w30,w51],[0,3,4,5,6,9,10,25,1,8,36,14,57,138,133]),([w26,w3,w1,w32,w30,w58,w51],[0,9,14,3,5,21,2,39,22,29,6,1,45,7,49,72,63,4,133,124]),([w28,w534,w3,w1,w2,w30,w51],[1,2,5,9,23,10,3,13,39,6,82,26,57,25,133,119]),([w28,w1,w32,w13,w30,w51],[0,1,9,31,3,4,6,13,11,10,39,34,2,7,26,104,23,41,126,162,119,122,130]),([w28,w1,w343,w30,w51],[1,31,3,9,6,22,4,26,63,10,23,11,7,126,133,150,119,185]),([w535,w3,w1,w2,w30,w51],[1,2,3,7,9,23,29,25,14,13,6,22,37,11,39,130,139,119,126]),([w292,w3,w1,w210,w2,w30],[0,1,5,7,8,10,6,3,9,17,14,29,21,22,43,15,50,130,120,125]),([w3,w1,w277,w52,w2,w30,w51],[0,3,4,57,21,5,11,25,1,46,23,10,29,78,142,150,124]),([w3,w1,w2,w517,w30,w51],[1,2,3,4,5,13,25,10,11,23,126,150,191,119]),([w3,w1,w2,w324,w30,w57],[0,1,2,3,4,5,9,57,29,11,20,10,23,25,7,48,14,139,135,140]),([w3,w1,w2,w536,w30,w51],[1,2,3,4,5,13,25,9,11,29,10,23,139,124,130,149])]
noncomputable def s9_G6x43 : List StP :=[([w44,w234,w3,w1,w2,w58,w51],[0,7,49,23,25,3,9,2,8,20,63,1,5,26,27,15,10,39,58,66,134,124]),([w104,w3,w1,w11,w52,w2,w30],[0,5,9,7,11,1,3,28,10,17,44,46,24,40,48,19,39,12,130,135]),([w104,w3,w73,w2,w30,w51],[0,1,3,5,2,6,39,7,9,29,22,18,10,24,11,25,141,150,135,128]),([w60,w3,w1,w52,w2,w30,w51],[1,3,4,2,5,11,23,21,22,57,46,7,14,29,130,148]),([w60,w3,w1,w52,w2,w30,w57],[0,1,3,4,2,5,23,21,22,48,9,14,29,57,130,156]),([w359,w3,w1,w336,w30,w58,w51],[3,9,21,52,29,25,39,5,31,4,1,7,49,23,11,16,2,133,119]),([w45,w34,w3,w1,w2,w30,w51],[0,3,9,23,10,8,1,17,11,5,7,21,36,60,25,41,4,151,125,124,130]),([w45,w3,w1,w32,w13,w30,w51],[0,9,4,1,14,5,6,34,29,3,17,45,7,21,36,23,10,63,41,151,162,150]),([w45,w3,w1,w2,w141,w30,w51],[0,3,4,5,6,1,25,7,21,36,9,130,150,147,124]),([w45,w3,w1,w343,w30,w51],[0,5,6,22,9,4,10,63,1,11,25,17,7,21,61,150,124,139,126,141]),([w26,w3,w1,w49,w2,w30,w51],[0,7,9,25,10,3,6,34,39,1,42,5,30,4,130,171,125]),([w3,w84,w1,w210,w2,w30,w51],[0,1,5,13,25,34,17,9,4,3,10,50,149,130,125]),([w3,w1,w318,w52,w2,w30,w51],[1,3,4,57,5,11,31,23,22,35,46,7,10,29,130,142,150]),([w3,w1,w2,w124,w80,w30],[0,3,5,7,8,4,10,2,29,23,37,1,9,50,124,154,130,156,126]),([w3,w1,w2,w141,w129,w30],[0,3,5,7,8,6,4,10,2,37,1,9,50,124,125,130,154])]
noncomputable def s9_G6x44 : List StP :=[([w280,w3,w1,w237,w2,w30,w51],[1,3,5,6,32,7,21,14,48,13,9,78,31,149,130,150]),([w301,w3,w1,w2,w30,w51],[0,1,3,5,7,31,6,4,9,20,28,10,39,29,17,11,130,125,139,149]),([w45,w3,w537,w1,w2,w30,w51],[3,4,9,11,1,5,25,40,8,7,21,36,23,10,6,151,130]),([w45,w3,w1,w52,w85,w30,w51],[0,3,4,11,1,25,6,5,35,46,68,19,36,23,29,2,149,130,148]),([w45,w3,w1,w2,w324,w30,w51],[0,3,4,5,11,1,25,29,7,21,36,9,23,130,139,124,150]),([w26,w3,w1,w32,w135,w30,w51],[0,9,14,3,5,7,2,39,29,34,1,42,45,70,72,63,6,101,4,159]),([w364,w292,w1,w2,w30,w51],[0,33,5,6,26,25,2,3,10,39,14,57,22,9,12,159,125,133]),([w534,w3,w1,w2,w30,w51],[1,2,3,5,13,25,9,6,10,39,23,139,161,150,120,122]),([w3,w159,w1,w52,w2,w30],[0,1,3,7,8,11,2,5,10,39,22,23,46,80,29,130,126,136]),([w3,w1,w538,w2,w30,w51],[1,3,5,7,8,34,4,9,17,12,14,21,29,10,50,31,130,149,119]),([w3,w1,w539,w2,w30,w51],[1,3,5,7,8,34,4,9,17,11,12,21,6,10,50,31,141,149,122]),([w3,w1,w540,w2,w30,w51],[1,3,5,7,8,34,11,32,17,14,21,39,29,9,78,31,130,149,119]),([w3,w1,w61,w237,w2,w30,w51],[1,3,5,6,32,7,14,17,49,21,48,13,9,150,149,146]),([w3,w1,w47,w52,w2,w58,w51],[0,3,4,49,2,7,28,11,1,5,46,48,14,29,57,133]),([w3,w1,w32,w52,w2,w58,w51],[0,3,4,49,2,7,11,25,5,1,46,48,26,18,9,23,29,122,119,131]),([w3,w1,w32,w13,w58,w51],[0,9,49,4,14,2,5,29,7,63,13,25,10,20,6,1,3,18,23,162,159,124])]
noncomputable def s9_G6x45 : List StP :=[([w361,w3,w1,w32,w13,w30,w51],[0,1,4,11,31,7,13,6,3,5,48,19,9,51,52,14,41,34,153,162]),([w90,w3,w1,w32,w13,w30,w51],[0,1,4,5,2,11,6,21,20,3,7,9,23,51,52,14,53,55,41,153,126]),([w90,w3,w1,w338,w30,w51],[1,3,5,6,4,2,11,25,21,22,23,14,20,24,7,9,139,150,130,119,162]),([w104,w28,w3,w1,w52,w2,w30],[0,1,2,5,9,3,23,11,10,13,46,82,7,26,19,22,75,57,161]),([w541,w3,w1,w2,w30,w51],[1,3,5,7,6,9,39,20,21,28,10,29,17,22,11,31,130,146]),([w427,w3,w1,w32,w13,w30,w51],[0,9,4,1,14,31,5,7,13,34,3,23,63,52,6,41,2,98,130,124]),([w45,w292,w3,w1,w210,w2,w30],[0,5,6,10,3,9,1,25,14,8,43,17,7,21,36,15,52,149,120,141]),([w37,w1,w32,w13,w30,w51],[1,9,2,3,7,11,10,39,6,4,13,21,22,20,34,28,72,41,130,119,162,122]),([w282,w3,w1,w52,w2,w30,w59],[7,25,3,78,2,5,11,1,42,87,9,10,84,37,39,4,170,139,177]),([w28,w3,w1,w66,w2,w30,w51],[0,1,2,11,23,3,13,14,57,5,7,26,22,132,130,120,125]),([w3,w311,w49,w2,w30,w51],[0,1,2,5,6,7,100,9,10,39,3,141,122,120,130,149,171]),([w3,w1,w542,w52,w2,w30,w51],[3,7,8,2,5,11,39,1,46,9,16,130,120,177,154]),([w3,w1,w193,w2,w30,w51],[0,1,3,7,8,5,11,31,14,29,39,17,22,23,9,16,4,2,141,145,165,133]),([w3,w1,w313,w2,w30,w51],[0,1,3,5,7,9,6,39,28,14,29,10,40,22,20,17,90,150,146,119,130]),([w3,w1,w47,w32,w13,w30,w51],[0,1,2,4,11,5,7,13,29,3,48,18,9,23,14,6,130,141,132]),([w3,w1,w47,w52,w2,w30,w57],[0,1,2,3,4,5,23,7,48,9,14,29,57,133,156]),([w3,w1,w47,w13,w30,w51],[0,1,31,7,11,4,5,13,6,29,14,20,34,23,2,3,19,51,41,141,153,132]),([w3,w1,w32,w52,w2,w30,w57],[0,1,2,3,4,9,5,48,46,7,23,11,14,29,57,131,135,161]),([w3,w1,w2,w141,w30,w130],[0,1,2,3,4,5,6,9,57,10,25,7,11,161,130,124,132]),([w3,w1,w2,w141,w30,w57],[0,1,2,3,4,5,6,48,8,9,10,7,11,147,161,130,132]),([w3,w1,w2,w288,w30,w51],[0,1,2,3,4,5,6,7,8,9,10,11,161,147,130]),([w1,w11,w32,w13,w30,w51],[0,9,1,4,3,7,14,29,6,13,10,41,22,20,17,18,23,162,119,130])]
noncomputable def s9_G6x46 : List StP :=[([w90,w34,w3,w1,w2,w30,w51],[1,3,23,11,57,17,14,20,21,22,5,82,7,9,31,41,4,132,126,130,133]),([w44,w3,w1,w2,w96,w51],[1,3,11,4,2,7,27,34,18,14,17,28,20,13,5,57,133,130,134]),([w543,w3,w1,w2,w30,w51],[1,3,7,10,11,4,2,28,23,6,17,14,20,5,150,130,119,125]),([w544,w3,w1,w2,w30,w51],[1,3,7,9,4,2,6,14,18,17,11,13,37,20,34,5,133,126,134,119]),([w68,w3,w1,w2,w30,w51],[1,3,7,11,4,2,28,14,6,17,20,34,5,133,153,134,125]),([w68,w3,w1,w2,w30,w57],[0,1,3,4,9,2,19,48,11,14,10,17,87,5,7,51,133,134,131,178]),([w545,w3,w1,w2,w30,w51],[1,3,18,23,11,6,4,20,2,14,17,22,28,133,134,153]),([w104,w45,w3,w1,w52,w2,w30],[0,3,4,5,9,1,11,10,23,35,46,24,7,21,19,36,75,25,120,124,130,135,156]),([w21,w328,w45,w1,w2,w30,w51],[0,9,5,3,11,1,25,17,4,42,13,36,23,10,6,151,168,181]),([w100,w3,w1,w2,w30,w51],[1,3,5,7,31,4,29,9,20,28,10,39,17,23,11,130,131,141]),([w199,w3,w1,w2,w30,w51],[0,1,3,5,18,9,31,4,29,20,22,10,17,28,11,135,131,122]),([w546,w3,w1,w2,w30,w51],[1,3,7,9,23,17,14,6,18,31,32,13,10,11,39,20,5,4,150,164,130]),([w22,w3,w2,w135,w30,w51],[1,3,7,9,11,4,8,2,5,31,34,10,39,35,29,66,124,130]),([w45,w3,w1,w149,w2,w30,w51],[0,3,9,11,1,25,17,10,42,5,7,21,36,4,151,125,130,150,186]),([w226,w3,w2,w135,w30,w51],[1,3,5,7,4,8,29,2,70,17,34,20,21,37,39,38,9,130,131]),([w282,w3,w1,w2,w191,w30,w51],[7,25,3,5,37,11,39,2,1,42,10,16,6,34,4,101,130,145]),([w26,w3,w1,w52,w30,w233,w51],[1,2,3,5,11,32,23,6,57,46,7,19,102,4,130,161,132]),([w547,w3,w1,w2,w30,w51],[1,2,3,7,9,25,23,14,6,32,13,37,11,39,5,4,130,132,120,149]),([w234,w3,w1,w255,w2,w30,w51],[5,7,25,6,3,17,9,37,16,1,42,40,15,10,39,125,139,124,149]),([w176,w3,w1,w52,w2,w30,w51],[0,1,3,2,25,5,11,22,23,21,20,46,7,9,75,29,55,132,161,125]),([w292,w311,w1,w2,w30,w51],[1,5,6,7,8,2,3,43,10,39,12,22,93,9,32,130,125,133]),([w3,w1,w362,w2,w30,w51],[0,1,3,7,9,23,29,14,17,13,32,10,6,18,11,20,39,150,126,157,120,130]),([w3,w1,w153,w2,w30,w51],[0,1,3,5,6,7,8,39,17,21,22,9,78,31,130,149,125]),([w3,w1,w2,w30,w548,w51],[1,2,3,4,5,6,7,57,14,9,133,130,125]),([w3,w1,w2,w30,w549,w51],[1,2,3,4,5,6,7,57,11,9,133,130,124]),([w3,w1,w2,w30,w380,w51],[0,5,6,17,7,8,22,10,31,14,4,37,3,133,125,119,130])]
noncomputable def s9_G6x47 : List StP :=[([w550,w186,w1,w2,w30,w51],[0,1,2,7,23,62,6,10,39,13,32,4,3,15,9,133,126,125]),([w90,w3,w1,w343,w30,w51],[1,5,22,21,6,4,11,51,25,23,31,14,20,24,7,9,133,132,176]),([w280,w3,w1,w52,w2,w30,w51],[0,1,2,3,4,7,5,11,23,46,48,13,9,29,156,130]),([w551,w3,w1,w74,w30,w51],[0,1,3,10,11,4,2,7,23,6,13,20,5,51,57,150,130,120,139,177]),([w44,w3,w11,w2,w58,w51],[0,1,9,14,23,25,3,49,20,40,63,2,66,11,12,5,39,150,159]),([w68,w3,w134,w1,w2,w30,w51],[0,1,7,11,28,2,14,6,17,3,48,130,153,141]),([w68,w3,w1,w2,w58,w51],[0,3,11,7,49,63,25,28,14,4,2,8,20,39,6,1,5,66,133,134,131]),([w104,w60,w3,w1,w52,w2,w30],[0,1,3,5,4,11,2,23,21,22,46,24,7,9,75,14,29,57,130,132,156]),([w104,w26,w3,w1,w2,w58,w51],[0,24,25,7,49,3,6,9,18,39,2,8,1,5,30,11,66,55,4,124]),([w104,w311,w1,w2,w13,w30,w51],[0,1,39,6,31,4,7,9,28,47,5,24,10,11,54,41,141,135,125]),([w552,w3,w1,w2,w30,w51],[1,3,5,7,4,2,9,29,20,28,10,39,34,11,31,150,135,131]),([w21,w45,w28,w1,w2,w30,w51],[0,9,5,1,11,3,4,23,17,10,62,21,13,36,22,25,6,151,150]),([w115,w3,w49,w2,w30,w51],[0,3,4,7,9,8,17,6,10,2,40,1,35,5,171,120,130,150,122]),([w60,w3,w1,w66,w2,w30,w51],[1,3,11,4,2,23,14,57,21,22,5,24,7,130,132,120]),([w100,w3,w1,w2,w58,w51],[0,3,5,39,29,24,25,7,49,20,90,28,9,4,8,2,1,11,131,124,133]),([w45,w26,w3,w1,w32,w51],[0,9,63,10,1,7,3,5,17,25,6,39,29,13,11,20,49,68,4,162,151]),([w45,w360,w1,w2,w30,w51],[0,3,4,5,6,9,10,25,1,11,17,7,21,36,150,151,133,130]),([w45,w3,w1,w2,w331,w30,w51],[0,3,4,5,6,11,1,25,7,21,36,9,134,148,130,133]),([w45,w3,w1,w2,w126,w30,w51],[0,3,4,5,6,9,11,1,25,36,57,2,134,133]),([w282,w3,w1,w2,w30,w233,w51],[0,1,2,3,5,6,32,9,11,57,25,7,10,4,132]),([w26,w3,w1,w52,w191,w30,w51],[7,25,3,5,11,39,34,2,1,42,46,87,6,101,4,103,130,154]),([w304,w3,w1,w2,w30,w58,w51],[0,3,5,9,39,29,25,21,8,31,6,1,7,49,10,146,130]),([w3,w186,w1,w32,w30,w51],[1,2,9,5,7,23,6,10,13,11,29,20,3,27,119,162]),([w3,w533,w1,w2,w30,w51],[1,3,4,5,6,7,8,10,14,17,21,9,31,130,137]),([w3,w228,w1,w2,w30,w51],[0,1,3,4,5,6,9,57,10,25,17,14,21,137,151]),([w3,w1,w61,w52,w2,w30,w51],[0,1,3,7,5,11,32,23,17,46,49,21,48,13,9,29,141,150,125,120,164]),([w3,w1,w52,w2,w272,w30,w59],[7,8,5,78,11,2,4,1,3,87,9,10,80,37,154,177,169]),([w3,w1,w2,w124,w30,w57],[1,2,3,4,5,29,57,9,10,25,23,7,48,11,142,161,130,131,132]),([w3,w1,w2,w553,w30,w51],[1,2,3,4,5,7,8,9,29,10,11,130,161,142]),([w3,w1,w2,w30,w378,w51],[0,3,5,7,8,10,6,4,14,31,29,37,2,1,39,133,125,119,130]),([w3,w1,w2,w30,w554,w51],[3,5,7,8,10,11,6,39,31,4,2,1,29,133,154,148]),([w186,w1,w32,w30,w51],[0,1,2,3,4,9,11,7,23,6,10,13,20,27,130,122,162,133,119,150]),([w159,w1,w2,w13,w30,w51],[0,1,7,62,3,6,10,4,39,2,21,22,34,5,15,41,130,125,135])]
noncomputable def s9_G6x48 : List StP :=[([w104,w28,w1,w2,w13,w30,w51],[0,1,3,6,31,9,13,39,4,47,5,82,7,26,28,10,11,54,41,161,125,130]),([w104,w3,w1,w2,w324,w30],[0,1,3,5,9,4,11,2,7,29,28,10,23,24,75,57,130,135,139]),([w22,w174,w3,w2,w30,w51],[33,4,1,13,9,25,17,35,10,34,31,11,28,29,64,149,125,133]),([w22,w462,w1,w2,w30,w51],[3,4,7,9,54,1,11,5,31,34,10,25,35,40,6,130,187]),([w239,w3,w1,w2,w30,w51],[3,4,5,7,57,1,29,10,31,34,17,37,25,9,2,130,150,141]),([w45,w3,w195,w2,w30,w51],[0,1,3,5,10,6,100,17,14,32,37,29,25,7,21,36,50,96,149,151,120,133]),([w45,w3,w52,w2,w30,w59],[0,3,4,1,5,69,78,10,17,2,23,37,100,7,36,87,9,120,169,124,156]),([w3,w1,w255,w2,w53,w30,w51],[3,4,5,6,17,7,11,14,1,48,18,9,25,133,120]),([w3,w1,w255,w2,w30,w127,w51],[3,4,5,6,7,17,14,20,1,18,9,133,130,134]),([w3,w1,w241,w2,w53,w30,w51],[3,4,5,6,17,7,11,18,14,1,48,10,25,133,120]),([w3,w1,w210,w52,w2,w30],[0,1,3,7,8,11,4,5,9,17,39,21,23,46,19,50,130,120,141,119]),([w3,w1,w555,w2,w30,w51],[3,5,6,7,8,9,10,31,39,22,2,1,4,139,150,154,120]),([w1,w237,w2,w13,w30,w51],[0,1,7,25,3,6,14,4,32,21,17,41,5,15,78,130,125,165,147])]
noncomputable def s9_G6x49 : List StP :=[([w70,w3,w11,w2,w30,w51],[0,5,9,6,21,3,1,7,32,28,2,40,10,29,17,39,57,55,150,120,119]),([w112,w3,w1,w49,w2,w30,w51],[0,3,9,4,5,18,25,10,29,22,1,7,27,23,131,149,119]),([w60,w3,w1,w2,w191,w30,w51],[0,3,5,11,57,2,39,22,23,1,46,24,7,10,14,29,81,69,4,142,149,124]),([w45,w3,w210,w2,w30,w59],[0,3,5,1,69,9,6,10,4,50,78,17,37,29,39,100,7,11,31,120,149,150]),([w226,w3,w1,w2,w244,w30,w51],[3,4,5,6,7,1,10,20,49,38,13,9,31,120,130,149]),([w28,w3,w1,w52,w2,w30,w59],[0,5,78,3,13,8,10,11,37,23,2,1,7,26,22,87,9,39,169,119,120,177]),([w28,w3,w49,w2,w30,w51],[0,1,2,5,9,6,10,13,3,100,23,39,7,26,22,122,120,130,171,149]),([w234,w1,w32,w13,w30,w51],[0,1,31,3,7,15,4,6,29,11,20,13,34,22,84,2,18,23,10,41,130,162,119])]
noncomputable def s9_G6x50 : List StP :=[([w104,w3,w1,w66,w2,w30],[0,1,3,4,11,2,24,13,14,9,23,10,39,5,48,130,120,156]),([w60,w3,w1,w52,w2,w30,w59],[0,3,5,78,11,4,2,23,57,22,1,24,7,10,14,29,69,132,120,124]),([w227,w3,w195,w2,w30,w51],[0,3,5,10,1,57,6,17,14,96,50,29,25,7,21,36,149,151,150,120]),([w556,w3,w195,w2,w30,w51],[5,7,57,3,29,1,10,17,96,6,20,21,50,38,14,31,130,120,150]),([w557,w3,w1,w2,w30,w51],[0,3,5,6,7,57,1,2,39,10,22,37,25,9,130,136]),([w452,w3,w49,w2,w30,w51],[0,3,4,7,9,8,10,5,1,34,31,18,35,17,6,130,150,141]),([w558,w3,w1,w2,w30,w51],[3,4,7,9,57,1,5,10,31,34,11,17,29,25,40,6,130,125,150]),([w238,w3,w1,w2,w30,w51],[3,4,5,6,7,57,1,10,31,17,37,25,9,2,130,150,125]),([w405,w3,w49,w2,w30,w51],[3,4,5,6,7,8,1,10,17,21,37,38,9,31,130,120,141]),([w45,w3,w49,w2,w30,w51],[0,3,4,5,6,9,10,69,1,17,100,7,21,36,149,150,171,130]),([w45,w3,w2,w191,w30,w51],[0,1,3,5,10,4,11,2,69,34,17,39,100,7,36,50,91,149,150,130,122,169]),([w3,w1,w241,w2,w30,w51],[3,4,5,6,7,8,10,11,17,40,1,149,134,119,125]),([w3,w1,w210,w2,w13,w30,w51],[1,7,8,9,6,4,21,34,3,5,10,50,31,41,130,149,171,125,141]),([w3,w1,w118,w2,w30,w51],[0,3,4,5,7,8,9,10,31,34,29,1,6,149,131,150,119,125,130]),([w3,w1,w2,w559,w30,w51],[3,5,7,8,10,11,4,31,34,29,2,1,39,6,139,150,147])]
noncomputable def s9_G6x51 : List StP :=[([w112,w3,w49,w2,w30,w51],[0,1,3,9,31,4,5,18,8,22,10,17,29,7,27,23,171,122,120,130,149]),([w60,w22,w3,w1,w2,w30,w51],[3,11,4,57,1,5,31,23,14,22,25,35,17,24,7,9,29,124,120]),([w359,w3,w49,w2,w30,w51],[0,1,3,7,8,31,4,5,9,10,39,17,23,19,29,130,141,150,120,122,171]),([w100,w3,w1,w52,w2,w30],[0,1,3,7,11,4,2,5,9,28,10,39,20,31,23,46,24,19,130,135,120]),([w499,w3,w1,w2,w53,w30,w51],[3,4,5,6,1,18,11,14,17,7,9,57,133,148]),([w28,w3,w1,w49,w2,w30,w51],[5,9,6,10,13,3,8,23,39,1,7,26,22,136,149,119,125]),([w28,w3,w1,w2,w191,w30,w51],[0,5,10,11,2,3,13,8,39,23,1,7,26,22,29,81,34,169,149,136]),([w28,w3,w54,w2,w30,w51],[0,1,2,5,10,6,3,13,50,57,23,39,7,26,22,169,141,149,125,150]),([w3,w1,w237,w52,w2,w30],[0,1,3,7,8,11,5,14,17,32,21,23,46,52,93,130,165,120,150,156]),([w3,w1,w2,w324,w30,w59],[0,3,5,7,8,4,10,31,11,29,23,37,2,1,9,50,139,124,119])]
noncomputable def s9_G6x52 : List StP :=[([w196,w3,w1,w2,w141,w30],[0,1,3,5,6,4,2,7,9,28,10,24,11,57,130,125,161]),([w104,w394,w3,w1,w2,w30],[0,1,3,19,16,7,9,39,28,17,14,10,4,21,58,11,120,130]),([w104,w3,w1,w52,w2,w30],[0,1,3,4,11,2,7,5,9,28,10,39,23,46,24,48,19,130,120,135,156]),([w104,w3,w1,w52,w391,w30],[0,1,3,4,2,7,9,16,46,5,71,28,23,39,19,11,57,130,135,156]),([w104,w3,w1,w2,w141,w30],[0,1,3,5,9,6,4,2,7,28,10,43,46,24,48,11,130,125,161]),([w104,w1,w11,w2,w13,w30,w51],[0,1,4,3,6,7,9,28,12,47,5,17,24,10,11,79,57,130,124,125]),([w60,w477,w3,w1,w2,w30,w51],[3,4,1,5,11,57,31,23,22,25,35,46,24,7,10,14,29,2,124,148]),([w60,w3,w1,w52,w2,w124,w30],[1,3,4,2,5,23,21,22,11,57,46,7,14,29,130,161]),([w240,w3,w1,w2,w30,w58,w51],[0,3,5,9,39,29,25,21,31,4,1,7,49,23,11,131,130]),([w226,w3,w73,w2,w30,w51],[1,3,5,7,6,8,39,10,17,20,21,22,37,29,38,9,31,141,146,152]),([w282,w3,w1,w52,w2,w30,w57],[0,1,2,48,3,25,5,22,23,7,19,15,9,10,58,4,139,132]),([w42,w3,w1,w49,w2,w30,w51],[5,6,9,10,7,3,25,39,1,42,13,22,141,136,125,149]),([w3,w1,w47,w52,w2,w30,w59],[0,3,4,78,7,2,11,5,1,45,48,10,14,29,57,153,133]),([w3,w1,w32,w52,w2,w30,w59],[0,3,4,78,11,2,7,10,5,1,45,48,18,9,23,29,131,119]),([w3,w1,w66,w2,w560,w30,w51],[1,7,8,11,2,14,23,21,4,3,6,130,132,120]),([w3,w1,w2,w141,w30,w59],[0,3,5,7,8,6,4,10,78,2,37,1,9,147,154,125]),([w3,w1,w2,w129,w30,w51],[3,5,7,8,10,6,4,2,37,1,9,50,39,29,149,154,150,120]),([w3,w11,w52,w2,w30,w59],[0,7,57,1,3,78,5,10,2,40,50,22,23,109,44,87,9,169,120,154,124])]
noncomputable def s9_G6x53 : List StP :=[([w104,w3,w1,w52,w2,w58],[0,3,11,25,5,24,7,49,4,28,2,9,39,1,19,88,156,120]),([w104,w3,w1,w2,w13,w58,w51],[0,24,25,7,49,28,2,4,6,1,3,5,82,11,62,66,55,41,133,124]),([w70,w26,w3,w1,w2,w30,w51],[0,21,9,7,3,6,10,22,18,2,1,5,30,36,11,39,57,55,4,130,119,124]),([w561,w3,w1,w2,w30,w51],[3,5,7,8,6,39,1,9,10,17,29,20,21,22,11,31,130,146]),([w562,w3,w1,w2,w30,w51],[3,4,5,7,57,1,29,10,11,21,34,17,25,9,31,130,150,141]),([w563,w3,w1,w2,w30,w51],[3,4,5,6,28,9,25,10,1,17,11,40,150,126,149]),([w226,w3,w1,w52,w2,w30,w399],[0,1,11,5,10,17,13,22,23,4,57,3,42,7,21,87,70,71,78,130,137]),([w133,w3,w1,w2,w30,w51],[0,3,5,6,7,9,31,25,10,39,13,2,1,22,139,146,154,125,133]),([w42,w3,w49,w2,w30,w51],[0,1,5,6,9,2,10,7,3,69,39,42,13,22,141,171,122,120,149]),([w3,w1,w54,w2,w30,w51],[0,3,5,7,8,10,6,39,22,37,1,9,50,4,149,125,164,150,130]),([w3,w49,w2,w53,w30,w51],[1,2,3,4,5,6,7,28,9,69,130,120,133]),([w3,w54,w2,w30,w51],[0,1,2,3,5,7,57,10,6,96,50,130,150,125,171,149])]
noncomputable def s9_G6x54 : List StP :=[([w564,w3,w1,w2,w30,w51],[1,3,7,11,8,4,2,14,16,6,17,18,5,133,125,119,130,149]),([w68,w104,w3,w1,w2,w30],[0,1,3,7,11,19,9,17,28,14,4,10,21,39,34,5,48,133,141]),([w565,w3,w1,w2,w30,w51],[3,4,5,6,17,7,11,31,28,14,20,40,133,134,153]),([w104,w3,w1,w237,w2,w30],[0,1,3,5,9,6,14,7,21,10,28,12,29,17,22,24,48,130,150,125]),([w104,w3,w1,w2,w321,w30],[0,1,3,5,9,4,11,2,7,34,28,10,39,16,24,48,150,135,130]),([w240,w3,w1,w2,w30,w51],[1,3,5,7,31,8,29,4,9,10,39,20,17,23,11,130,131,141]),([w561,w3,w73,w2,w30,w51],[3,5,7,66,39,29,1,9,6,17,20,21,22,10,38,11,31,141,150,152]),([w24,w3,w49,w2,w30,w51],[5,6,17,7,9,8,10,3,31,13,32,33,1,39,141,150,171,125]),([w45,w3,w1,w210,w52,w2,w30],[0,3,4,11,5,9,1,25,35,46,7,21,19,36,23,75,149,120,130]),([w226,w3,w1,w2,w69,w30,w51],[3,4,5,13,29,1,10,21,23,7,38,9,31,175,130]),([w566,w3,w1,w255,w2,w30,w51],[5,6,7,9,10,25,17,40,13,1,3,39,149,119]),([w119,w3,w1,w49,w2,w30,w51],[5,6,7,9,10,25,4,1,3,26,149,138]),([w119,w3,w49,w2,w30,w51],[0,5,6,7,9,69,10,4,1,13,40,33,3,17,141,149,137,179,130,171,120]),([w567,w3,w1,w2,w191,w30,w51],[5,7,10,11,25,39,2,34,1,3,85,81,6,149,144,119]),([w3,w1,w297,w2,w30,w51],[3,4,5,6,7,8,9,10,11,1,149,134,119,125]),([w3,w1,w47,w2,w191,w30,w51],[0,3,4,5,7,11,2,39,1,45,46,48,10,14,29,81,57,34,130,131,134]),([w3,w1,w32,w2,w191,w30,w51],[0,3,10,11,4,2,5,7,39,1,45,18,23,29,81,130,134,122]),([w3,w1,w52,w2,w272,w30,w57],[0,1,2,5,48,57,11,4,17,3,46,7,19,9,10,80,58,161,120]),([w3,w1,w52,w13,w191,w30,w51],[0,7,8,11,4,5,2,34,1,3,87,16,6,101,41,147,141,126,154]),([w3,w1,w74,w2,w75,w30,w51],[1,7,8,10,11,2,4,21,3,6,130,140,124]),([w3,w1,w211,w2,w568,w30,w51],[1,7,8,9,2,5,11,4,17,3,10,6,130,140,147]),([w3,w1,w2,w124,w30,w59],[0,3,5,7,8,4,10,78,29,2,23,37,1,9,142,154,124,126,131,156]),([w3,w1,w2,w272,w191,w30,w51],[5,7,8,37,4,11,2,34,1,3,10,80,6,101,141,169,124,147]),([w3,w1,w2,w80,w30,w51],[3,5,7,8,10,4,2,34,29,37,1,9,50,6,149,154,150,120,125]),([w3,w297,w2,w30,w51],[0,1,2,3,4,5,6,7,100,9,10,11,130,150,171,133,122]),([w3,w49,w2,w30,w51],[0,1,2,3,4,5,6,7,100,9,10,120,171,122,130,149]),([w3,w6,w2,w30,w58,w51],[3,5,21,9,11,4,1,25,29,98,2,10,8,7,49,79,150,159,149]),([w3,w468,w2,w30,w58,w51],[3,5,21,9,11,40,25,39,29,101,2,22,10,66,7,49,150,159,149]),([w3,w416,w195,w2,w30,w51],[3,5,10,6,14,96,1,7,17,28,50,29,20,49,21,57,150,164,146,130]),([w3,w195,w2,w30,w58,w51],[0,3,5,21,10,25,14,29,96,6,2,50,66,1,7,49,39,79,149,159,150]),([w3,w11,w2,w191,w30,w51],[0,1,5,7,57,10,11,2,3,101,32,40,44,39,81,149,154,150])]
noncomputable def s9_G6x55 : List StP :=[([w569,w3,w1,w2,w30,w51],[3,7,10,11,8,4,1,2,5,6,18,14,17,29,133,119,125,130,149]),([w68,w3,w1,w2,w30,w59],[0,3,7,87,10,11,78,28,14,4,37,20,6,2,1,5,50,133,134,131]),([w104,w3,w1,w2,w124,w30],[0,1,3,5,4,2,29,7,9,28,10,39,23,24,11,57,130,141,156,124]),([w570,w3,w1,w2,w30,w51],[3,5,7,8,4,29,1,2,9,10,39,20,34,11,31,130,150,141]),([w88,w3,w1,w2,w30,w51],[0,3,4,5,7,9,31,20,2,28,10,29,61,23,11,131,133,119,125]),([w571,w3,w1,w2,w30,w51],[3,7,9,57,1,2,5,10,34,11,39,22,29,25,17,6,4,130,125,150]),([w572,w3,w1,w2,w30,w51],[3,7,9,57,1,2,5,10,34,11,39,22,25,17,29,4,130,125,150]),([w573,w3,w1,w2,w30,w51],[3,4,5,6,13,25,9,10,17,11,40,1,149,124,151]),([w574,w3,w1,w2,w30,w51],[3,4,5,6,7,57,1,10,21,14,17,37,25,9,31,130,137]),([w575,w3,w1,w2,w30,w51],[3,4,5,6,9,57,1,10,25,17,14,21,149,151,150]),([w576,w3,w1,w2,w30,w51],[3,4,5,6,7,57,1,10,11,21,17,25,9,31,130,150,141]),([w144,w3,w1,w2,w30,w51],[0,3,4,5,6,9,57,1,10,25,11,17,21,149,148,119,125,150]),([w226,w3,w1,w2,w30,w520],[3,4,5,6,7,10,57,1,11,21,17,37,25,38,31,130,148]),([w577,w3,w159,w2,w30,w51],[0,3,5,6,7,57,1,2,39,10,22,9,130,136]),([w28,w3,w1,w255,w2,w30,w51],[5,9,6,10,17,13,3,8,39,23,1,7,26,22,124,149]),([w3,w1,w6,w2,w53,w30,w51],[3,4,5,1,34,7,11,29,13,14,17,48,9,57,149,124,150]),([w3,w1,w468,w2,w53,w30,w51],[3,5,40,34,32,7,11,39,29,28,58,1,48,9,57,149,124,130,133,150]),([w3,w1,w2,w242,w30,w51],[0,3,5,7,8,21,10,4,2,29,22,37,9,23,124,142,154,130,133]),([w3,w195,w2,w53,w30,w51],[0,1,2,3,5,6,96,7,14,28,29,48,10,57,130,120,149,141])]
noncomputable def s9_G6x56 : List StP :=[([w90,w21,w28,w1,w2,w30,w51],[0,1,2,5,3,23,11,4,21,14,54,82,13,22,9,25,6,153,133]),([w68,w134,w1,w2,w30,w51],[0,1,7,11,2,3,4,18,6,14,17,20,34,133,130,153,125]),([w100,w3,w1,w32,w2,w58,w51],[0,3,5,49,39,29,7,20,90,4,2,1,24,18,9,23,11,25]),([w45,w12,w3,w1,w2,w53,w51],[0,1,7,11,25,28,3,5,40,58,8,39,24,49,48,69,6,41,4,124]),([w45,w3,w1,w2,w30,w520,w51],[3,4,5,6,11,1,25,7,21,36,9,133,134,130,150]),([w45,w98,w1,w63,w2,w30,w51],[0,9,3,4,1,11,25,17,10,6,7,21,36,41,151,160,130]),([w138,w3,w1,w2,w30,w51],[0,1,5,6,13,25,9,4,10,17,11,3,124,151,120,130]),([w28,w3,w98,w1,w2,w30,w51],[0,1,9,6,10,21,13,3,8,17,5,7,26,22,11,151,125,130]),([w3,w185,w1,w2,w30,w51],[0,1,3,5,6,7,8,2,10,22,43,9,39,130,125,161]),([w3,w159,w1,w2,w30,w51],[0,1,3,5,6,7,8,39,2,10,22,9,130,136]),([w3,w578,w1,w2,w30,w51],[0,1,3,5,6,7,8,9,10,39,2,141,136,135,133]),([w3,w98,w1,w52,w30,w51],[0,1,3,5,7,8,4,11,6,31,17,23,46,19,101,130,134,126,151]),([w3,w1,w322,w2,w30,w51],[0,1,2,3,4,7,8,5,11,14,29,23,9,6,141,133,142,149,156]),([w3,w1,w52,w2,w30,w579,w51],[1,2,3,4,25,5,11,23,46,7,9,6,130,142,133]),([w3,w1,w52,w2,w30,w419,w51],[1,2,3,4,25,5,11,23,20,7,9,65,29,161,130,132]),([w3,w1,w2,w396,w30,w51],[0,1,2,5,7,8,10,11,4,29,23,3,30,6,139,124,120,133])]
noncomputable def s9_G6x57 : List StP :=[([w90,w44,w28,w3,w1,w2,w51],[1,3,23,51,11,21,13,14,17,20,5,26,22,28,9,54,25,55,31,132]),([w68,w3,w1,w11,w2,w30,w51],[0,7,11,28,14,1,3,40,6,5,17,44,48,39,125,130,153]),([w104,w162,w3,w1,w2,w30,w51],[0,1,3,5,2,10,22,23,39,29,82,7,9,11,57,6,136,130,139]),([w104,w3,w20,w1,w2,w30,w51],[0,1,5,6,31,4,7,9,13,10,16,3,24,11,57,125,119,130]),([w104,w3,w84,w1,w2,w30,w51],[0,1,5,6,4,13,9,10,17,29,3,24,7,85,11,57,137,151,125,179]),([w104,w3,w1,w148,w2,w51],[0,1,3,5,4,2,7,9,29,20,55,28,39,23,10,11,57,141,131,161]),([w21,w3,w1,w74,w30,w51],[0,1,2,7,10,11,8,5,4,13,29,23,3,30,6,139,124,130,133,147]),([w60,w3,w1,w2,w30,w233,w51],[1,3,5,11,31,32,23,35,46,9,14,57,4,130,156]),([w359,w3,w1,w125,w30,w51],[1,3,7,31,5,4,9,95,29,28,20,17,39,23,16,11,6,130,131,141,133]),([w100,w3,w1,w11,w2,w30,w51],[0,5,7,9,29,3,1,28,12,20,17,44,10,11,39,125,130,149,131]),([w100,w3,w1,w148,w2,w30,w51],[1,3,5,4,2,9,23,29,39,20,31,7,11,130,131]),([w199,w3,w1,w32,w2,w30,w51],[0,1,3,9,4,2,5,29,20,21,22,7,48,18,11,53,131,119,133]),([w328,w3,w98,w1,w2,w30,w51],[0,9,1,3,13,25,17,10,6,5,7,21,11,4,151,130,125,134]),([w41,w3,w1,w2,w30,w51,w57],[0,1,2,3,5,32,23,9,10,28,11,29,57,25,41,130]),([w12,w3,w1,w74,w30,w51],[0,1,5,7,8,10,11,2,3,37,39,29,22,23,47,6,41,4,130,140,150,125]),([w292,w84,w1,w2,w30,w51],[0,1,5,6,85,25,3,10,4,17,14,57,22,43,15,39,125,151,137]),([w3,w98,w1,w2,w30,w399,w51],[1,9,17,14,6,13,22,8,3,42,5,7,10,11,102,151,130,125]),([w3,w1,w336,w13,w30,w58,w51],[0,9,4,21,14,29,25,2,6,1,3,5,7,49,62,41,159,133,162]),([w3,w1,w2,w69,w30,w51,w59],[0,3,5,4,13,10,31,23,29,1,7,9,50,139,119,120,126,149]),([w3,w1,w2,w64,w30,w51],[0,1,7,9,39,29,31,34,28,4,10,20,17,12,11,135,120,130,149,141]),([w3,w1,w2,w30,w580,w51],[1,2,3,4,7,8,23,11,6,14,133,130])]
noncomputable def s9_G6x58 : List StP :=[([w90,w3,w1,w480,w2,w30,w51],[1,3,4,2,5,11,57,58,20,21,22,82,7,9,23,132,130]),([w225,w60,w3,w1,w2,w30,w51],[0,1,3,5,11,31,32,23,35,46,24,7,9,14,29,57,4,156,132,142]),([w44,w60,w3,w1,w2,w51],[0,1,3,11,7,23,51,17,14,57,31,4,25,13,20,22,5,18,130,150,156]),([w44,w45,w234,w3,w1,w2,w51],[0,1,23,3,9,7,25,6,8,20,17,5,49,13,18,15,10,37,39,58,124,150]),([w44,w325,w3,w1,w30,w51],[0,1,3,9,23,7,29,17,6,58,31,32,13,37,11,39,16,20,27,18,126,130]),([w44,w176,w3,w1,w2,w30,w51],[1,3,9,14,23,21,22,17,6,5,7,50,25,20,86,126,130,139]),([w104,w60,w3,w1,w52,w2],[0,1,3,5,11,25,4,7,2,24,28,21,82,22,23,39,88,48,9,29,130,141,142,156]),([w104,w60,w3,w1,w2,w30,w51],[0,1,3,5,31,32,29,23,9,39,24,7,11,57,4,142,130,131]),([w104,w41,w3,w1,w2,w30,w51],[0,1,3,5,2,32,9,23,29,10,39,82,7,28,11,57,41,139,163]),([w104,w176,w3,w1,w2,w51],[1,3,5,6,24,7,39,9,25,20,2,28,21,22,29,55,11,57,130,139,149]),([w21,w3,w1,w2,w53,w58,w51],[0,49,11,5,4,7,25,14,13,2,1,3,24,30,48,27,57,62,6,120,133,149]),([w21,w3,w1,w2,w30,w200,w51],[0,7,10,11,8,31,5,4,29,13,1,3,30,6,119,149,120,125]),([w327,w3,w1,w2,w30,w51],[0,1,2,5,13,25,22,11,4,14,23,29,126,150,131,132,156]),([w45,w3,w32,w2,w51,w59],[0,3,7,2,4,1,10,5,69,17,29,13,37,100,9,61,23,131,133]),([w26,w3,w1,w336,w30,w58,w51],[9,14,3,29,21,25,6,39,2,8,1,30,7,49,4,159,130]),([w547,w176,w3,w1,w2,w30,w51],[1,3,9,2,14,23,22,25,20,21,6,5,7,126,139]),([w12,w3,w1,w2,w53,w58,w51],[0,49,11,3,5,7,25,28,58,8,2,39,1,24,48,57,6,41,4,120,149]),([w12,w3,w1,w2,w30,w200,w51],[7,8,10,11,31,3,5,39,29,37,1,6,41,4,149,119,120,126]),([w3,w363,w1,w2,w30,w51],[1,3,7,8,4,5,6,9,31,11,17,10,29,2,141,134,122,119,125,130]),([w3,w1,w74,w30,w473,w51],[1,2,3,4,10,11,23,57,6,25,5,45,7,133,150,130,139,142,177]),([w291,w1,w52,w2,w30,w51],[0,1,2,3,4,7,62,5,11,23,46,9,6,141,126,150,177,156]),([w186,w1,w2,w30,w51,w59],[0,3,7,62,23,4,6,10,31,37,2,1,9,50,133,125,119,130])]
noncomputable def s9_G6x59 : List StP :=[([w68,w45,w3,w1,w2,w51],[0,3,11,4,25,63,1,7,17,28,14,6,8,20,5,49,134,124,133,131]),([w104,w45,w3,w1,w52,w2],[0,3,4,11,25,1,5,24,9,7,17,28,39,49,48,19,120,156]),([w21,w45,w3,w98,w1,w30,w51],[0,9,4,1,14,25,17,6,5,3,7,21,36,23,10,11,62,34,151,125,149]),([w21,w3,w1,w2,w53,w30,w57],[0,1,2,5,4,48,9,11,14,3,30,7,23,10,57,6,133]),([w21,w3,w1,w2,w287,w30,w51],[0,1,2,10,11,7,5,13,23,4,3,30,57,6,119,125,133]),([w21,w1,w139,w2,w30,w51],[0,13,25,9,3,5,21,4,39,29,10,11,2,22,23,1,6,125,159,130]),([w21,w1,w140,w2,w30,w51],[0,7,15,25,3,5,31,4,11,10,29,32,13,23,2,1,77,73,6,125,139]),([w21,w1,w11,w2,w53,w30,w51],[0,1,5,3,4,32,7,11,29,28,17,44,48,9,39,14,57,6,124,130]),([w393,w3,w1,w74,w30,w51],[0,1,2,7,10,11,8,5,4,13,29,23,3,30,6,139,140,130,133,147]),([w100,w45,w3,w1,w2,w51],[0,3,5,4,25,24,1,7,29,9,28,20,17,39,8,49,11,131,150]),([w155,w45,w1,w2,w30,w51],[0,3,4,5,6,9,10,25,1,11,17,7,21,36,151,157,130,139]),([w45,w3,w98,w1,w2,w53,w51],[0,3,4,1,11,25,17,14,7,6,5,24,49,48,27,18,69,124]),([w45,w3,w250,w1,w2,w30,w51],[0,3,10,11,4,6,1,25,17,5,7,21,36,134,130,151,125,149]),([w45,w3,w1,w210,w32,w2,w51],[0,3,4,1,5,25,29,7,9,39,49,68,61,23,10,55,20,131]),([w45,w3,w1,w2,w581,w51],[0,42,5,6,9,4,25,1,10,17,13,14,8,11,7,21,150,124,139]),([w582,w3,w1,w74,w30,w51],[0,1,7,8,10,11,2,3,5,37,39,29,22,23,6,41,4,130,140,150,139]),([w12,w3,w1,w2,w53,w30,w57],[0,1,2,3,5,32,23,9,40,48,10,11,58,7,57,6,41,4,133]),([w12,w3,w1,w2,w287,w30,w51],[1,10,11,2,7,28,3,5,40,22,23,37,57,6,41,4,119,126]),([w3,w84,w98,w1,w2,w30,w51],[0,1,13,25,9,17,10,6,4,3,5,11,151,125,130]),([w3,w93,w1,w2,w30,w51],[0,1,3,7,8,9,4,6,10,31,11,47,5,17,130,125,150,119,122]),([w3,w1,w52,w2,w30,w399,w59],[0,5,78,13,22,8,10,11,4,23,2,1,3,42,7,87,9,119,120])]
noncomputable def s9_G6x60 : List StP :=[([w224,w3,w1,w2,w30,w127],[1,3,7,4,2,11,28,52,34,14,17,58,20,5,9,133,130,134]),([w44,w60,w3,w1,w2,w30,w51],[0,1,3,11,23,31,32,17,14,5,7,9,51,57,6,4,130,132,153,156]),([w104,w45,w3,w311,w1,w2,w51],[5,6,1,24,9,17,7,13,8,3,49,11,39,29,57,25,62,125]),([w104,w162,w3,w1,w2,w51],[1,3,5,2,82,7,39,29,57,28,10,56,8,6,22,23,11,25,130,139,149]),([w104,w176,w3,w1,w2,w30,w51],[0,1,3,5,6,21,9,22,39,29,24,7,10,50,11,25,136,125,130]),([w21,w45,w3,w2,w30,w58,w51],[0,9,11,4,5,1,17,21,25,3,30,49,36,23,10,62,64,6,150,168]),([w320,w3,w1,w52,w30,w51],[0,1,2,7,4,8,5,11,29,13,23,16,52,73,6,139,141,140,119]),([w152,w3,w1,w52,w2,w30,w51],[0,3,4,21,57,2,5,11,46,7,23,14,29,69,142,119,133]),([w45,w3,w159,w1,w2,w30,w51],[0,3,5,6,10,1,8,39,7,21,36,60,9,25,136,141,125,149]),([w45,w3,w1,w2,w53,w496,w51],[3,4,1,7,11,17,18,14,25,5,24,49,48,69,53,6,133,134]),([w45,w3,w1,w2,w53,w415,w51],[3,4,1,45,6,11,18,17,14,25,5,24,7,21,69,133,134]),([w3,w1,w2,w30,w294,w59],[0,3,5,7,8,6,4,10,31,14,37,2,1,9,50,133,125,130]),([w3,w1,w2,w30,w583,w51],[1,2,3,4,7,8,23,10,11,6,5,133,154,148])]
noncomputable def s9_G6x61 : List StP :=[([w44,w45,w3,w1,w2,w53,w51],[0,3,4,1,23,6,11,7,17,14,5,49,48,18,9,25,20,133]),([w44,w45,w3,w1,w2,w127,w51],[0,3,4,1,23,6,7,20,17,14,5,49,18,9,25,150,124]),([w68,w45,w3,w1,w2,w53,w51],[0,3,4,1,7,11,17,18,14,5,49,48,63,25,20,6,133]),([w68,w45,w3,w1,w2,w30,w51],[0,3,11,4,6,1,17,14,25,34,5,7,21,36,63,134,133,124,125,130,151]),([w21,w176,w1,w2,w30,w51],[0,1,15,11,2,4,25,3,5,22,23,39,29,20,21,84,7,6,139,126]),([w21,w1,w61,w2,w30,w51],[0,1,9,11,3,5,7,4,32,17,23,29,10,18,39,20,49,13,6,182,125,130,164]),([w100,w45,w3,w1,w2,w30,w51],[0,3,5,4,9,1,29,10,23,39,25,24,7,21,36,11,131,130,149,135]),([w45,w3,w98,w1,w52,w30,w51],[0,3,4,5,11,6,1,25,35,46,7,21,19,36,23,149,119,130,134]),([w226,w28,w3,w1,w52,w2,w30],[1,11,5,10,21,3,13,23,37,57,35,7,26,22,87,70,75,71,78,136,130,177]),([w37,w3,w1,w2,w30,w51,w57],[1,2,3,5,6,32,9,10,7,48,23,11,57,25,4,135]),([w3,w1,w47,w2,w30,w233,w51],[0,1,2,3,4,5,11,23,46,7,9,14,57,6,156]),([w3,w1,w336,w13,w30,w51],[0,1,7,8,9,31,6,4,14,29,34,10,2,3,5,41,162,159,141,130,133]),([w3,w1,w52,w2,w30,w294],[0,1,2,3,4,7,8,11,5,14,23,65,52,130,153,150]),([w3,w1,w52,w13,w30,w233,w51],[0,1,31,11,4,5,23,57,6,3,7,19,25,101,41,141,161,126,133,132]),([w3,w1,w2,w272,w30,w233,w51],[1,5,6,31,9,57,4,11,3,7,10,80,25,141,125,161]),([w3,w1,w2,w53,w233,w51],[1,2,3,4,5,6,7,11,57,28,25,48,9,20,133,130,149]),([w3,w1,w2,w30,w584,w51],[1,2,3,4,5,6,7,8,14,9,130,133]),([w185,w186,w1,w2,w30,w51],[0,1,7,62,23,6,2,3,10,22,43,9,39,130,125,119,126,133])]
noncomputable def s9_G6x62 : List StP :=[([w224,w104,w3,w49,w2,w30],[0,3,1,7,19,29,17,28,9,4,10,39,21,5,11,69,130,120,133,171]),([w225,w45,w3,w1,w2,w51],[3,4,1,5,6,24,9,7,25,17,28,8,11,20,49,14,29,57,150,134,131]),([w44,w45,w3,w186,w1,w2,w51],[9,1,23,6,10,17,7,13,14,3,49,28,25,62,8,124,150,151,162]),([w68,w28,w3,w1,w2,w30,w51],[0,1,11,2,6,3,13,14,28,17,5,7,26,22,153,130,125,133]),([w104,w45,w26,w3,w1,w2,w51],[0,1,24,3,6,9,25,17,7,18,8,5,30,85,49,11,57,4,124]),([w104,w119,w3,w1,w2,w30,w51],[0,1,5,6,4,7,9,10,29,33,3,17,24,26,11,57,137,133,125,179]),([w104,w3,w1,w148,w2,w30,w51],[0,1,3,5,4,2,9,23,29,39,7,11,55,20,130,131,142]),([w21,w28,w1,w2,w30,w58,w51],[9,5,3,21,11,23,10,39,29,62,1,13,22,25,66,6,4,133,155,168]),([w137,w3,w1,w2,w30,w51],[0,1,2,5,13,25,22,11,4,14,23,29,139,140,153]),([w100,w28,w3,w1,w2,w30,w51],[0,1,5,31,9,3,13,29,23,10,39,82,7,26,22,11,57,135,139]),([w45,w138,w3,w1,w2,w30,w51],[0,5,6,9,4,10,25,1,17,3,13,36,11,62,151,120]),([w26,w3,w1,w336,w30,w51],[1,2,7,9,6,14,25,3,29,32,13,10,39,34,30,4,130,159]),([w28,w3,w578,w1,w2,w30,w51],[0,1,5,9,6,10,21,3,57,23,39,7,13,54,125,133,141]),([w28,w1,w2,w13,w30,w51,w57],[0,1,31,6,3,9,39,54,4,47,5,13,10,11,25,83,41,135,133]),([w162,w3,w159,w1,w2,w30,w51],[0,1,3,5,6,31,22,10,39,23,57,7,11,130,136]),([w585,w3,w1,w2,w30,w58,w51],[3,9,5,11,21,25,39,8,2,1,7,49,23,29,41,4,159,149,130]),([w3,w159,w1,w2,w30,w58,w51],[0,3,5,6,39,10,8,21,29,1,7,49,38,60,9,25,136,130,149]),([w3,w169,w1,w2,w30,w51],[0,1,3,5,6,7,8,31,39,10,17,22,9,130,125,161]),([w3,w250,w1,w2,w30,w51],[0,1,3,7,8,10,11,17,4,6,31,5,130,119,134,125,141]),([w3,w1,w74,w30,w415,w51],[1,2,3,4,10,11,68,8,23,6,5,7,133,124,154,142]),([w3,w1,w2,w244,w30,w51,w59],[0,3,5,6,4,7,10,31,20,2,1,13,9,50,120,119,125]),([w186,w1,w52,w2,w30,w51],[0,1,2,3,4,7,62,23,11,9,65,6,130,126,150,125,156])]
noncomputable def s9_G6x63 : List StP :=[([w90,w3,w1,w2,w581,w51],[1,5,22,51,4,57,11,13,17,14,25,21,23,31,20,7,9,133,119,150]),([w442,w28,w159,w1,w2,w30,w51],[0,1,5,2,10,6,3,26,39,54,22,7,13,67,9,23,32,125,126,150]),([w225,w60,w3,w1,w2,w51],[0,1,3,5,24,7,11,51,31,28,57,25,4,20,17,22,23,14,29,130,150,156]),([w68,w21,w3,w1,w30,w51],[0,1,7,11,31,5,14,4,13,6,29,18,20,17,23,34,3,141,125]),([w68,w12,w3,w1,w30,w51],[0,1,5,7,11,3,6,28,31,40,14,39,29,58,20,22,23,34,4,130,125,141]),([w104,w60,w3,w1,w2,w51],[0,1,3,5,24,7,39,29,31,57,28,25,4,17,82,22,23,88,9,11,20,130,142,141]),([w21,w45,w234,w1,w2,w30,w51],[0,5,15,1,11,25,4,3,17,42,7,21,36,23,10,84,39,29,62,6,126,130,139]),([w21,w28,w1,w2,w53,w30,w51],[0,1,2,5,3,11,23,4,13,14,7,26,22,9,54,6,153,130,133]),([w21,w364,w1,w2,w30,w58,w51],[9,5,21,11,25,29,39,10,8,1,3,49,13,23,6,4,150,119,168]),([w45,w26,w3,w2,w30,w51,w59],[0,1,10,69,31,17,3,6,37,8,2,5,30,7,36,9,50,4,125,130]),([w45,w12,w84,w1,w2,w30,w51],[0,9,5,10,25,1,8,17,4,11,3,40,85,36,23,6,41,151,168]),([w45,w325,w3,w1,w2,w30,w51],[0,3,9,11,1,29,25,17,8,5,7,21,36,15,37,41,4,126,130,119,120]),([w45,w292,w84,w1,w2,w30,w51],[0,5,6,10,1,25,8,4,3,14,43,17,85,36,15,39,149,119,137]),([w45,w3,w363,w1,w2,w30,w51],[0,3,4,5,6,9,1,11,25,7,21,36,10,29,125,150,148,151]),([w45,w3,w1,w480,w2,w30,w51],[3,4,9,11,1,5,8,40,7,21,36,23,10,25,151,130,150]),([w234,w3,w1,w2,w30,w383,w51],[0,1,2,5,6,18,3,9,22,11,16,7,15,10,39,133,125,139]),([w325,w3,w1,w52,w30,w51],[0,1,3,5,7,8,2,11,29,39,17,22,23,16,46,9,41,130,145,119]),([w325,w3,w1,w2,w30,w58,w51],[0,3,9,11,21,29,25,39,16,8,1,5,7,49,50,41,4,149,168,130]),([w3,w98,w1,w63,w2,w30,w51],[0,1,7,8,9,17,10,6,21,3,11,34,130,151,134]),([w3,w1,w2,w69,w51,w57],[0,1,2,3,4,5,9,57,29,13,20,10,23,25,7,48,11,139,135,161,175]),([w3,w1,w2,w398,w30,w51],[0,1,2,3,4,5,6,7,8,14,9,130,125,132]),([w3,w73,w2,w30,w51,w57],[1,2,3,5,6,96,9,25,20,10,39,29,66,7,48,11,139,150,161]),([w98,w1,w63,w2,w30,w51],[0,1,7,25,9,3,4,6,17,10,31,11,41,130,151,160])]
noncomputable def s9_D6 : BTree StP :=(BN (BN (BN (BN (BN (BN (BL s9_G6x0) (BL s9_G6x1)) (BN (BL s9_G6x2) (BL s9_G6x3))) (BN (BN (BL s9_G6x4) (BL s9_G6x5)) (BN (BL s9_G6x6) (BL s9_G6x7)))) (BN (BN (BN (BL s9_G6x8) (BL s9_G6x9)) (BN (BL s9_G6x10) (BL s9_G6x11))) (BN (BN (BL s9_G6x12) (BL s9_G6x13)) (BN (BL s9_G6x14) (BL s9_G6x15))))) (BN (BN (BN (BN (BL s9_G6x16) (BL s9_G6x17)) (BN (BL s9_G6x18) (BL s9_G6x19))) (BN (BN (BL s9_G6x20) (BL s9_G6x21)) (BN (BL s9_G6x22) (BL s9_G6x23)))) (BN (BN (BN (BL s9_G6x24) (BL s9_G6x25)) (BN (BL s9_G6x26) (BL s9_G6x27))) (BN (BN (BL s9_G6x28) (BL s9_G6x29)) (BN (BL s9_G6x30) (BL s9_G6x31)))))) (BN (BN (BN (BN (BN (BL s9_G6x32) (BL s9_G6x33)) (BN (BL s9_G6x34) (BL s9_G6x35))) (BN (BN (BL s9_G6x36) (BL s9_G6x37)) (BN (BL s9_G6x38) (BL s9_G6x39)))) (BN (BN (BN (BL s9_G6x40) (BL s9_G6x41)) (BN (BL s9_G6x42) (BL s9_G6x43))) (BN (BN (BL s9_G6x44) (BL s9_G6x45)) (BN (BL s9_G6x46) (BL s9_G6x47))))) (BN (BN (BN (BN (BL s9_G6x48) (BL s9_G6x49)) (BN (BL s9_G6x50) (BL s9_G6x51))) (BN (BN (BL s9_G6x52) (BL s9_G6x53)) (BN (BL s9_G6x54) (BL s9_G6x55)))) (BN (BN (BN (BL s9_G6x56) (BL s9_G6x57)) (BN (BL s9_G6x58) (BL s9_G6x59))) (BN (BN (BL s9_G6x60) (BL s9_G6x61)) (BN (BL s9_G6x62) (BL s9_G6x63)))))))
set_option maxHeartbeats 0 in theorem s9_C6x0 : K true s9_T s9_t 5 s9_D5 s9_G6x0 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C6x1 : K true s9_T s9_t 5 s9_D5 s9_G6x1 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C6x2 : K true s9_T s9_t 5 s9_D5 s9_G6x2 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C6x3 : K true s9_T s9_t 5 s9_D5 s9_G6x3 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C6x4 : K true s9_T s9_t 5 s9_D5 s9_G6x4 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C6x5 : K true s9_T s9_t 5 s9_D5 s9_G6x5 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C6x6 : K true s9_T s9_t 5 s9_D5 s9_G6x6 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C6x7 : K true s9_T s9_t 5 s9_D5 s9_G6x7 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C6x8 : K true s9_T s9_t 5 s9_D5 s9_G6x8 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C6x9 : K true s9_T s9_t 5 s9_D5 s9_G6x9 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C6x10 : K true s9_T s9_t 5 s9_D5 s9_G6x10 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C6x11 : K true s9_T s9_t 5 s9_D5 s9_G6x11 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C6x12 : K true s9_T s9_t 5 s9_D5 s9_G6x12 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C6x13 : K true s9_T s9_t 5 s9_D5 s9_G6x13 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C6x14 : K true s9_T s9_t 5 s9_D5 s9_G6x14 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C6x15 : K true s9_T s9_t 5 s9_D5 s9_G6x15 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C6x16 : K true s9_T s9_t 5 s9_D5 s9_G6x16 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C6x17 : K true s9_T s9_t 5 s9_D5 s9_G6x17 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C6x18 : K true s9_T s9_t 5 s9_D5 s9_G6x18 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C6x19 : K true s9_T s9_t 5 s9_D5 s9_G6x19 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C6x20 : K true s9_T s9_t 5 s9_D5 s9_G6x20 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C6x21 : K true s9_T s9_t 5 s9_D5 s9_G6x21 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C6x22 : K true s9_T s9_t 5 s9_D5 s9_G6x22 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C6x23 : K true s9_T s9_t 5 s9_D5 s9_G6x23 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C6x24 : K true s9_T s9_t 5 s9_D5 s9_G6x24 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C6x25 : K true s9_T s9_t 5 s9_D5 s9_G6x25 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C6x26 : K true s9_T s9_t 5 s9_D5 s9_G6x26 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C6x27 : K true s9_T s9_t 5 s9_D5 s9_G6x27 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C6x28 : K true s9_T s9_t 5 s9_D5 s9_G6x28 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C6x29 : K true s9_T s9_t 5 s9_D5 s9_G6x29 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C6x30 : K true s9_T s9_t 5 s9_D5 s9_G6x30 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C6x31 : K true s9_T s9_t 5 s9_D5 s9_G6x31 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C6x32 : K true s9_T s9_t 5 s9_D5 s9_G6x32 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C6x33 : K true s9_T s9_t 5 s9_D5 s9_G6x33 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C6x34 : K true s9_T s9_t 5 s9_D5 s9_G6x34 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C6x35 : K true s9_T s9_t 5 s9_D5 s9_G6x35 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C6x36 : K true s9_T s9_t 5 s9_D5 s9_G6x36 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C6x37 : K true s9_T s9_t 5 s9_D5 s9_G6x37 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C6x38 : K true s9_T s9_t 5 s9_D5 s9_G6x38 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C6x39 : K true s9_T s9_t 5 s9_D5 s9_G6x39 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C6x40 : K true s9_T s9_t 5 s9_D5 s9_G6x40 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C6x41 : K true s9_T s9_t 5 s9_D5 s9_G6x41 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C6x42 : K true s9_T s9_t 5 s9_D5 s9_G6x42 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C6x43 : K true s9_T s9_t 5 s9_D5 s9_G6x43 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C6x44 : K true s9_T s9_t 5 s9_D5 s9_G6x44 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C6x45 : K true s9_T s9_t 5 s9_D5 s9_G6x45 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C6x46 : K true s9_T s9_t 5 s9_D5 s9_G6x46 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C6x47 : K true s9_T s9_t 5 s9_D5 s9_G6x47 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C6x48 : K true s9_T s9_t 5 s9_D5 s9_G6x48 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C6x49 : K true s9_T s9_t 5 s9_D5 s9_G6x49 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C6x50 : K true s9_T s9_t 5 s9_D5 s9_G6x50 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C6x51 : K true s9_T s9_t 5 s9_D5 s9_G6x51 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C6x52 : K true s9_T s9_t 5 s9_D5 s9_G6x52 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C6x53 : K true s9_T s9_t 5 s9_D5 s9_G6x53 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C6x54 : K true s9_T s9_t 5 s9_D5 s9_G6x54 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C6x55 : K true s9_T s9_t 5 s9_D5 s9_G6x55 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C6x56 : K true s9_T s9_t 5 s9_D5 s9_G6x56 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C6x57 : K true s9_T s9_t 5 s9_D5 s9_G6x57 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C6x58 : K true s9_T s9_t 5 s9_D5 s9_G6x58 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C6x59 : K true s9_T s9_t 5 s9_D5 s9_G6x59 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C6x60 : K true s9_T s9_t 5 s9_D5 s9_G6x60 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C6x61 : K true s9_T s9_t 5 s9_D5 s9_G6x61 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C6x62 : K true s9_T s9_t 5 s9_D5 s9_G6x62 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C6x63 : K true s9_T s9_t 5 s9_D5 s9_G6x63 = true := by decide +kernel
theorem s9_I6 : LevelNT true s9_T 6 s9_D6 := (LN (LN (LN (LN (LN (LN (LL s9_B s9_W s9_I5 s9_C6x0) (LL s9_B s9_W s9_I5 s9_C6x1)) (LN (LL s9_B s9_W s9_I5 s9_C6x2) (LL s9_B s9_W s9_I5 s9_C6x3))) (LN (LN (LL s9_B s9_W s9_I5 s9_C6x4) (LL s9_B s9_W s9_I5 s9_C6x5)) (LN (LL s9_B s9_W s9_I5 s9_C6x6) (LL s9_B s9_W s9_I5 s9_C6x7)))) (LN (LN (LN (LL s9_B s9_W s9_I5 s9_C6x8) (LL s9_B s9_W s9_I5 s9_C6x9)) (LN (LL s9_B s9_W s9_I5 s9_C6x10) (LL s9_B s9_W s9_I5 s9_C6x11))) (LN (LN (LL s9_B s9_W s9_I5 s9_C6x12) (LL s9_B s9_W s9_I5 s9_C6x13)) (LN (LL s9_B s9_W s9_I5 s9_C6x14) (LL s9_B s9_W s9_I5 s9_C6x15))))) (LN (LN (LN (LN (LL s9_B s9_W s9_I5 s9_C6x16) (LL s9_B s9_W s9_I5 s9_C6x17)) (LN (LL s9_B s9_W s9_I5 s9_C6x18) (LL s9_B s9_W s9_I5 s9_C6x19))) (LN (LN (LL s9_B s9_W s9_I5 s9_C6x20) (LL s9_B s9_W s9_I5 s9_C6x21)) (LN (LL s9_B s9_W s9_I5 s9_C6x22) (LL s9_B s9_W s9_I5 s9_C6x23)))) (LN (LN (LN (LL s9_B s9_W s9_I5 s9_C6x24) (LL s9_B s9_W s9_I5 s9_C6x25)) (LN (LL s9_B s9_W s9_I5 s9_C6x26) (LL s9_B s9_W s9_I5 s9_C6x27))) (LN (LN (LL s9_B s9_W s9_I5 s9_C6x28) (LL s9_B s9_W s9_I5 s9_C6x29)) (LN (LL s9_B s9_W s9_I5 s9_C6x30) (LL s9_B s9_W s9_I5 s9_C6x31)))))) (LN (LN (LN (LN (LN (LL s9_B s9_W s9_I5 s9_C6x32) (LL s9_B s9_W s9_I5 s9_C6x33)) (LN (LL s9_B s9_W s9_I5 s9_C6x34) (LL s9_B s9_W s9_I5 s9_C6x35))) (LN (LN (LL s9_B s9_W s9_I5 s9_C6x36) (LL s9_B s9_W s9_I5 s9_C6x37)) (LN (LL s9_B s9_W s9_I5 s9_C6x38) (LL s9_B s9_W s9_I5 s9_C6x39)))) (LN (LN (LN (LL s9_B s9_W s9_I5 s9_C6x40) (LL s9_B s9_W s9_I5 s9_C6x41)) (LN (LL s9_B s9_W s9_I5 s9_C6x42) (LL s9_B s9_W s9_I5 s9_C6x43))) (LN (LN (LL s9_B s9_W s9_I5 s9_C6x44) (LL s9_B s9_W s9_I5 s9_C6x45)) (LN (LL s9_B s9_W s9_I5 s9_C6x46) (LL s9_B s9_W s9_I5 s9_C6x47))))) (LN (LN (LN (LN (LL s9_B s9_W s9_I5 s9_C6x48) (LL s9_B s9_W s9_I5 s9_C6x49)) (LN (LL s9_B s9_W s9_I5 s9_C6x50) (LL s9_B s9_W s9_I5 s9_C6x51))) (LN (LN (LL s9_B s9_W s9_I5 s9_C6x52) (LL s9_B s9_W s9_I5 s9_C6x53)) (LN (LL s9_B s9_W s9_I5 s9_C6x54) (LL s9_B s9_W s9_I5 s9_C6x55)))) (LN (LN (LN (LL s9_B s9_W s9_I5 s9_C6x56) (LL s9_B s9_W s9_I5 s9_C6x57)) (LN (LL s9_B s9_W s9_I5 s9_C6x58) (LL s9_B s9_W s9_I5 s9_C6x59))) (LN (LN (LL s9_B s9_W s9_I5 s9_C6x60) (LL s9_B s9_W s9_I5 s9_C6x61)) (LN (LL s9_B s9_W s9_I5 s9_C6x62) (LL s9_B s9_W s9_I5 s9_C6x63)))))))
noncomputable def s9_G7x0 : List StP :=[([w90,w442,w3,w1,w2,w30,w51],[0,1,5,2,22,11,6,4,14,25,21,23,20,3,24,7,9,8,54,133,132,138]),([w90,w42,w3,w1,w2,w30,w51],[0,1,5,6,3,11,2,25,39,21,23,14,20,24,7,22,9,57,59,139,146,132,122,141,136]),([w280,w3,w1,w11,w2,w30,w51],[0,5,9,6,1,3,7,14,32,11,29,10,40,18,20,44,21,13,4,125,150,126,138,119,128]),([w104,w281,w3,w1,w2,w30,w51],[0,1,5,6,2,7,9,39,28,10,29,12,3,24,14,25,141,122,135,146,125,150]),([w290,w45,w3,w1,w2,w30,w51],[0,3,9,4,5,11,1,25,34,17,10,29,8,36,18,6,2,149,151,150,129,120]),([w405,w45,w3,w1,w2,w30,w51],[0,3,4,5,6,10,11,1,25,17,8,7,21,36,9,149,120,151,125,130,141,150]),([w45,w3,w1,w2,w13,w30,w51],[0,9,1,25,6,4,10,34,11,17,8,3,5,7,21,36,41,124,125,151,120,150,147]),([w176,w3,w1,w2,w30,w51],[0,1,3,5,6,9,2,14,25,22,21,39,20,37,11,7,125,139,132,146,119]),([w3,w1,w503,w2,w30,w51],[0,3,4,5,6,7,8,9,10,1,11,40,17,119,149,121,122,120]),([w3,w1,w61,w11,w2,w30,w51],[0,5,9,6,14,1,3,7,32,29,10,40,18,11,20,17,44,13,39,125,150,126,146,119,122]),([w3,w1,w73,w2,w30,w51],[0,3,5,7,8,9,6,39,11,10,29,22,1,119,149,128,120,125,150]),([w3,w73,w2,w30,w51],[0,1,2,3,5,7,66,9,6,14,39,22,11,29,119,128])]
noncomputable def s9_G7x1 : List StP :=[([w280,w3,w1,w2,w30,w51],[0,1,2,3,4,5,6,9,11,7,10,18,20,13,122,125,155,121,138]),([w112,w45,w3,w1,w2,w30,w51],[0,3,9,4,1,5,11,25,17,10,22,29,8,21,18,61,23,63,124,151,129,122,142,120]),([w359,w45,w3,w1,w2,w30,w51],[0,3,4,1,25,5,9,10,17,39,23,14,8,7,21,19,36,11,29,124,120,151,150]),([w45,w3,w84,w1,w2,w30,w51],[0,5,6,9,10,25,1,4,17,8,11,3,13,36,125,151,137,120,149]),([w28,w1,w2,w13,w30,w51],[0,1,9,31,6,3,13,4,62,10,11,39,17,34,5,7,26,41,126,125,119,122]),([w586,w1,w2,w30,w51],[1,2,3,4,5,6,7,8,10,11,119,120]),([w3,w1,w61,w2,w30,w51],[0,1,3,5,6,9,7,14,32,17,10,18,11,39,20,49,21,13,125,150,164,128,146,119]),([w3,w1,w587,w30,w51],[1,2,3,4,5,6,7,8,10,11,119,120]),([w3,w1,w2,w30,w471,w51],[0,1,2,3,4,5,6,7,25,11,13,58,9,119,133,138,122,120,130]),([w3,w1,w2,w30,w419,w51],[0,1,2,3,4,5,6,9,11,25,10,20,7,122,125,161,138,119,150])]
noncomputable def s9_G7x2 : List StP :=[([w44,w3,w1,w2,w30,w51,w447],[0,1,3,4,2,7,23,14,6,20,17,13,58,27,9,29,57,133,130,134,139,122]),([w104,w3,w1,w2,w17,w30,w51],[0,3,5,17,7,9,39,28,34,2,10,16,4,40,1,47,24,11,29,57,150,135,120,122]),([w45,w28,w3,w1,w2,w30,w51],[0,5,9,6,10,1,3,8,17,11,23,39,21,13,36,60,22,25,125,151,120,122,136,119]),([w3,w1,w32,w2,w58,w51],[0,3,9,4,5,49,11,2,7,29,25,10,13,39,8,20,1,18,23,124,131,159,129,122])]
noncomputable def s9_G7x3 : List StP :=[([w361,w3,w1,w32,w2,w30,w51],[0,1,3,4,2,11,5,7,14,29,20,13,45,9,25,6,130,131,132,119,126,133,129]),([w224,w28,w3,w1,w2,w30,w51],[0,1,2,3,13,11,29,8,34,39,17,28,5,7,26,19,22,9,126,136,119,122]),([w90,w3,w1,w32,w2,w30,w51],[0,1,3,4,2,5,11,20,14,21,22,29,7,9,23,57,53,55,131,132,122,119,130,126]),([w104,w21,w3,w1,w2,w30,w51],[0,1,2,5,4,7,9,29,13,10,18,23,3,24,30,11,57,6,141,135,140,150,120,124,126,122]),([w104,w12,w3,w1,w2,w30,w51],[0,1,3,5,7,9,2,28,10,29,39,40,22,23,24,11,57,6,41,4,130,135,145,126,150,127]),([w104,w292,w3,w1,w2,w30,w51],[0,1,5,6,3,7,2,10,28,29,22,24,9,39,14,57,67,130,120,135,122]),([w328,w45,w3,w1,w2,w30,w51],[0,5,9,6,3,10,25,1,17,11,32,39,8,13,36,4,149,125,151,150,120,128]),([w427,w3,w1,w32,w2,w30,w51],[0,3,4,9,11,1,5,7,31,29,10,17,13,20,45,23,25,2,130,129,124,151,126,150]),([w427,w3,w1,w2,w30,w51],[0,3,4,9,1,5,7,8,10,34,31,11,17,29,18,6,2,130,124,149,151,120,125,150,123,129]),([w37,w3,w1,w32,w2,w30,w51],[0,1,2,9,3,11,5,7,10,32,29,13,39,20,45,28,6,4,130,119,125,124]),([w37,w3,w1,w2,w30,w51],[0,1,2,9,3,5,6,7,8,10,11,39,22,18,23,4,125,119,130,120]),([w3,w407,w1,w2,w30,w51],[0,1,2,5,6,13,25,9,14,22,37,11,3,125,120,126,119]),([w3,w1,w11,w32,w2,w30,w51],[0,9,1,3,5,7,14,29,13,32,10,40,11,20,17,44,45,18,23,39,126,129,131,119,130,150,122]),([w3,w1,w47,w32,w2,w30,w51],[0,1,2,3,4,11,5,7,14,29,20,13,45,18,9,23,130,131,153,126]),([w3,w1,w47,w2,w30,w51],[0,1,2,3,4,5,7,11,28,14,29,20,23,9,57,6,141,131,153,130,125]),([w3,w1,w32,w2,w30,w51],[0,1,2,3,4,9,11,5,7,10,29,13,20,45,18,23,119,131,129,130,122]),([w3,w1,w148,w2,w30,w51],[0,1,2,3,4,5,9,11,20,23,10,29,7,119,131]),([w3,w1,w336,w2,w30,w58,w51],[0,3,9,4,11,21,25,29,2,10,39,8,1,5,7,49,122,129,159,131,125,130]),([w3,w1,w52,w2,w191,w30,w51],[0,3,7,8,4,5,11,2,39,23,1,46,10,16,120,154,130,126,150]),([w3,w1,w52,w13,w30,w51],[0,1,7,8,31,11,4,6,5,34,23,2,3,19,29,41,119,147,141,120]),([w3,w1,w2,w272,w30,w51],[0,1,5,6,7,8,9,31,4,11,17,37,3,10,80,125,119,141,147,122]),([w3,w1,w2,w30,w588],[1,2,3,4,5,19,48,9,28,10,11,25,119,120])]
noncomputable def s9_G7x4 : List StP :=[([w589,w3,w1,w2,w30],[1,2,7,9,39,52,28,34,10,11,32,25,4,120,119]),([w90,w112,w3,w1,w2,w30,w51],[0,1,3,5,21,11,22,57,4,29,2,14,25,24,18,9,23,51,20,132,142,122,131,143]),([w90,w3,w1,w2,w13,w30,w51],[0,1,11,57,21,6,4,20,14,2,25,34,3,5,24,7,9,41,147,132,125,133,143]),([w44,w360,w1,w2,w30,w51],[0,1,9,2,3,4,14,23,7,6,17,13,10,11,20,5,27,18,119,122,130,133,157]),([w60,w3,w1,w2,w30,w51],[0,1,3,5,11,31,4,57,23,29,22,14,25,17,24,7,9,132,142,119,125,120]),([w28,w3,w1,w32,w2,w30,w51],[0,1,2,9,3,5,11,10,13,39,29,7,26,22,28,23,74,119,126,136,122,131,130]),([w41,w3,w1,w2,w30,w51],[0,1,2,3,5,9,28,32,10,23,11,29,8,39,7,41,126,163,119,120]),([w3,w222,w1,w2,w30,w51],[0,1,2,7,8,9,29,34,11,37,3,15,10,126,120,119,122]),([w3,w1,w275,w2,w30,w51],[0,1,3,5,9,31,34,32,18,10,11,57,4,17,29,7,124,142,164,150,125,129]),([w3,w1,w125,w2,w30,w51],[0,1,2,3,4,7,9,11,28,29,10,16,20,5,130,131,135,122,125,119]),([w3,w1,w2,w53,w30,w200,w51],[0,3,5,6,4,7,11,31,28,39,14,29,2,1,48,10,25,133,120,153,130,122]),([w3,w1,w2,w53,w30,w58,w51],[0,3,5,6,4,21,11,2,39,14,29,1,7,49,9,25,133,120,122,153,159,125,130]),([w222,w1,w2,w30,w51],[0,1,2,3,4,7,8,15,29,34,11,37,120,126,119]),([w1,w11,w2,w13,w30,w51],[0,7,25,9,1,4,3,6,11,32,44,10,14,41,5,17,79,125,119,147,120])]
noncomputable def s9_G7x5 : List StP :=[([w427,w45,w3,w1,w2,w30,w51],[0,3,4,9,11,5,1,25,34,17,10,29,8,7,21,36,6,149,124,150,151,125,130,123,129]),([w405,w3,w1,w2,w30,w51],[0,3,4,5,6,1,7,8,10,11,17,21,9,57,31,120,130,141,119,125,150]),([w45,w175,w3,w1,w2,w30,w51],[0,5,9,6,1,25,11,4,17,8,10,34,3,7,21,36,151,121,125,138,141,149]),([w45,w42,w3,w1,w2,w30,w51],[0,5,6,9,10,1,3,25,17,11,39,42,7,21,22,61,8,151,128,125,122,146,141]),([w45,w3,w1,w2,w53,w51],[0,3,4,5,6,1,7,11,25,17,28,14,8,24,49,48,69,120,149]),([w212,w1,w2,w30,w51],[0,33,2,3,4,5,6,7,25,15,10,75,120,126]),([w3,w20,w1,w2,w30,w51],[0,1,5,6,7,8,9,31,10,4,11,40,3,124,119,147,125,122]),([w3,w84,w1,w2,w30,w51],[0,1,5,6,13,25,9,10,17,4,11,3,125,126,137,121]),([w3,w1,w434,w2,w30,w51],[0,3,4,5,18,9,8,29,10,21,34,11,31,1,124,119,142,129,150]),([w3,w1,w435,w2,w30,w51],[0,3,4,5,7,8,9,10,31,34,14,1,29,64,124,119,120,122])]
noncomputable def s9_G7x6 : List StP :=[([w442,w28,w1,w2,w30,w51],[0,1,2,5,9,11,22,6,4,3,26,62,10,39,23,7,13,119,125,133,150]),([w590,w3,w1,w2,w30,w51],[0,7,9,8,1,3,5,6,14,31,18,39,40,22,10,11,17,29,4,126,125,144,130,122]),([w328,w3,w1,w2,w30,w51],[0,5,9,6,1,3,13,25,10,17,11,39,22,7,21,4,125,126,136,119,120,150,128]),([w556,w3,w1,w2,w30,w51],[0,5,7,8,6,1,3,9,10,17,11,29,20,32,21,39,14,31,125,126,120,122]),([w432,w3,w1,w2,w30,w51],[0,3,4,5,6,7,9,57,21,10,11,25,31,1,124,119,147,150,122]),([w45,w3,w1,w32,w2,w30,w51],[0,3,4,9,11,1,5,17,10,29,45,7,21,36,23,25,124,129,122,131,151,130,125,126,119]),([w174,w3,w1,w2,w30,w51],[0,3,4,5,6,13,25,9,10,17,11,1,125,122,126,137,120]),([w364,w3,w1,w2,w30,w51],[0,1,2,5,6,13,25,9,10,39,11,3,125,126,122,136,119]),([w212,w3,w1,w2,w30,w51],[0,1,2,5,6,7,9,25,10,13,11,3,125,120,126,122]),([w3,w1,w139,w2,w30,w51],[0,3,5,6,13,25,9,10,39,21,11,2,22,1,125,159,136,150,120]),([w3,w1,w140,w2,w30,w51],[0,3,5,6,7,8,9,10,31,11,32,2,1,39,77,125,120,126,150,122]),([w3,w1,w74,w30,w51],[0,1,2,3,4,5,6,7,8,10,11,120]),([w3,w1,w2,w53,w30,w482,w51],[0,1,5,6,2,7,11,32,28,14,17,4,3,48,9,57,133,141,119,125]),([w3,w1,w2,w53,w30,w399,w51],[0,1,5,6,2,22,11,4,13,14,17,28,3,42,7,9,57,133,153,125,150,120,130,122])]
noncomputable def s9_G7x7 : List StP :=[([w224,w3,w1,w32,w2,w30,w51],[0,1,3,4,2,7,11,29,17,20,13,16,5,18,9,6,52,53,130,131,119,122]),([w90,w28,w3,w1,w2,w30,w51],[0,1,5,2,3,11,23,57,6,39,21,14,8,13,22,9,54,25,56,136,132,122,125,119]),([w442,w45,w3,w1,w2,w30,w51],[0,5,9,6,1,22,11,4,17,25,10,3,7,21,8,60,61,150,151,133,120,125,141]),([w425,w3,w1,w2,w30,w58,w51],[0,3,9,4,21,25,29,11,2,10,39,8,5,17,49,18,124,122,159,120,129,142]),([w470,w45,w3,w1,w2,w30,w51],[0,5,6,9,10,3,25,1,17,11,32,39,8,7,21,36,4,149,151,125,150]),([w197,w3,w1,w2,w30,w51],[0,1,2,5,6,3,7,8,9,39,11,22,37,14,10,25,32,126,125,130,136,119]),([w28,w3,w1,w2,w30,w51],[0,1,2,5,9,6,10,13,3,8,23,11,39,7,26,22,126,125,122,136,119]),([w162,w3,w1,w2,w30,w51],[0,1,2,3,5,10,11,6,57,22,23,39,8,7,119,136,125]),([w3,w1,w487,w2,w30,w51],[0,1,2,3,5,9,34,32,13,10,11,57,39,29,7,125,119,136,150]),([w3,w1,w52,w2,w30,w233,w51],[0,1,2,3,4,5,11,57,23,25,46,7,9,6,161,130,148,150,156,126,120,122])]
noncomputable def s9_G7x8 : List StP :=[([w104,w22,w3,w1,w2,w30,w51],[0,3,4,1,5,7,9,28,10,16,31,39,34,35,17,24,11,29,57,130,150,124,135,125,122]),([w21,w3,w1,w2,w30,w51,w59],[0,7,8,5,4,10,31,29,13,37,23,2,1,3,30,9,50,6,139,124,120,119,126,133]),([w12,w3,w1,w2,w30,w51,w59],[0,7,8,3,5,10,31,37,29,39,22,23,2,1,9,50,6,41,4,139,154,145,126,133])]
noncomputable def s9_G7x9 : List StP :=[([w44,w3,w1,w255,w2,w30,w51],[0,3,9,4,17,7,23,14,6,10,40,13,11,20,1,5,27,25,150,123,151,122,134,126,130]),([w104,w3,w1,w49,w2,w30,w51],[0,3,5,6,4,7,9,10,28,39,29,1,24,25,150,120,122,135,130]),([w477,w3,w1,w52,w2,w30,w51],[0,3,4,7,57,1,5,11,31,17,23,25,46,10,16,2,141,120,124,150]),([w26,w3,w1,w2,w53,w30,w51],[0,1,2,3,6,7,11,14,32,18,13,39,34,5,30,48,9,57,4,130,153,125,132]),([w26,w3,w1,w2,w30,w58,w51],[0,9,3,6,21,14,25,2,39,8,11,22,10,34,1,5,30,7,49,4,125,159,130,144]),([w234,w3,w1,w2,w53,w30,w51],[0,1,2,5,6,3,7,11,28,29,22,58,9,75,39,14,57,130,120,119,125,133]),([w234,w3,w1,w2,w30,w58,w51],[0,5,3,9,21,25,29,11,2,8,6,22,37,1,7,49,15,10,39,125,120,119,122,130,124])]
noncomputable def s9_G7x10 : List StP :=[([w44,w22,w3,w1,w2,w30,w51],[0,3,9,4,1,7,11,23,31,14,34,13,10,20,5,17,18,63,6,64,150,124,119,130,122,129]),([w44,w226,w3,w1,w2,w30,w51],[0,3,4,1,10,7,23,6,17,20,21,13,37,5,38,27,18,9,31,150,134,130,125,141,122]),([w22,w3,w1,w52,w2,w30,w51],[0,3,4,7,57,1,11,5,31,23,25,35,17,46,9,16,130,124,120,119,150]),([w226,w3,w1,w2,w53,w30],[0,3,4,5,6,1,11,7,10,21,28,14,17,37,24,48,38,31,120,130,141,150,122]),([w3,w1,w2,w53,w30,w59],[0,3,5,6,4,7,31,11,10,14,28,37,2,1,24,48,9,50,120,133,122]),([w3,w1,w2,w30,w198,w51],[0,1,2,3,4,5,6,7,8,11,14,9,120,130,133,119,125,141,122]),([w3,w1,w2,w30,w415,w51,w59],[0,3,4,18,23,10,31,8,6,37,2,1,5,45,7,9,50,133,124,154,120,126])]
noncomputable def s9_G7x11 : List StP :=[([w44,w112,w3,w1,w30,w51],[0,1,3,9,31,14,32,5,23,6,27,63,29,17,10,39,7,18,119,122,124,150]),([w104,w3,w1,w2,w53,w30],[0,1,3,5,6,4,2,11,7,9,14,28,10,39,29,24,48,122,130,120,141,150]),([w45,w3,w1,w2,w30,w399,w51],[0,5,6,9,14,1,22,4,17,8,10,11,3,42,21,13,36,25,150,125,137,151,121]),([w45,w3,w2,w30,w58,w51],[0,3,5,9,11,4,6,1,17,21,25,2,10,39,29,8,49,36,122,149,120]),([w197,w3,w1,w2,w53,w30,w51],[0,1,2,5,6,3,7,11,28,39,14,22,48,9,57,32,130,125,141,136,119]),([w28,w3,w1,w2,w53,w30,w51],[0,1,2,5,6,3,11,13,39,23,14,28,7,26,22,9,57,136,153,133,125,130,122,119,120]),([w364,w3,w1,w2,w30,w58,w51],[0,5,9,6,21,25,39,10,11,8,29,2,1,3,49,13,125,122,159,120,136]),([w3,w311,w1,w2,w30,w51],[0,1,2,5,6,7,8,9,10,39,11,12,3,126,125,122,119,141,136]),([w3,w1,w2,w244,w30,w51],[0,1,2,3,4,5,6,9,11,7,10,20,13,119,124,120])]
noncomputable def s9_G7x12 : List StP :=[([w224,w3,w1,w2,w30,w399,w51],[0,1,13,22,17,11,29,34,8,4,31,28,3,42,5,7,19,9,133,126,137,119]),([w21,w3,w1,w2,w30,w51,w57],[0,1,2,5,4,9,57,29,20,10,23,25,3,30,7,48,11,6,139,140,161,122,126,141]),([w28,w3,w1,w2,w30,w58,w51],[0,5,9,3,21,6,14,39,8,10,23,29,2,11,1,13,60,22,25,66,125,122,120,159,136,128]),([w28,w1,w2,w30,w399,w51],[1,5,9,6,2,3,22,4,13,8,39,10,11,17,23,14,42,26,126,122,125,119]),([w12,w3,w1,w2,w30,w51,w57],[0,1,2,3,5,9,57,20,10,29,39,40,22,23,25,7,48,11,6,41,4,139,161,145,126,130,133]),([w3,w1,w336,w2,w30,w51],[0,1,2,3,4,7,8,9,11,29,10,5,130,129,159,122,131,125])]
noncomputable def s9_G7x13 : List StP :=[([w21,w226,w3,w1,w2,w30,w51],[0,7,1,10,5,4,57,17,29,13,21,37,23,25,3,30,38,9,31,6,141,124,140,119,126,150]),([w217,w3,w1,w2,w53,w30,w51],[0,1,3,31,4,5,7,11,29,28,14,32,17,23,48,9,57,6,141,153,142]),([w112,w3,w1,w2,w53,w30,w51],[0,1,3,31,4,5,11,18,29,22,14,17,28,7,27,9,23,57,153,142,122,120,130,133]),([w359,w3,w1,w2,w53,w30,w51],[0,1,3,31,4,5,7,14,28,39,17,23,58,9,11,52,29,57,130,120,153,133]),([w3,w1,w32,w2,w43,w30,w51],[0,1,9,2,14,5,7,4,13,29,17,10,11,20,3,45,28,6,126,119,125,131,130,122]),([w3,w1,w32,w2,w135,w30,w51],[0,3,9,4,11,2,5,7,29,10,39,13,20,1,45,23,25,129,159,130,150,131,126]),([w3,w1,w2,w43,w30,w51],[0,1,5,6,7,8,9,31,14,4,17,10,11,3,125,119,120]),([w3,w1,w2,w13,w53,w30,w51],[0,1,31,6,4,7,11,28,14,17,34,3,5,48,9,57,41,153,147,130,133,141,120,125,135]),([w3,w1,w2,w135,w30,w51],[0,3,5,7,8,9,4,29,2,11,10,39,34,1,149,124,129,159,150,120,125,122]),([w3,w1,w2,w30,w449,w51],[0,1,2,3,4,9,23,29,11,18,10,28,6,7,120,122,135,125])]
noncomputable def s9_G7x14 : List StP :=[([w112,w3,w1,w2,w30,w58,w51],[0,3,9,5,21,4,11,2,29,25,22,10,39,8,1,18,23,63,66,124,122,159,120,129,142]),([w359,w3,w1,w2,w30,w58,w51],[0,3,5,9,21,25,39,14,31,4,23,2,10,8,1,7,49,19,11,29,124,120,159,122]),([w405,w3,w1,w2,w53,w30,w51],[0,3,4,5,6,1,7,11,21,28,14,17,48,10,25,31,130,120,141]),([w45,w3,w1,w2,w53,w30,w51],[0,3,4,5,6,1,11,17,14,7,21,36,9,25,120,122,151,153,125,130,133]),([w3,w1,w32,w30,w415,w51],[0,1,2,3,4,9,11,5,45,23,6,74,10,29,53,7,18,119,133,150,124,122]),([w3,w1,w2,w13,w30,w58,w51],[0,9,21,25,6,4,11,2,10,8,34,1,3,5,7,49,41,124,125,122,159,147,120]),([w3,w1,w2,w418,w30,w51],[0,1,2,3,4,5,9,34,11,7,10,13,29,20,18,119,150,131,129])]
noncomputable def s9_G7x15 : List StP :=[([w90,w3,w1,w2,w30,w399,w51],[0,1,5,6,22,11,4,2,14,57,17,21,23,8,3,13,9,59,25,56,133,137,132,125,136]),([w45,w3,w1,w32,w2,w51],[0,3,4,9,1,7,5,25,11,17,10,29,13,8,20,49,61,23,68,124,129,151,131,123]),([w234,w3,w1,w32,w2,w30,w51],[0,1,2,3,9,5,7,11,29,20,13,22,37,45,18,15,23,10,39,130,126,131,119,122]),([w42,w3,w1,w2,w30,w58,w51],[0,5,9,6,14,21,3,39,25,2,29,10,11,1,42,7,49,22,8,159,122,128,146,125,141]),([w475,w3,w1,w2,w30,w58,w51],[0,5,9,6,14,21,25,39,8,2,29,10,11,3,17,7,49,159,122,128,146,125,141]),([w3,w1,w591,w2,w30,w51],[0,1,2,3,5,7,8,34,32,9,11,29,10,125,119,120,122]),([w3,w1,w32,w2,w30,w399,w51],[0,1,9,2,14,5,22,4,13,29,17,10,11,3,42,7,74,28,23,126,122,137,119,150,131,130]),([w3,w1,w2,w30,w592,w51],[0,3,4,5,6,17,9,31,14,13,57,10,11,7,125,119,133,120]),([w3,w1,w2,w30,w482,w51],[0,1,5,6,7,8,9,2,14,32,17,4,37,11,3,125,126,133,119,120]),([w3,w1,w2,w30,w399,w51],[0,1,5,6,9,2,14,13,22,8,4,17,10,11,3,42,7,125,119,133,120])]
noncomputable def s9_G7x16 : List StP :=[([w442,w3,w1,w2,w53,w30,w51],[0,1,2,5,6,22,11,4,7,14,18,3,48,26,13,9,25,133,141,153,120]),([w463,w3,w1,w2,w53,w30,w51],[0,1,2,5,6,7,11,32,28,14,4,3,48,10,25,133,141,153,120,125]),([w226,w12,w3,w1,w2,w30,w51],[0,7,57,1,10,3,5,39,29,40,37,21,22,23,25,38,9,31,6,41,4,130,145,152,126,150]),([w114,w3,w1,w2,w53,w30,w51],[0,1,5,6,2,3,7,11,28,39,14,22,48,10,25,32,130,153,146,120,125]),([w42,w3,w1,w2,w53,w30,w51],[0,1,5,6,2,3,11,7,39,14,18,42,48,13,22,9,25,141,153,120,125,122,139]),([w3,w1,w2,w69,w30,w51],[0,1,2,3,4,5,9,11,13,23,10,29,7,119,124,120]),([w3,w1,w2,w30,w593,w51],[0,5,9,6,1,2,14,3,4,13,25,29,10,11,17,7,39,126,125,122,120])]
noncomputable def s9_G7x17 : List StP :=[([w104,w3,w49,w2,w30,w51],[0,3,5,6,4,1,2,7,9,28,10,39,29,24,25,122,130,120,141,150]),([w24,w3,w1,w2,w53,w30,w51],[0,5,6,3,17,7,11,31,32,28,14,33,1,48,9,39,57,141,120,153,125,133]),([w42,w1,w2,w30,w399,w51],[0,1,5,6,9,14,2,3,22,4,42,39,76,17,10,11,59,7,13,119,122,125,150]),([w3,w186,w1,w2,w30,w51],[0,1,2,7,8,9,23,6,10,11,3,126,125,119,122,120]),([w3,w1,w466,w2,w30,w51],[0,1,3,5,7,8,31,34,39,9,14,4,17,10,124,120,165,125,122]),([w3,w1,w11,w2,w53,w30,w51],[0,5,6,1,3,7,11,32,28,14,29,40,17,44,48,9,39,57,120,126,153,130,133,150]),([w3,w1,w47,w2,w53,w30,w51],[0,1,2,3,4,5,7,11,28,14,29,23,48,20,6,141,130,131,119]),([w3,w1,w32,w2,w53,w30,w51],[0,1,2,3,4,5,11,7,14,29,13,45,48,18,9,23,20,130,119,131,122,153,120,126]),([w3,w1,w2,w53,w30,w51],[0,1,2,3,4,5,6,7,11,28,14,48,9,57,120,153,130,122,125,133]),([w3,w1,w2,w53,w30,w57],[0,1,2,3,4,5,6,48,9,11,10,14,7,57,120,122,133]),([w3,w1,w2,w96,w30,w51],[0,1,2,3,4,5,6,11,18,14,28,7,9,120,153,133,125]),([w3,w1,w2,w594,w30,w51],[1,2,3,4,5,6,10,11,13,28,7,120,119]),([w3,w1,w2,w506,w30,w51],[0,1,2,3,4,5,6,9,11,7,18,37,14,13,120,126,153,133,141]),([w3,w1,w2,w287,w30,w51],[0,1,2,3,4,5,6,10,11,7,28,57,120,133,119,125]),([w3,w1,w2,w595,w30,w51],[1,2,3,4,5,6,9,11,7,10,13,18,120,119]),([w3,w1,w2,w30,w127,w51],[0,1,2,3,4,5,6,7,14,20,28,58,9,130,133,153,122,134,125,120]),([w3,w1,w2,w30,w453,w51],[0,1,2,3,4,5,6,9,14,20,10,7,119,122,134]),([w186,w1,w2,w30,w51],[0,1,2,3,4,7,62,9,23,6,10,11,125,119,122,126])]
noncomputable def s9_G7x18 : List StP :=[([w44,w3,w1,w32,w30,w51],[0,1,3,9,14,2,4,5,7,23,6,29,17,13,10,20,45,27,122,130,119,133,150,158]),([w234,w176,w3,w1,w2,w30,w51],[1,5,6,2,3,9,25,11,22,21,29,20,37,7,15,39,14,139,125,126,122]),([w234,w1,w2,w13,w30,w51],[0,1,7,25,31,6,3,15,4,11,17,22,37,34,5,10,75,41,126,125,147,130,119,120]),([w3,w1,w32,w2,w30,w58,w51],[0,3,9,4,11,21,5,2,29,10,39,1,45,7,49,23,25,122,124,129,131,159,125,126,130]),([w3,w1,w32,w2,w30,w51,w596],[0,1,2,5,7,9,39,11,4,29,13,17,37,12,20,3,43,45,18,23,10,126,131,133,130,122]),([w3,w1,w2,w53,w58,w51],[0,3,5,6,4,49,11,7,2,28,25,14,39,29,8,1,24,48,57,120,133,122]),([w3,w1,w2,w30,w200,w51],[0,3,5,7,8,10,11,6,39,31,29,4,2,1,120,133,119,125]),([w3,w11,w2,w30,w58,w51],[0,5,9,14,1,25,3,21,29,6,32,2,40,11,66,44,7,49,39,149,159,120,150,168,119])]
noncomputable def s9_G7x19 : List StP :=[([w224,w104,w3,w1,w2,w30],[0,1,3,7,19,16,17,28,11,9,4,10,21,39,5,48,14,120,135,130,133]),([w597,w22,w3,w1,w2,w30,w51],[0,3,9,4,7,8,10,5,1,34,14,31,11,35,18,6,2,130,124,119,129,125]),([w44,w3,w1,w52,w2,w30,w51],[0,1,3,4,2,7,11,23,17,20,13,5,27,18,9,6,65,130,119,120,122,124,150,156]),([w104,w3,w1,w2,w391,w30,w51],[0,1,3,4,2,7,9,29,28,10,39,16,5,24,14,57,130,135,122,124,120]),([w598,w3,w1,w2,w30,w51],[0,1,2,5,22,9,39,6,11,7,10,29,18,4,13,120,126,122,119]),([w3,w1,w2,w141,w30],[0,1,2,3,4,5,6,7,8,9,10,11,119,124])]
noncomputable def s9_G7x20 : List StP :=[([w599,w3,w1,w2,w30,w51],[0,1,5,6,2,3,4,7,8,9,10,11,29,39,14,25,125,126,122,120]),([w45,w26,w3,w1,w2,w30,w51],[0,9,1,25,3,6,10,17,8,11,34,39,22,5,30,7,21,36,4,125,151,130,144]),([w45,w234,w3,w1,w2,w30,w51],[0,5,6,1,25,3,9,11,8,17,29,37,22,7,21,36,15,10,39,125,120,119,130,150,124]),([w226,w3,w1,w2,w30,w415,w51],[0,3,4,1,10,18,23,6,21,57,17,37,25,5,45,7,38,9,31,150,148,152]),([w282,w3,w1,w2,w30,w51],[0,1,2,7,25,3,5,6,9,32,11,13,37,39,10,29,4,125,119,130,144,122]),([w26,w3,w1,w52,w30,w51],[0,1,2,7,25,3,5,11,6,32,13,23,39,34,46,19,4,73,119,144,130]),([w3,w1,w2,w124,w30],[0,1,2,3,4,5,7,8,9,11,10,29,23,119,124])]
noncomputable def s9_G7x21 : List StP :=[([w44,w3,w1,w2,w30,w51,w59],[0,3,7,23,10,31,4,6,20,13,37,2,1,5,27,18,9,50,150,134,119,154,125,126,130,122,131]),([w464,w3,w1,w2,w30,w51],[0,1,2,22,9,23,7,11,4,6,10,20,3,5,26,13,27,119,122,124,150,120]),([w477,w22,w3,w1,w2,w30,w51],[0,3,4,7,57,10,11,1,5,31,34,25,35,17,9,150,120,124,119,125]),([w234,w3,w1,w2,w30,w419,w51],[0,1,2,5,6,3,9,25,11,22,29,20,37,7,15,10,32,139,125,126]),([w476,w3,w1,w2,w30,w51],[0,1,2,3,5,7,25,32,29,9,13,23,37,39,58,10,41,126,145,130,119,122])]
noncomputable def s9_G7x22 : List StP :=[([w90,w104,w3,w1,w2,w30],[0,1,3,5,21,6,11,22,9,24,14,56,10,39,23,17,29,4,7,25,120,122]),([w90,w26,w3,w1,w2,w30,w51],[0,1,2,3,6,11,57,14,25,22,21,39,20,34,5,24,30,7,9,4,144,132,125,130,133]),([w600,w3,w1,w2,w30,w51],[0,1,9,2,3,4,7,8,23,14,6,17,10,11,5,18,125,119,122,120]),([w225,w3,w1,w52,w2,w30,w51],[0,1,3,4,2,7,5,11,28,20,23,46,9,57,6,141,134,130,150,119,120,122,156]),([w104,w3,w1,w52,w2,w30,w51],[0,1,3,4,2,5,7,28,39,23,9,65,11,29,57,55,141,120,119,122,130]),([w234,w3,w1,w2,w30,w51],[0,1,2,5,7,25,6,3,9,11,29,13,22,37,15,10,39,125,119,120,122]),([w601,w3,w1,w2,w30,w51],[1,2,5,13,25,9,6,10,3,23,11,22,125,120,126,122,119]),([w3,w1,w2,w30,w198,w58,w51],[0,3,5,6,4,21,25,11,2,39,14,29,8,1,7,49,9,133,120,122,159,125,130,141,149])]
noncomputable def s9_G7x23 : List StP :=[([w112,w3,w1,w2,w30,w51,w59],[0,3,5,18,10,31,8,4,2,29,22,37,1,7,27,9,23,50,124,142,154,126,133,122,131]),([w226,w42,w3,w1,w2,w30,w51],[0,5,6,1,10,3,7,39,25,37,17,20,21,42,38,13,22,9,31,141,146,152,125,150]),([w226,w3,w1,w52,w2,w30],[0,3,4,7,57,1,11,5,10,17,21,23,37,25,29,31,70,71,120,152,130,141]),([w302,w1,w2,w30,w51],[3,4,5,6,17,7,8,10,31,14,37,119,120]),([w3,w1,w52,w2,w53,w30,w51],[0,1,2,3,4,5,7,11,28,23,46,48,14,29,57,141,120,119,122,130]),([w3,w1,w52,w2,w30,w58,w51],[0,3,4,5,11,21,25,2,39,23,8,1,46,7,49,9,29,120,159,122,130,125,126,156,119]),([w3,w1,w2,w13,w30,w51,w59],[0,7,8,10,31,6,4,2,37,34,1,3,5,9,50,41,124,147,125,154,133])]
noncomputable def s9_G7x24 : List StP :=[([w44,w3,w1,w2,w53,w30,w51],[0,1,3,4,2,23,11,6,7,14,17,13,5,48,27,18,9,20,133,130,120,141]),([w44,w3,w1,w2,w30,w127,w51],[0,1,3,4,2,7,23,14,6,20,17,13,58,5,27,18,9,133,130,122,134,141]),([w68,w3,w1,w2,w53,w30,w51],[0,1,3,4,2,7,11,6,28,14,17,34,5,48,20,133,130,141,119,120]),([w22,w3,w1,w32,w2,w30,w51],[0,3,4,9,11,1,7,5,31,10,13,16,20,35,17,45,18,23,29,124,130,119,122,129]),([w45,w3,w2,w30,w51,w59],[0,3,5,6,1,4,10,69,31,17,37,8,2,7,36,9,50,120,150,122]),([w226,w3,w1,w32,w2,w30,w51],[0,3,4,1,10,5,7,29,20,21,17,13,37,45,38,18,9,23,31,130,131,152,125,150]),([w28,w3,w1,w2,w30,w51,w59],[0,5,3,13,10,31,8,6,37,39,23,2,1,7,26,22,9,50,125,136,119,154,133,122]),([w3,w1,w52,w2,w30,w399,w51],[0,1,2,5,11,13,22,8,4,23,17,3,42,46,7,9,29,126,137,150,141,156,119,120])]
noncomputable def s9_G7x25 : List StP :=[([w22,w28,w3,w1,w2,w30,w51],[0,9,1,5,3,13,10,31,57,34,23,11,39,8,35,17,7,26,22,29,126,136,119,124,130,122,125]),([w226,w28,w3,w1,w2,w30,w51],[0,5,6,1,10,3,13,21,39,57,37,23,17,8,7,38,26,22,9,31,125,136,152,130,150,122]),([w3,w1,w32,w2,w30,w51,w59],[0,3,4,5,7,10,31,20,2,29,13,37,1,45,18,9,23,50,131,154,133,119,125,130,126,122]),([w3,w11,w2,w30,w51,w59],[0,5,7,57,1,10,3,31,6,32,40,29,50,2,44,9,39,78,120,169,150,119,139])]
noncomputable def s9_G7x26 : List StP :=[([w602,w3,w1,w30,w51],[3,4,35,5,6,7,19,8,31,10,40,52,20,119,120]),([w26,w3,w1,w32,w30,w51],[0,1,2,9,14,3,5,7,6,32,29,13,10,39,20,34,45,18,4,72,119,130,162,122]),([w3,w1,w2,w30,w581,w51],[0,1,5,6,22,9,2,14,13,4,17,10,11,3,42,7,119,122,124,150,120]),([w3,w1,w2,w30,w294,w51],[0,1,2,3,4,5,6,7,8,14,9,125,130,133,153,122,120]),([w3,w1,w2,w30,w521,w51],[0,1,2,3,4,5,6,9,14,57,10,8,7,119,122,137])]
noncomputable def s9_G7x27 : List StP :=[([w442,w3,w1,w2,w30,w51,w59],[0,5,7,22,10,31,25,6,4,37,2,1,3,26,13,9,50,133,154,138]),([w104,w3,w1,w2,w53,w30,w51],[0,1,3,5,6,4,2,7,28,39,29,120,130,141]),([w226,w3,w1,w2,w13,w30,w51],[0,7,57,1,10,6,4,21,34,37,17,25,3,5,38,9,31,41,124,147,125,152,150]),([w42,w3,w1,w2,w30,w51,w59],[0,5,6,3,7,10,31,25,37,39,2,1,42,13,22,9,50,139,154,146,125,133,122]),([w3,w1,w2,w53,w30,w496,w51],[0,1,2,3,4,7,11,6,28,14,34,5,48,9,57,133,130,153]),([w3,w1,w2,w53,w30,w415,w51],[0,1,2,3,4,23,11,6,18,14,28,5,45,7,9,57,133,153,150,148,122]),([w3,w1,w2,w30,w603,w51],[1,5,6,22,9,39,2,14,13,17,28,10,4,7,120,119]),([w3,w1,w2,w30,w604,w51],[0,1,2,3,4,5,6,9,11,28,10,8,7,126,133,150,120,119,167])]
noncomputable def s9_G7x28 : List StP :=[([w225,w3,w1,w2,w30,w51],[0,1,3,4,2,5,6,7,9,11,28,10,20,14,29,57,122,130,134,135,119,120,125,150]),([w104,w3,w1,w2,w30,w51],[0,1,3,5,6,4,2,7,9,28,10,39,29,24,11,57,120,122,135,125]),([w21,w234,w1,w2,w30,w51],[0,1,2,7,25,5,15,11,29,3,4,13,22,23,37,10,39,6,126,140,130,119]),([w45,w3,w1,w2,w85,w30,w51],[0,3,4,9,11,1,25,6,17,10,8,5,36,18,2,124,151,123,148,149]),([w28,w3,w1,w52,w2,w30,w51],[0,1,2,3,13,5,11,8,23,39,46,7,26,22,9,29,126,136,119,130,122,120]),([w360,w1,w2,w30,w51],[0,1,2,3,4,5,6,7,9,25,10,11,13,119,122,157]),([w3,w1,w66,w2,w30,w51],[0,1,2,3,4,7,8,11,14,23,5,120,132,130,125,119]),([w3,w1,w2,w30,w294,w399,w51],[1,5,6,2,13,22,14,8,4,17,3,42,7,9,133,125,126,120])]
noncomputable def s9_G7x29 : List StP :=[([w104,w3,w1,w2,w58,w51],[0,3,5,39,29,24,25,7,49,9,28,2,6,8,4,1,11,66,55,120,122]),([w21,w45,w3,w1,w2,w30,w51],[0,9,1,25,5,4,11,17,10,29,23,8,3,30,7,21,36,6,124,151,140,141,150,126]),([w26,w3,w1,w2,w30,w51,w57],[0,1,2,3,6,9,57,32,10,25,20,39,34,5,30,7,48,11,4,161,144,125,130,133])]
noncomputable def s9_G7x30 : List StP :=[([w224,w44,w3,w1,w2,w30,w51],[0,1,3,7,17,11,4,6,31,20,13,34,19,18,9,23,29,51,133,119,134,122]),([w44,w234,w3,w1,w2,w30,w51],[0,1,2,3,9,7,23,6,58,20,17,13,22,37,11,5,27,18,15,10,39,130,126,119,150,134,122]),([w60,w3,w1,w52,w2,w30,w51],[0,1,3,4,2,5,11,57,23,21,22,25,46,7,14,29,130,132,142,126,119,120,122]),([w45,w3,w1,w210,w2,w30,w51],[0,3,5,6,4,1,25,9,17,39,29,8,7,21,36,10,149,120,151,125,130,141]),([w45,w3,w1,w52,w2,w30,w51],[0,3,4,1,25,5,11,17,23,8,46,7,21,36,9,29,120,151,130,150,125,126,119]),([w3,w1,w2,w324,w30,w51],[0,1,2,3,4,5,7,8,29,11,23,9,119,140,130,139,122]),([w3,w1,w2,w30,w383,w51],[0,1,2,3,4,5,6,9,11,18,10,57,7,124,133,122,155,120,125])]
noncomputable def s9_G7x31 : List StP :=[([w283,w3,w1,w2,w30,w51],[0,1,2,3,5,7,25,6,39,9,29,13,22,37,10,119,146,130,139,120,125]),([w3,w1,w210,w2,w30,w51],[0,1,3,5,7,8,34,39,9,17,4,21,29,10,50,31,120,130,141,119,125]),([w3,w1,w74,w2,w30,w51],[0,1,2,3,4,7,8,10,11,5,120,154,130,125,122])]
noncomputable def s9_G7x32 : List StP :=[([w3,w1,w11,w52,w2,w30,w51],[0,7,8,1,3,5,11,32,40,23,17,44,46,9,39,29,126,120,119,150,130]),([w3,w1,w47,w52,w2,w30,w51],[0,1,2,3,4,7,5,11,28,20,23,46,14,29,57,141,131,130,122]),([w3,w1,w32,w52,w2,w30,w51],[0,1,2,3,4,7,11,5,20,13,45,46,18,9,23,29,130,119,120,122,124]),([w3,w1,w32,w13,w30,w51],[0,1,9,31,7,4,14,5,6,13,29,34,10,20,2,3,18,23,41,119,124,122]),([w3,w1,w338,w30,w51],[0,1,2,3,4,5,6,7,9,25,10,11,13,119,122,166]),([w3,w1,w52,w2,w30,w51],[0,1,2,3,4,7,8,5,11,23,46,9,29,120,119,130,122]),([w3,w1,w52,w2,w30,w57],[0,1,2,3,4,5,48,8,11,9,23,10,7,19,14,120,161,156]),([w3,w1,w211,w2,w30,w51],[0,1,2,3,4,7,8,9,11,5,10,23,120,161,122,130,125,119]),([w3,w1,w2,w141,w30,w51],[0,1,2,3,4,5,6,7,8,9,119,147,130,124,122])]
noncomputable def s9_G7x33 : List StP :=[([w90,w44,w3,w1,w2,w30,w51],[0,1,3,23,11,6,4,2,14,20,17,21,22,5,7,9,51,25,55,133,134,132,126,130,131]),([w44,w3,w1,w2,w30,w51],[0,1,3,9,4,2,14,23,7,6,17,13,10,11,20,5,27,18,119,122,123,120]),([w68,w3,w1,w2,w30,w51],[0,1,3,7,11,4,2,28,14,6,17,20,34,5,133,153,134,130,119,125,120,122]),([w104,w26,w3,w1,w2,w30,w51],[0,1,2,3,6,7,9,10,39,18,13,22,34,5,24,30,11,57,4,130,135,125,144]),([w104,w234,w3,w1,w2,w30,w51],[0,1,5,2,3,7,29,9,28,6,22,37,15,10,11,39,57,56,130,120,119,125,122]),([w104,w3,w311,w1,w2,w30,w51],[0,1,5,6,2,7,9,39,28,10,29,12,3,24,11,57,141,122,135,125,120,130,150]),([w605,w3,w1,w2,w30,w51],[1,3,9,23,29,4,2,14,7,17,39,13,10,6,18,120,119]),([w100,w3,w1,w2,w30,w51],[0,1,3,5,7,31,4,29,9,20,28,10,39,17,23,11,130,131,135,125,122,119,141]),([w34,w3,w1,w2,w30,w51],[0,1,3,7,8,9,2,23,10,11,17,39,22,5,41,4,126,125,130,119,120]),([w3,w1,w411,w2,w30,w51],[0,1,3,7,8,9,29,11,31,40,10,39,22,5,4,126,127,145,130,122]),([w3,w1,w237,w2,w30,w51],[0,1,3,5,6,7,8,14,32,17,21,9,31,78,120,126,130,141,149,122,119]),([w3,w1,w2,w321,w30,w51],[0,1,2,3,4,5,7,8,34,11,9,120,119,130,149,122])]
noncomputable def s9_G7x34 : List StP :=[([w44,w3,w186,w1,w2,w30,w51],[0,1,9,2,7,23,6,14,13,10,17,11,20,3,27,28,119,126,122,134,125,130,150]),([w44,w3,w1,w2,w30,w51,w596],[0,1,7,23,17,9,39,6,13,58,31,32,37,11,20,4,3,43,5,27,18,10,133,126,134,119,122]),([w44,w3,w1,w2,w58,w51],[0,3,9,7,49,23,25,39,6,14,2,8,13,10,11,20,4,1,5,27,66,122,124,123,159,133,129]),([w3,w1,w606,w2,w30,w51],[0,1,2,3,4,7,8,9,11,5,23,37,29,126,120,122]),([w3,w1,w2,w124,w30,w51],[0,1,2,3,4,5,7,8,29,23,9,119,142,130,124,120]),([w3,w1,w607,w30,w51],[1,31,5,6,7,8,19,39,10,32,14,4,119,120]),([w3,w1,w343,w30,w51],[0,1,31,5,6,7,63,22,9,4,10,11,119,124,122])]
noncomputable def s9_G7x35 : List StP :=[([w519,w3,w1,w2,w30,w51],[0,3,5,6,4,1,2,7,8,9,10,39,29,11,57,120,122,119,130,125,141]),([w590,w22,w3,w1,w2,w30,w51],[7,9,3,57,1,5,10,31,34,14,18,39,22,11,25,35,40,6,4,130,124,119,150,127]),([w477,w3,w1,w2,w30,w51],[0,3,4,7,57,1,5,10,11,31,34,17,25,9,29,2,120,152,150,125,122,124,130,141]),([w499,w3,w1,w2,w30,w51],[0,3,4,5,6,18,9,8,10,1,11,17,124,119,122,120,149]),([w26,w3,w1,w2,w30,w51,w59],[0,7,25,3,6,10,31,37,2,39,13,22,34,1,5,30,9,50,4,125,154,144])]
noncomputable def s9_G7x36 : List StP :=[([w70,w3,w1,w2,w30,w51],[0,3,4,5,6,21,9,7,10,28,2,1,36,11,57,55,120,122,119,125]),([w22,w234,w3,w1,w2,w30,w51],[0,7,1,5,3,9,57,31,11,34,25,16,22,37,35,17,15,10,39,29,130,125,119,124,150]),([w226,w26,w3,w1,w2,w30,w51],[0,7,1,10,3,6,57,17,39,25,37,34,21,22,5,30,38,9,31,4,130,125,152,144]),([w234,w3,w1,w52,w2,w30,w51],[0,1,2,7,25,3,5,11,13,22,23,9,71,39,29,75,130,119,120,125])]
noncomputable def s9_G7x37 : List StP :=[([w104,w3,w354,w2,w30,w51],[0,3,5,6,4,1,2,7,9,28,10,39,29,24,11,57,120,122,130,124,125,141]),([w112,w226,w3,w1,w2,w30,w51],[0,3,4,1,10,5,18,29,21,57,22,17,37,25,7,38,27,9,23,31,124,142,152,130,150,122]),([w3,w1,w255,w2,w30,w51],[0,3,4,5,6,7,8,9,10,17,11,40,1,149,124,122,151,123,120,125,129]),([w3,w1,w2,w17,w53,w30,w51],[0,3,4,5,17,7,11,34,2,28,14,39,40,1,47,48,9,29,57,153,120,133,150,130])]
noncomputable def s9_G7x38 : List StP :=[([w442,w226,w3,w1,w2,w30,w51],[0,5,6,1,10,7,22,4,21,25,20,17,37,3,38,26,13,9,31,141,138,152,150]),([w104,w3,w1,w52,w2,w30],[0,1,3,4,11,2,7,5,9,28,10,39,23,46,24,48,19,141,120,135,130,156,119]),([w104,w3,w1,w2,w13,w30,w51],[0,1,7,9,6,4,31,28,10,17,34,3,5,24,11,57,41,135,147,130,125,150,120,141,122,153]),([w22,w3,w1,w2,w53,w30,w51],[0,3,4,1,5,7,11,31,34,28,14,35,17,48,9,29,57,130,120,124,153,125,133]),([w282,w3,w1,w52,w2,w30,w51],[0,1,2,7,25,3,5,11,32,13,23,39,46,9,6,4,130,119,125,120]),([w3,w1,w52,w2,w30,w59],[0,3,7,8,4,5,78,11,10,2,23,37,1,9,29,120,154,119,124])]
noncomputable def s9_G7x39 : List StP :=[([w3,w1,w6,w2,w30,w51],[0,3,4,5,7,8,9,29,10,1,11,34,17,124,119,140,150,122]),([w3,w1,w468,w2,w30,w51],[0,3,5,7,8,9,40,39,29,11,10,34,22,1,126,127,145,150,122]),([w3,w1,w195,w2,w30,w51],[0,3,5,7,8,10,6,14,32,29,37,1,39,79,120,119,150,122]),([w3,w195,w2,w30,w51],[0,1,2,3,5,7,57,10,6,32,14,50,29,119,120])]
noncomputable def s9_G7x40 : List StP :=[([w608,w3,w1,w2,w30,w51],[0,3,4,5,6,17,9,31,14,7,40,13,10,11,20,18,119,122,123,120]),([w3,w1,w49,w2,w30,w51],[0,3,4,5,6,7,8,9,10,1,120,150,119,125,122]),([w3,w1,w52,w2,w272,w30,w51],[0,1,7,8,2,5,11,4,17,23,3,46,9,6,141,126,119,147]),([w3,w1,w2,w191,w30,w51],[0,3,5,7,8,10,11,4,2,34,39,1,29,81,120,154,150,125,122]),([w3,w49,w2,w30,w51],[0,1,2,3,4,5,6,7,8,9,10,120,122])]
noncomputable def s9_G7x41 : List StP :=[([w597,w3,w1,w2,w30,w51],[0,3,9,4,1,2,5,6,14,7,8,10,11,17,18,29,122,124,130,149,119,120,125,123,129]),([w427,w22,w3,w1,w2,w30,w51],[0,3,4,9,11,7,8,1,5,31,34,10,35,17,18,29,130,124,123,119,125]),([w22,w3,w1,w2,w30,w399,w51],[0,9,1,5,13,22,34,4,10,57,31,14,11,8,3,42,35,17,7,29,150,126,120,124,130,133]),([w226,w3,w1,w2,w30,w399,w51],[0,5,6,1,10,13,22,4,57,17,21,37,8,3,42,7,38,9,31,150,137,125,124,130])]
noncomputable def s9_G7x42 : List StP :=[([w44,w186,w1,w2,w30,w51],[0,1,9,2,3,4,7,23,14,6,17,10,13,11,20,27,28,122,126,130,133,119,160,150]),([w104,w3,w1,w125,w2,w30,w51],[0,1,3,4,2,7,9,29,28,10,39,16,5,24,11,20,130,122,135,120,150,131]),([w21,w28,w1,w2,w30,w51],[0,1,2,9,5,13,62,11,4,3,23,10,39,29,7,22,6,126,125,119,122]),([w45,w12,w3,w1,w2,w30,w51],[0,9,1,25,3,5,10,40,8,11,39,29,23,17,22,7,21,36,6,41,4,151,145,126,150,127,130]),([w45,w292,w3,w1,w2,w30,w51],[0,5,6,1,25,3,10,8,14,17,22,43,7,21,36,9,39,151,120,150]),([w3,w159,w1,w2,w30,w51],[0,1,3,5,6,7,8,39,2,10,22,9,125,130,135,136,120,119]),([w3,w1,w2,w30,w399,w51,w59],[0,5,6,13,22,10,31,8,4,37,2,1,3,42,7,9,50,133,125,119,120,124])]
noncomputable def s9_G7x43 : List StP :=[([w90,w3,w1,w2,w30,w415,w51],[0,1,3,4,2,23,11,6,14,57,21,22,25,5,24,18,9,53,20,133,132,148]),([w609,w3,w1,w2,w30,w399,w51],[0,1,5,6,2,13,22,14,8,4,17,23,42,9,39,25,133,125,126]),([w44,w3,w1,w11,w2,w30,w51],[0,9,1,3,7,23,14,6,13,40,32,10,11,20,5,17,44,27,18,39,150,126,119,134,130,122,123]),([w44,w3,w1,w32,w2,w30,w51],[0,1,3,9,4,2,14,7,17,11,13,10,20,119,130,124,150,122]),([w104,w28,w3,w1,w2,w30,w51],[0,1,5,2,3,9,6,10,13,39,23,29,28,7,26,22,11,57,56,122,135,136,130,125,150]),([w112,w3,w1,w2,w30,w51,w57],[0,1,3,31,4,5,9,29,57,22,10,25,17,18,23,11,51,20,161,142,122]),([w100,w3,w1,w32,w2,w30,w51],[0,1,3,4,2,5,7,9,29,20,10,39,31,13,45,18,23,11,130,131,135,119,126]),([w325,w3,w1,w2,w30,w51],[0,1,3,7,8,9,2,11,29,39,17,22,37,16,5,41,4,126,145,130,119,120,122]),([w3,w1,w237,w11,w2,w30,w51],[0,5,7,8,6,1,3,14,32,29,40,17,44,9,149,126,120,150,119]),([w3,w1,w2,w13,w30,w51,w57],[0,1,31,6,4,9,57,20,10,17,25,34,3,5,7,48,11,41,147,161,125,133,135])]
noncomputable def s9_G7x44 : List StP :=[([w104,w112,w3,w1,w2,w30,w51],[0,1,3,5,9,31,4,29,18,22,10,39,17,28,24,7,27,23,11,57,135,122,142,120,124,130,150,153]),([w104,w359,w3,w1,w2,w30,w51],[0,1,3,5,7,39,31,9,28,4,10,17,23,24,19,14,29,57,130,120,135,122]),([w21,w3,w1,w2,w30,w58,w51],[0,9,5,4,21,11,25,29,10,2,23,8,1,3,30,7,49,6,124,159,122,140,141,120,126]),([w28,w3,w1,w2,w30,w51,w485],[0,1,2,5,6,3,13,10,8,39,23,26,9,25,32,126,136,119,133,139,122]),([w28,w3,w1,w2,w30,w51,w57],[0,1,2,5,6,3,9,10,39,57,23,8,13,22,11,54,25,136,122,161,125]),([w12,w3,w1,w2,w30,w58,w51],[0,9,3,5,21,11,25,39,29,8,10,2,23,22,1,7,49,6,41,4,159,145,150,127,126,130]),([w292,w3,w1,w2,w30,w58,w51],[0,5,6,3,10,21,25,14,8,29,2,22,1,43,7,49,9,39,159,120,122]),([w3,w1,w480,w2,w30,w51],[0,1,2,3,4,7,8,9,11,5,10,29,23,126,122,125,130,119,120])]
noncomputable def s9_G7x45 : List StP :=[([w44,w45,w3,w1,w2,w51],[0,3,9,4,1,23,6,14,17,25,7,10,8,13,11,20,5,49,18,124,150,151,134,123,122,129]),([w104,w45,w3,w1,w2,w30,w51],[0,3,5,6,4,1,9,10,17,39,29,24,7,21,36,11,25,150,120,135,151,125,130,122]),([w21,w3,w1,w2,w53,w30,w51],[0,1,2,5,4,7,11,14,13,29,18,23,3,30,48,9,57,6,141,153,140,126,133]),([w45,w3,w98,w1,w2,w30,w51],[0,3,9,4,1,25,10,6,17,11,8,5,7,21,36,123,151,149,130,125,134]),([w12,w3,w1,w2,w53,w30,w51],[0,1,2,3,5,7,11,28,32,58,40,29,23,39,14,48,9,57,6,41,4,130,153,145,126,133]),([w292,w3,w1,w2,w53,w30,w51],[0,1,5,6,2,3,7,14,28,22,43,48,10,11,39,57,130,120,153,125,133])]
noncomputable def s9_G7x46 : List StP :=[([w44,w45,w3,w1,w2,w30,w51],[0,3,9,4,1,23,14,6,17,10,11,5,7,21,36,63,25,150,151,134,130,124,125,126,133,122,129]),([w104,w42,w3,w1,w2,w30,w51],[0,1,5,6,3,9,2,10,7,39,29,18,42,24,13,22,11,25,141,135,122,120,128,150]),([w45,w3,w1,w2,w30,w415,w51],[0,3,4,9,11,1,23,6,17,25,10,8,5,45,21,18,61,150,151,133,123,120]),([w3,w1,w32,w2,w30,w51,w147],[0,1,2,3,4,5,7,9,29,20,10,13,45,11,57,6,130,131,161,133]),([w3,w1,w32,w2,w30,w51,w57],[0,1,2,3,4,5,9,29,20,10,7,48,23,11,57,53,131,122,161,126,130]),([w3,w1,w2,w30,w520,w51],[0,1,2,3,4,5,6,7,8,11,9,119,133,148,122,120,130]),([w3,w1,w2,w30,w233,w51],[0,1,2,3,4,5,6,9,11,57,10,25,7,122,148,161,150,119,120,125])]
noncomputable def s9_G7x47 : List StP :=[([w90,w21,w3,w1,w2,w30,w51],[0,1,2,5,4,11,25,14,23,57,21,29,20,3,24,30,7,9,6,139,140,132,126,133,141]),([w90,w12,w3,w1,w2,w30,w51],[0,1,3,5,11,57,2,20,58,22,23,39,40,21,29,14,25,24,7,9,6,41,4,139,145,132,126,130,133]),([w44,w28,w3,w1,w2,w30,w51],[0,1,9,2,3,23,6,14,13,10,17,39,11,5,7,26,22,28,51,126,122,119,134,136,130,150]),([w104,w24,w3,w1,w2,w30,w51],[0,5,6,3,17,7,9,10,28,31,12,29,22,33,1,24,11,39,57,141,120,135,125,150]),([w104,w45,w3,w1,w2,w51],[0,3,5,6,4,1,24,9,25,7,17,28,39,29,8,49,11,57,120,150,122]),([w104,w3,w1,w11,w2,w30,w51],[0,5,1,3,7,9,29,28,12,10,6,40,22,17,44,24,11,39,57,150,120,126,135,130,122]),([w104,w3,w1,w32,w2,w30,w51],[0,1,3,4,2,5,9,29,7,10,39,13,45,18,23,11,55,20,130,122,120,135,129,126,150]),([w21,w1,w11,w2,w30,w51],[0,7,9,25,1,5,29,3,11,4,44,32,10,14,13,23,17,39,6,124,126,140]),([w28,w3,w159,w1,w2,w30,w51],[0,1,5,6,2,3,13,10,8,39,23,7,26,22,9,125,126,136,119,141,122]),([w3,w98,w1,w2,w30,w51],[0,1,3,7,8,9,4,17,10,6,11,31,5,130,123,151,134,125,119,129])]
noncomputable def s9_G7x48 : List StP :=[([w42,w3,w1,w2,w30,w51,w57],[0,1,5,6,2,3,9,10,39,25,20,7,48,22,11,59,57,139,161,146,122])]
noncomputable def s9_D7 : BTree StP :=(BN (BN (BN (BN (BN (BN (BL s9_G7x0) (BL s9_G7x1)) (BN (BL s9_G7x2) (BL s9_G7x3))) (BN (BN (BL s9_G7x4) (BL s9_G7x5)) (BN (BL s9_G7x6) (BL s9_G7x7)))) (BN (BN (BL s9_G7x8) (BL s9_G7x9)) (BL s9_G7x10))) (BN (BN (BN (BN (BL s9_G7x11) (BL s9_G7x12)) (BN (BL s9_G7x13) (BL s9_G7x14))) (BN (BN (BL s9_G7x15) (BL s9_G7x16)) (BN (BL s9_G7x17) (BL s9_G7x18)))) (BN (BN (BL s9_G7x19) (BL s9_G7x20)) (BN (BL s9_G7x21) (BL s9_G7x22))))) (BN (BN (BN (BN (BL s9_G7x23) (BL s9_G7x24)) (BN (BN (BL s9_G7x25) (BL s9_G7x26)) (BL s9_G7x27))) (BN (BN (BN (BL s9_G7x28) (BL s9_G7x29)) (BL s9_G7x30)) (BN (BN (BL s9_G7x31) (BL s9_G7x32)) (BN (BL s9_G7x33) (BL s9_G7x34))))) (BN (BN (BN (BN (BL s9_G7x35) (BL s9_G7x36)) (BL s9_G7x37)) (BN (BN (BL s9_G7x38) (BL s9_G7x39)) (BN (BL s9_G7x40) (BL s9_G7x41)))) (BN (BN (BN (BL s9_G7x42) (BL s9_G7x43)) (BN (BL s9_G7x44) (BL s9_G7x45))) (BN (BL s9_G7x46) (BN (BL s9_G7x47) (BL s9_G7x48)))))))
set_option maxHeartbeats 0 in theorem s9_C7x0 : K true s9_T s9_t 6 s9_D6 s9_G7x0 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C7x1 : K true s9_T s9_t 6 s9_D6 s9_G7x1 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C7x2 : K true s9_T s9_t 6 s9_D6 s9_G7x2 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C7x3 : K true s9_T s9_t 6 s9_D6 s9_G7x3 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C7x4 : K true s9_T s9_t 6 s9_D6 s9_G7x4 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C7x5 : K true s9_T s9_t 6 s9_D6 s9_G7x5 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C7x6 : K true s9_T s9_t 6 s9_D6 s9_G7x6 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C7x7 : K true s9_T s9_t 6 s9_D6 s9_G7x7 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C7x8 : K true s9_T s9_t 6 s9_D6 s9_G7x8 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C7x9 : K true s9_T s9_t 6 s9_D6 s9_G7x9 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C7x10 : K true s9_T s9_t 6 s9_D6 s9_G7x10 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C7x11 : K true s9_T s9_t 6 s9_D6 s9_G7x11 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C7x12 : K true s9_T s9_t 6 s9_D6 s9_G7x12 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C7x13 : K true s9_T s9_t 6 s9_D6 s9_G7x13 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C7x14 : K true s9_T s9_t 6 s9_D6 s9_G7x14 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C7x15 : K true s9_T s9_t 6 s9_D6 s9_G7x15 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C7x16 : K true s9_T s9_t 6 s9_D6 s9_G7x16 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C7x17 : K true s9_T s9_t 6 s9_D6 s9_G7x17 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C7x18 : K true s9_T s9_t 6 s9_D6 s9_G7x18 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C7x19 : K true s9_T s9_t 6 s9_D6 s9_G7x19 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C7x20 : K true s9_T s9_t 6 s9_D6 s9_G7x20 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C7x21 : K true s9_T s9_t 6 s9_D6 s9_G7x21 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C7x22 : K true s9_T s9_t 6 s9_D6 s9_G7x22 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C7x23 : K true s9_T s9_t 6 s9_D6 s9_G7x23 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C7x24 : K true s9_T s9_t 6 s9_D6 s9_G7x24 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C7x25 : K true s9_T s9_t 6 s9_D6 s9_G7x25 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C7x26 : K true s9_T s9_t 6 s9_D6 s9_G7x26 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C7x27 : K true s9_T s9_t 6 s9_D6 s9_G7x27 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C7x28 : K true s9_T s9_t 6 s9_D6 s9_G7x28 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C7x29 : K true s9_T s9_t 6 s9_D6 s9_G7x29 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C7x30 : K true s9_T s9_t 6 s9_D6 s9_G7x30 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C7x31 : K true s9_T s9_t 6 s9_D6 s9_G7x31 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C7x32 : K true s9_T s9_t 6 s9_D6 s9_G7x32 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C7x33 : K true s9_T s9_t 6 s9_D6 s9_G7x33 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C7x34 : K true s9_T s9_t 6 s9_D6 s9_G7x34 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C7x35 : K true s9_T s9_t 6 s9_D6 s9_G7x35 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C7x36 : K true s9_T s9_t 6 s9_D6 s9_G7x36 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C7x37 : K true s9_T s9_t 6 s9_D6 s9_G7x37 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C7x38 : K true s9_T s9_t 6 s9_D6 s9_G7x38 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C7x39 : K true s9_T s9_t 6 s9_D6 s9_G7x39 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C7x40 : K true s9_T s9_t 6 s9_D6 s9_G7x40 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C7x41 : K true s9_T s9_t 6 s9_D6 s9_G7x41 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C7x42 : K true s9_T s9_t 6 s9_D6 s9_G7x42 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C7x43 : K true s9_T s9_t 6 s9_D6 s9_G7x43 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C7x44 : K true s9_T s9_t 6 s9_D6 s9_G7x44 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C7x45 : K true s9_T s9_t 6 s9_D6 s9_G7x45 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C7x46 : K true s9_T s9_t 6 s9_D6 s9_G7x46 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C7x47 : K true s9_T s9_t 6 s9_D6 s9_G7x47 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C7x48 : K true s9_T s9_t 6 s9_D6 s9_G7x48 = true := by decide +kernel
theorem s9_I7 : LevelNT true s9_T 7 s9_D7 := (LN (LN (LN (LN (LN (LN (LL s9_B s9_W s9_I6 s9_C7x0) (LL s9_B s9_W s9_I6 s9_C7x1)) (LN (LL s9_B s9_W s9_I6 s9_C7x2) (LL s9_B s9_W s9_I6 s9_C7x3))) (LN (LN (LL s9_B s9_W s9_I6 s9_C7x4) (LL s9_B s9_W s9_I6 s9_C7x5)) (LN (LL s9_B s9_W s9_I6 s9_C7x6) (LL s9_B s9_W s9_I6 s9_C7x7)))) (LN (LN (LL s9_B s9_W s9_I6 s9_C7x8) (LL s9_B s9_W s9_I6 s9_C7x9)) (LL s9_B s9_W s9_I6 s9_C7x10))) (LN (LN (LN (LN (LL s9_B s9_W s9_I6 s9_C7x11) (LL s9_B s9_W s9_I6 s9_C7x12)) (LN (LL s9_B s9_W s9_I6 s9_C7x13) (LL s9_B s9_W s9_I6 s9_C7x14))) (LN (LN (LL s9_B s9_W s9_I6 s9_C7x15) (LL s9_B s9_W s9_I6 s9_C7x16)) (LN (LL s9_B s9_W s9_I6 s9_C7x17) (LL s9_B s9_W s9_I6 s9_C7x18)))) (LN (LN (LL s9_B s9_W s9_I6 s9_C7x19) (LL s9_B s9_W s9_I6 s9_C7x20)) (LN (LL s9_B s9_W s9_I6 s9_C7x21) (LL s9_B s9_W s9_I6 s9_C7x22))))) (LN (LN (LN (LN (LL s9_B s9_W s9_I6 s9_C7x23) (LL s9_B s9_W s9_I6 s9_C7x24)) (LN (LN (LL s9_B s9_W s9_I6 s9_C7x25) (LL s9_B s9_W s9_I6 s9_C7x26)) (LL s9_B s9_W s9_I6 s9_C7x27))) (LN (LN (LN (LL s9_B s9_W s9_I6 s9_C7x28) (LL s9_B s9_W s9_I6 s9_C7x29)) (LL s9_B s9_W s9_I6 s9_C7x30)) (LN (LN (LL s9_B s9_W s9_I6 s9_C7x31) (LL s9_B s9_W s9_I6 s9_C7x32)) (LN (LL s9_B s9_W s9_I6 s9_C7x33) (LL s9_B s9_W s9_I6 s9_C7x34))))) (LN (LN (LN (LN (LL s9_B s9_W s9_I6 s9_C7x35) (LL s9_B s9_W s9_I6 s9_C7x36)) (LL s9_B s9_W s9_I6 s9_C7x37)) (LN (LN (LL s9_B s9_W s9_I6 s9_C7x38) (LL s9_B s9_W s9_I6 s9_C7x39)) (LN (LL s9_B s9_W s9_I6 s9_C7x40) (LL s9_B s9_W s9_I6 s9_C7x41)))) (LN (LN (LN (LL s9_B s9_W s9_I6 s9_C7x42) (LL s9_B s9_W s9_I6 s9_C7x43)) (LN (LL s9_B s9_W s9_I6 s9_C7x44) (LL s9_B s9_W s9_I6 s9_C7x45))) (LN (LL s9_B s9_W s9_I6 s9_C7x46) (LN (LL s9_B s9_W s9_I6 s9_C7x47) (LL s9_B s9_W s9_I6 s9_C7x48)))))))
noncomputable def s9_G8x0 : List StP :=[([w90,w3,w1,w2,w30,w51],[0,1,3,5,6,4,2,11,8,20,14,21,22,23,7,9,24,120,119]),([w442,w3,w1,w2,w30,w51],[0,1,2,5,9,6,11,22,7,4,25,10,3,13,26,119,121,122,120]),([w24,w3,w1,w2,w30,w51],[0,5,6,7,9,8,10,3,17,31,13,11,32,1,4,33,119,120,118]),([w42,w3,w1,w2,w30,w51],[0,1,5,6,9,2,14,3,7,25,39,10,11,13,22,42,119,128,120,118]),([w3,w1,w11,w2,w30,w51],[0,5,7,8,9,6,14,1,3,29,32,10,40,11,17,39,44,119,120,126,118]),([w3,w1,w32,w2,w30,w51],[0,1,2,3,4,9,11,5,7,10,29,13,20,18,23,45,119,129,120])]
noncomputable def s9_G8x1 : List StP :=[([w224,w3,w1,w2,w30,w51],[0,1,3,7,8,4,2,11,6,16,17,18,5,9,19,120,119]),([w112,w3,w1,w2,w30,w51],[0,1,3,9,4,2,5,18,8,11,21,22,10,29,7,27,23,119,124,120]),([w359,w3,w1,w2,w30,w51],[0,1,3,7,8,4,2,5,9,10,12,20,31,23,14,19,11,29,119,120]),([w45,w3,w1,w2,w30,w51],[0,3,4,5,6,9,10,25,1,11,17,8,7,21,36,120,118,119]),([w28,w3,w1,w2,w30,w51],[0,1,2,5,9,6,10,13,3,8,23,11,39,7,26,22,119,125,120,126]),([w3,w1,w2,w13,w30,w51],[0,1,7,8,9,31,6,4,10,11,17,34,3,5,41,119,124,120])]
noncomputable def s9_G8x2 : List StP :=[([w26,w3,w1,w2,w30,w51],[0,1,2,7,9,25,3,10,6,11,32,13,34,39,5,30,4,119,125,120]),([w234,w3,w1,w2,w30,w51],[0,1,2,5,7,25,6,3,9,11,29,13,22,37,15,10,39,120,119,125,126]),([w3,w1,w2,w53,w30,w51],[0,1,2,3,4,5,6,7,11,28,14,9,25,48,120,119]),([w3,w1,w2,w30,w399,w51],[0,1,5,6,9,2,14,13,22,8,4,17,10,11,3,42,7,119,125,120,122,126]),([w3,w1,w2,w30,w58,w51],[0,3,5,9,6,4,11,21,25,10,39,29,2,8,1,7,49,120,122,118,119]),([w3,w1,w2,w30,w51,w596],[0,1,5,6,7,8,2,9,39,17,11,32,37,4,3,43,10,120,119,125])]
noncomputable def s9_G8x3 : List StP :=[([w44,w3,w1,w2,w30,w51],[0,1,3,9,4,2,14,23,7,6,17,13,10,11,20,5,18,27,119,122,123,120]),([w104,w3,w1,w2,w30,w51],[0,1,3,5,6,4,2,7,9,10,12,16,28,24,11,25,120,122,119,118]),([w3,w1,w52,w2,w30,w51],[0,1,2,3,4,7,8,5,11,23,9,29,46,119,120]),([w3,w1,w2,w30,w51,w59],[0,3,5,7,8,6,4,10,31,37,2,1,9,50,120,119])]
noncomputable def s9_G8x4 : List StP :=[([w22,w3,w1,w2,w30,w51],[0,3,4,7,9,8,10,5,1,34,31,18,11,17,29,35,119,120,124,118]),([w226,w3,w1,w2,w30,w51],[0,3,4,5,6,7,8,1,10,17,20,21,37,9,31,38,120,119]),([w3,w1,w2,w17,w30,w51],[0,3,7,8,9,4,11,17,5,34,10,39,2,40,1,29,47,119,120,118])]
noncomputable def s9_G8x5 : List StP :=[([w610,w3,w1,w2,w30,w51],[0,1,2,5,7,8,6,10,4,12,13,14,3,9,15,119,120]),([w21,w3,w1,w2,w30,w51],[0,1,2,7,9,8,11,4,5,10,13,29,23,3,6,30,119,124,120]),([w12,w3,w1,w2,w30,w51],[0,1,7,8,9,2,10,5,3,11,39,29,40,22,23,6,4,41,119,127,120]),([w292,w3,w1,w2,w30,w51],[0,1,5,6,7,8,2,3,10,14,22,9,39,43,119,120,118]),([w3,w1,w2,w30,w415,w51],[0,1,2,3,4,9,11,18,23,8,6,10,5,45,7,119,124,122,120]),([w3,w1,w2,w30,w51,w611],[0,1,2,3,4,7,8,9,29,34,10,14,5,46,11,119,120]),([w3,w1,w2,w30,w51,w57],[0,1,2,3,4,5,6,9,25,10,20,8,7,48,11,120,122,119])]
noncomputable def s9_D8 : BTree StP :=(BN (BN (BN (BN (BL s9_G8x0) (BL s9_G8x1)) (BL ([] : List StP))) (BL s9_G8x2)) (BN (BL s9_G8x3) (BN (BL s9_G8x4) (BL s9_G8x5))))
set_option maxHeartbeats 0 in theorem s9_C8x0 : K true s9_T s9_t 7 s9_D7 s9_G8x0 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C8x1 : K true s9_T s9_t 7 s9_D7 s9_G8x1 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C8x2 : K true s9_T s9_t 7 s9_D7 s9_G8x2 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C8x3 : K true s9_T s9_t 7 s9_D7 s9_G8x3 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C8x4 : K true s9_T s9_t 7 s9_D7 s9_G8x4 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C8x5 : K true s9_T s9_t 7 s9_D7 s9_G8x5 = true := by decide +kernel
theorem s9_I8 : LevelNT true s9_T 8 s9_D8 := (LN (LN (LN (LN (LL s9_B s9_W s9_I7 s9_C8x0) (LL s9_B s9_W s9_I7 s9_C8x1)) levelEmpty) (LL s9_B s9_W s9_I7 s9_C8x2)) (LN (LL s9_B s9_W s9_I7 s9_C8x3) (LN (LL s9_B s9_W s9_I7 s9_C8x4) (LL s9_B s9_W s9_I7 s9_C8x5))))
noncomputable def s9_G9x0 : List StP :=[([w3,w1,w2,w30,w51],[0,1,2,3,4,5,6,7,8,9,10,11,118])]
noncomputable def s9_D9 : BTree StP :=(BL s9_G9x0)
set_option maxHeartbeats 0 in theorem s9_C9x0 : K true s9_T s9_t 8 s9_D8 s9_G9x0 = true := by decide +kernel
theorem s9_I9 : LevelNT true s9_T 9 s9_D9 := (LL s9_B s9_W s9_I8 s9_C9x0)
theorem s9_L : LowN true s9_R s9_T 10 := lowSearchT s9_B s9_I9 48 (rfl)
def stop_T : Nat := 0x7f7f7f6e707070ec7f7f7f6e707070ec
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10),(4,2,18),(5,1,33)]
theorem stop_B : baseOK stop_T stop_R stop_E = true := rfl
def stop_Z : List SliceD := [(0xff00ff00ff00ff00ff00ff00ff00ff,10,[5,4,2,1,0])]
theorem stop_Y : ∀ s ∈ stop_Z, SliceN true stop_R stop_T s := by
  unfold stop_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) stop_B s9_B s9_L rfl,by simp⟩
def stop_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def stop_t : Tabs := (1,16,stop_C.map (mkCut true stop_Z),(RN (RN (RN (RN (RL (2,0)) (RL (30,26))) (RN (RL (5,1)) (RL (3,11)))) (RN (RN (RL (2,10)) (RL (44,36))) (RN (RL (7,39)) (RL (33,32))))) (RN (RN (RN (RL (61,63)) (RL (62,63))) (RN (RL (5,4)) (RL (3,19)))) (RN (RN (RL (2,18)) (RL (52,36))) (RN (RL (56,24)) (RL (35,39)))))),RE)
theorem stop_W : TabsP true stop_R stop_T stop_t := ⟨cutsGoodT stop_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def stop_D9 : BTree StP := BL []
theorem stop_I9 : LevelNT true stop_T 9 stop_D9 := levelEmpty
noncomputable def stop_G10x0 : List StP :=[([w3,w1,w2,w30,w51,w612],[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17])]
noncomputable def stop_D10 : BTree StP :=(BL stop_G10x0)
set_option maxHeartbeats 0 in theorem stop_C10x0 : K true stop_T stop_t 9 stop_D9 stop_G10x0 = true := by decide +kernel
theorem stop_I10 : LevelNT true stop_T 10 stop_D10 := (LL stop_B stop_W stop_I9 stop_C10x0)
theorem stop_L : LowN true stop_R stop_T 11 := lowSearchT stop_B stop_I10 47 (rfl)

def target (x : Fin 6 → Bool) : Bool := (9259542196540903187 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)
def theInputs : List Sig := rootsW [0,1,2,3,4,5]
def graphF : Sig := W 170808405139304430105094390313976303379
def graph : Sig := W stop_T
theorem graphF_0 : bit ⟨0, by omega⟩ graphF = true := by decide +kernel
theorem nrm_graphF : nrm true graphF = graph := by
  have heq : neg graphF = graph := by decide +kernel
  change (if true && bit ⟨0, by omega⟩ graphF then neg graphF else graphF) = graph
  rw [graphF_0]
  simpa using heq
theorem graph_proper : proper graph := (baseOK_ok stop_B).prop
theorem graphF_proper : proper graphF := by unfold proper; decide +kernel
theorem hle01 : wiresLe ⟨0, by omega⟩ ⟨2, by omega⟩ theInputs := wiresLe_of_all (by decide +kernel)
theorem hle12 : wiresLe ⟨2, by omega⟩ ⟨10, by omega⟩ theInputs := wiresLe_of_all (by decide +kernel)
theorem hle23 : wiresLe ⟨10, by omega⟩ ⟨14, by omega⟩ theInputs := wiresLe_of_all (by decide +kernel)
theorem hT0 : bit ⟨0, by omega⟩ graphF = true := by decide +kernel
theorem hT1 : bit ⟨2, by omega⟩ graphF = false := by decide +kernel
theorem hT2 : bit ⟨10, by omega⟩ graphF = true := by decide +kernel
theorem hT3 : bit ⟨14, by omega⟩ graphF = false := by decide +kernel
def sample (r : Row) (i : Fin 6) : Bool := bit r (theInputs.getD i.val zero)
theorem theList : List.ofFn (fun i : Fin 6 => theInputs.getD i.val zero) = theInputs := rfl
theorem sampled (r : Row) : List.ofFn (sample r) = theInputs.map (bit r) := by
  rw [←theList, List.map_ofFn]
  rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem theTable : ∀ r : Row, bit r graphF = target (sample r) := by unfold target; decide +kernel
theorem theEval (C : Circuit) (h : PEqualNP.MetaComplexity.FanInTwo C)
    (i : Nat) (r : Row) : bit r ((execute C.gates theInputs).getD i zero) =
      (C.wires (List.ofFn (sample r))).getD i false := by
  rw [←b_read, execute_bits _ _ _ (fun g hg => (h g hg).1), sampled]
  rfl
theorem countP_part {α : Type} (p : α → Bool) (l : List α) :
    l.countP p + l.countP (fun x => !p x) = l.length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.countP_cons, List.countP_cons, List.length_cons]
    cases p x <;> simp <;> omega
theorem goal_eq (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (computes : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = target x) :
    (execute C.gates theInputs).getD C.output zero = graphF := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  let r : Row := ⟨j, hj⟩
  exact (theEval C legal C.output r).trans ((computes (sample r)).trans (theTable r).symm)
theorem physical_true (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (computes : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = target x) :
    ∃ k, k ≤ C.gates.countP (fun g => !isNot g) ∧ Live true graph k theInputs.toFinset := by
  have b := baseOK_ok stop_B
  have geq := goal_eq C legal computes
  have out := get_rep (u:=true) (execute C.gates theInputs) C.output
  rw [geq] at out
  unfold Repr at out
  rw [nrm_graphF] at out
  obtain ⟨k, S, hk, run, sub⟩ := extract (u:=true) C.gates theInputs legal (by simp) graph_proper
    (out.resolve_right (fun h => h graph_proper))
  have ns : theInputs.all plainWord = true := b.plainR
  rw [nrm_map ns] at sub
  have eq : S = theInputs.toFinset := by
    ext a
    constructor
    · exact fun h => List.mem_toFinset.mpr (sub a h)
    · intro ha
      obtain ⟨r, s, hd, iso⟩ := b.ess a (List.mem_toFinset.mp ha)
      exact raw_required run theInputs a sub r s hd iso
  exact ⟨k, hk, eq ▸ run⟩
theorem excludes (low : LowN true [0,1,2,3,4,5] stop_T 11) :
    ∀ k, k < 11 → ¬Live true graph k theInputs.toFinset := by
  intro k small run
  have steps := list_run run theInputs (by decide +kernel) rfl
  obtain ⟨q, bank, built, hit, limit⟩ := contraction (observe_proper graph_proper)
    steps (theInputs.map observe) Reach.start (fun _ h => Or.inl h)
  have bound := low q bank built hit
  omega
theorem lower (t : ℕ) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 target t) : 13 ≤ t := by
  by_contra! small
  obtain ⟨C, legal, hs, correct⟩ := h
  change C.gates.length ≤ t at hs
  have hnot : 2 ≤ C.gates.countP isNot := two_drops_implies_two_nots
    (fun g hg => (legal g hg).1) hle01 hle12 hle23 hT0 hT1 hT2 hT3 (goal_eq C legal correct)
  have hpart := countP_part isNot C.gates
  obtain ⟨k, hk, run⟩ := physical_true C legal correct
  exact excludes stop_L k (by omega) run
end LB


namespace Main
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def tableWitness : Circuit := ⟨[⟨.not, [1]⟩, ⟨.and, [0, 1]⟩, ⟨.and, [7, 2]⟩, ⟨.and, [7, 5]⟩, ⟨.or, [9, 6]⟩, ⟨.or, [2, 5]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [10, 12]⟩, ⟨.or, [0, 12]⟩, ⟨.and, [14, 11]⟩, ⟨.not, [15]⟩, ⟨.or, [8, 16]⟩, ⟨.and, [13, 17]⟩], 18⟩

set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 6 LB.target 13 := by
  refine ⟨tableWitness, by simp [FanInTwo, tableWitness], by decide, ?_⟩
  decide +kernel

end Main

end PEqualNP.Outside.V_meta_127459__k13

theorem PEqualNP.Outside.V_meta_127459__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9259542196540903187 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9259542196540903187 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_127459__k13.Main.upper, PEqualNP.Outside.V_meta_127459__k13.LB.lower⟩
