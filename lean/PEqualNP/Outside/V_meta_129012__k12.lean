import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_129012__k12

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
def w0:=0xffff0000ffff0000ffff0000ffff0000
def w1:=0xff00ff00ff00ff00ff00ff00ff00ff00
def w2:=0xcccccccccccccccccccccccccccccccc
def w3:=0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
def w4:=0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
def w5:=0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a
def w6:=0xcc00cc00cc00cc00cc00cc00cc00cc
def w7:=0xffccffccffccffccffccffccffccffcc
def w8:=0xff000000ff000000ff000000ff0000
def w9:=0xfcfcf0f0fcfcf0f0fcfcf0f0fcfcf0f0
def w10:=0xfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfc
def w11:=0xcccc0000cccc0000cccc0000cccc0000
def w12:=0xfafafafafafafafafafafafafafafafa
def w13:=0xff000000ff000000ff000000ff000000
def w14:=0xfcfc0000fcfc0000fcfc0000fcfc0000
def w15:=0x33330000333300003333000033330000
def w16:=0xf0fff0f0f0fff0f0f0fff0f0f0fff0f0
def w17:=0xfffff0f0fffff0f0fffff0f0fffff0f0
def w18:=0xf000f000f000f000f000f000f000f00
def w19:=0xaa00aa00aa00aa00aa00aa00aa00aa00
def w20:=0xf8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8
def w21:=0xcc00cc00cc00cc00cc00cc00cc00cc00
def w22:=0xaa88aa88aa88aa88aa88aa88aa88aa88
def w23:=0xff330000ff330000ff330000ff330000
def w24:=0x22222222222222222222222222222222
def w25:=0x33003300330033003300330033003300
def w26:=0x88888888888888888888888888888888
def w27:=0xfff0fff0fff0fff0fff0fff0fff0fff0
def w28:=0xfaf0faf0faf0faf0faf0faf0faf0faf0
def w29:=0xaa00aaaaaa00aaaaaa00aaaaaa00aaaa
def w30:=0xaa00aa00aa00aa00aa00aa00aa00aa
def w31:=0xf0f00000f0f00000f0f00000f0f0000
def w32:=0x33ff000033ff000033ff000033ff0000
def w33:=0x2020a0a02020a0a02020a0a02020a0a
def w34:=0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c
def w35:=0xffcc0000ffcc0000ffcc0000ffcc0000
def w36:=0x2222aaaa2222aaaa2222aaaa2222aaaa
def w37:=0xf0faf0faf0faf0faf0faf0faf0faf0fa
def w38:=0xfcfc0000fcfc0000fcfc0000fcfc
def w39:=0xa000a0a0a000a0a0a000a0a0a000a0a
def w40:=0xfaf8faf8faf8faf8faf8faf8faf8faf8
def w41:=0xfdfd0000fdfd0000fdfd0000fdfd0000
def w42:=0xff33ff00ff33ff00ff33ff00ff33ff00
def w43:=0xcccccc00cccccc00cccccc00cccccc
def w44:=0xfc00fc00fc00fc00fc00fc00fc00fc
def w45:=0x2020202020202020202020202020202
def w46:=0x77770000777700007777000077770000
def w47:=0xcfcccfcccfcccfcccfcccfcccfcccfcc
def w48:=0xf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0fc
def w49:=0xf0ff0000f0ff0000f0ff0000f0ff0000
def w50:=0xf5fff0f0f5fff0f0f5fff0f0f5fff0f0
def w51:=0xfc00fc00fc00fc00fc00fc00fc00fc00
def w52:=0xfcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0
def w53:=0xfcfff0f0fcfff0f0fcfff0f0fcfff0f0
def w54:=0xfdfdf0f0fdfdf0f0fdfdf0f0fdfdf0f0
def w55:=0xffccff00ffccff00ffccff00ffccff00
def w56:=0x202aaaa0202aaaa0202aaaa0202aaaa
def w57:=0xa000a000a000a000a000a000a000a00
def w58:=0x55ff000055ff000055ff000055ff0000
def w59:=0xcc00ff00cc00ff00cc00ff00cc00ff00
def w60:=0xf3f3f0f0f3f3f0f0f3f3f0f0f3f3f0f0
def w61:=0xfcff0000fcff0000fcff0000fcff0000
def w62:=0xfefeaaaafefeaaaafefeaaaafefeaaaa
def w63:=0xfff50000fff50000fff50000fff50000
def w64:=0xa000a000a000a000a000a000a000a
def w65:=0xf0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c
def w66:=0xaaaa0000aaaa0000aaaa0000aaaa0000
def w67:=0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0
def w68:=0xeecceecceecceecceecceecceecceecc
def w69:=0xeeeeaaaaeeeeaaaaeeeeaaaaeeeeaaaa
def w70:=0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee
def w71:=0xf0fcf0f0f0fcf0f0f0fcf0f0f0fcf0f0
def w72:=0xfa00fafafa00fafafa00fafafa00fafa
def w73:=0xfaf0fafafaf0fafafaf0fafafaf0fafa
def w74:=0xfafffafafafffafafafffafafafffafa
def w75:=0xaaaa0000aaaa0000aaaa0000aaaa
def w76:=0xff000000ff000000ff000000ff00
def w77:=0xcc000000cc000000cc000000cc0000
def w78:=0xccffcc00ccffcc00ccffcc00ccffcc
def w79:=0x8080808080808080808080808080808
def w80:=0xa080a080a080a080a080a080a080a08
def w81:=0x8a888a888a888a888a888a888a888a88
def w82:=0xaaffaaaaaaffaaaaaaffaaaaaaffaaaa
def w83:=0xcc00cccccc00cccccc00cccccc00cccc
def w84:=0xf000f0f0f000f0f0f000f0f0f000f0f0
def w85:=0xfac8fac8fac8fac8fac8fac8fac8fac8
def w86:=0xfefefafafefefafafefefafafefefafa
def w87:=0xffccccccffccccccffccccccffcccccc
def w88:=0xfff0f0f0fff0f0f0fff0f0f0fff0f0f0
def w89:=0xffffccccffffccccffffccccffffcccc
def w90:=0x3000300030003000300030003000300
def w91:=0x3030000030300000303000003030000
def w92:=0xa00aaaa0a00aaaa0a00aaaa0a00aaaa
def w93:=0x3232fafa3232fafa3232fafa3232fafa
def w94:=0x3300ff003300ff003300ff003300ff00
def w95:=0x33cc33cc33cc33cc33cc33cc33cc33cc
def w96:=0x33ff00cc33ff00cc33ff00cc33ff00cc
def w97:=0x55445544554455445544554455445544
def w98:=0xaaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0
def w99:=0xc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0cc
def w100:=0xccccffccccccffccccccffccccccffcc
def w101:=0xccff0000ccff0000ccff0000ccff0000
def w102:=0xdddd0000dddd0000dddd0000dddd0000
def w103:=0xf5ff0000f5ff0000f5ff0000f5ff0000
def w104:=0xf7f70000f7f70000f7f70000f7f70000
def w105:=0xf8f80000f8f80000f8f80000f8f80000
def w106:=0xfcf0f0f0fcf0f0f0fcf0f0f0fcf0f0f0
def w107:=0xff00ffccff00ffccff00ffccff00ffcc
def w108:=0xff550000ff550000ff550000ff550000
def w109:=0xfff5f0f0fff5f0f0fff5f0f0fff5f0f0
def w110:=0xcccc0000cccc0000cccc0000cccc
def w111:=0xffcc0000ffcc0000ffcc0000ffcc
def w112:=0xc000c000c000c000c000c000c000c
def w113:=0xfc000000fc000000fc000000fc0000
def w114:=0x202fafa0202fafa0202fafa0202fafa
def w115:=0x3000f0003000f0003000f0003000f00
def w116:=0x300ff000300ff000300ff000300ff00
def w117:=0x7070000070700000707000007070000
def w118:=0xa0a00000a0a00000a0a00000a0a0000
def w119:=0xa0f0a0a0a0f0a0a0a0f0a0a0a0f0a0a
def w120:=0xaff0a0a0aff0a0a0aff0a0a0aff0a0a
def w121:=0xe0e0a0a0e0e0a0a0e0e0a0a0e0e0a0a
def w122:=0xf0000000f0000000f0000000f000000
def w123:=0x22002200220022002200220022002200
def w124:=0x3030f0f03030f0f03030f0f03030f0f0
def w125:=0x30333030303330303033303030333030
def w126:=0x33303330333033303330333033303330
def w127:=0x33333030333330303333303033333030
def w128:=0x50505050505050505050505050505050
def w129:=0x55770000557700005577000055770000
def w130:=0x70707070707070707070707070707070
def w131:=0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0
def w132:=0xa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0aa
def w133:=0xa2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2
def w134:=0xa8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8
def w135:=0xaa00aa88aa00aa88aa00aa88aa00aa88
def w136:=0xcccc00cccccc00cccccc00cccccc00cc
def w137:=0xcccceeeecccceeeecccceeeecccceeee
def w138:=0xcceecceecceecceecceecceecceeccee
def w139:=0xcece0a0acece0a0acece0a0acece0a0a
def w140:=0xdd00dd00dd00dd00dd00dd00dd00dd00
def w141:=0xf0f8f0f8f0f8f0f8f0f8f0f8f0f8f0f8
def w142:=0xf0faf0f0f0faf0f0f0faf0f0f0faf0f0
def w143:=0xf2f2f2f2f2f2f2f2f2f2f2f2f2f2f2f2
def w144:=0xf2f2fafaf2f2fafaf2f2fafaf2f2fafa
def w145:=0xf3f0f3f0f3f0f3f0f3f0f3f0f3f0f3f0
def w146:=0xf3f30000f3f30000f3f30000f3f30000
def w147:=0xf3fff0f0f3fff0f0f3fff0f0f3fff0f0
def w148:=0xf5f7f0f0f5f7f0f0f5f7f0f0f5f7f0f0
def w149:=0xf7f7f0f0f7f7f0f0f7f7f0f0f7f7f0f0
def w150:=0xf8f0f8f0f8f0f8f0f8f0f8f0f8f0f8f0
def w151:=0xf8f8f0f0f8f8f0f0f8f8f0f0f8f8f0f0
def w152:=0xfc000000fc000000fc000000fc000000
def w153:=0xfc00f000fc00f000fc00f000fc00f000
def w154:=0xfc00fcfcfc00fcfcfc00fcfcfc00fcfc
def w155:=0xfcf0fff0fcf0fff0fcf0fff0fcf0fff0
def w156:=0xfcfffcfcfcfffcfcfcfffcfcfcfffcfc
def w157:=0xff003300ff003300ff003300ff003300
def w158:=0xff00f000ff00f000ff00f000ff00f000
def w159:=0xff0cff0cff0cff0cff0cff0cff0cff0c
def w160:=0xff22ff22ff22ff22ff22ff22ff22ff22
def w161:=0xff770000ff770000ff770000ff770000
def w162:=0xff88ff88ff88ff88ff88ff88ff88ff88
def w163:=0xfff00000fff00000fff00000fff00000
def w164:=0xfff3f0f0fff3f0f0fff3f0f0fff3f0f0
def w165:=0xfffc0000fffc0000fffc0000fffc0000
def w166:=0xfffcf0f0fffcf0f0fffcf0f0fffcf0f0
def w167:=0xfffcff00fffcff00fffcff00fffcff00
def w168:=0xfffcfffcfffcfffcfffcfffcfffcfffc
def w169:=0xffffff00ffffff00ffffff00ffffff00
def w170:=0xf0000000f0000000f0000000f0000
def w171:=0x220022002200220022002200220022
def w172:=0x330000003300000033000000330000
def w173:=0x880088008800880088008800880088
def w174:=0xaa000000aa000000aa000000aa0000
def w175:=0xaaaaaa00aaaaaa00aaaaaa00aaaaaa
def w176:=0xccaaee00ccaaee00ccaaee00ccaaee
def w177:=0xfcfcfc00fcfcfc00fcfcfc00fcfcfc
def w178:=0xff00cc00ff00cc00ff00cc00ff00cc
def w179:=0xff00f000ff00f000ff00f000ff00f0
def w180:=0xffff0000ffff0000ffff0000ffff00
def w181:=0x2000a0a02000a0a02000a0a02000a0a
def w182:=0x2aa0aaa02aa0aaa02aa0aaa02aa0aaa
def w183:=0x30f0000030f0000030f0000030f0000
def w184:=0x3cc0fcc03cc0fcc03cc0fcc03cc0fcc
def w185:=0x3ccffcc03ccffcc03ccffcc03ccffcc
def w186:=0x3ff000003ff000003ff000003ff0000
def w187:=0x50f0000050f0000050f0000050f0000
def w188:=0xa020a0a0a020a0a0a020a0a0a020a0a
def w189:=0xc000c000c000c000c000c000c000c00
def w190:=0xc0c00000c0c00000c0c00000c0c0000
def w191:=0xf0300000f0300000f0300000f030000
def w192:=0xf030f000f030f000f030f000f030f00
def w193:=0xf0500000f0500000f0500000f050000
def w194:=0xf0c00000f0c00000f0c00000f0c0000
def w195:=0xf0c0f000f0c0f000f0c0f000f0c0f00
def w196:=0x2200aaaa2200aaaa2200aaaa2200aaaa
def w197:=0x22220000222200002222000022220000
def w198:=0x22222a2a22222a2a22222a2a22222a2a
def w199:=0x22aa22aa22aa22aa22aa22aa22aa22aa
def w200:=0x22aaaaaa22aaaaaa22aaaaaa22aaaaaa
def w201:=0x22ff000022ff000022ff000022ff0000
def w202:=0x2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a
def w203:=0x30303030303030303030303030303030
def w204:=0x3200fafa3200fafa3200fafa3200fafa
def w205:=0x33000000330000003300000033000000
def w206:=0x33333300333333003333330033333300
def w207:=0x3333cccc3333cccc3333cccc3333cccc
def w208:=0x333f0000333f0000333f0000333f0000
def w209:=0x33ff30f033ff30f033ff30f033ff30f0
def w210:=0x3f3300003f3300003f3300003f330000
def w211:=0x3f330f003f330f003f330f003f330f00
def w212:=0x44444444444444444444444444444444
def w213:=0x44cc44cc44cc44cc44cc44cc44cc44cc
def w214:=0x555f0000555f0000555f0000555f0000
def w215:=0x57570000575700005757000057570000
def w216:=0x5f5500005f5500005f5500005f550000
def w217:=0x77007700770077007700770077007700
def w218:=0x77550000775500007755000077550000
def w219:=0x77ff000077ff000077ff000077ff0000
def w220:=0x88008800880088008800880088008800
def w221:=0x88880000888800008888000088880000
def w222:=0x8888aaaa8888aaaa8888aaaa8888aaaa
def w223:=0x88aa88aa88aa88aa88aa88aa88aa88aa
def w224:=0x8a888a8a8a888a8a8a888a8a8a888a8a
def w225:=0xa000f0f0a000f0f0a000f0f0a000f0f0
def w226:=0xa0aaa0a0a0aaa0a0a0aaa0a0a0aaa0a0
def w227:=0xa2a2aaaaa2a2aaaaa2a2aaaaa2a2aaaa
def w228:=0xa8a8a0a0a8a8a0a0a8a8a0a0a8a8a0a0
def w229:=0xaa000000aa000000aa000000aa000000
def w230:=0xaa00aa0aaa00aa0aaa00aa0aaa00aa0a
def w231:=0xaa08aa08aa08aa08aa08aa08aa08aa08
def w232:=0xaa22aa22aa22aa22aa22aa22aa22aa22
def w233:=0xaa22aaaaaa22aaaaaa22aaaaaa22aaaa
def w234:=0xaa88aaaaaa88aaaaaa88aaaaaa88aaaa
def w235:=0xaaa0aaaaaaa0aaaaaaa0aaaaaaa0aaaa
def w236:=0xaaa8aaa8aaa8aaa8aaa8aaa8aaa8aaa8
def w237:=0xb0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0
def w238:=0xc4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4
def w239:=0xcc000000cc000000cc000000cc000000
def w240:=0xcc44cc44cc44cc44cc44cc44cc44cc44
def w241:=0xccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0
def w242:=0xccc0fff0ccc0fff0ccc0fff0ccc0fff0
def w243:=0xcccc4444cccc4444cccc4444cccc4444
def w244:=0xccccc0c0ccccc0c0ccccc0c0ccccc0c0
def w245:=0xcccccc00cccccc00cccccc00cccccc00
def w246:=0xccffccccccffccccccffccccccffcccc
def w247:=0xcfcc0000cfcc0000cfcc0000cfcc0000
def w248:=0xcfcc0f00cfcc0f00cfcc0f00cfcc0f00
def w249:=0xdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdc
def w250:=0xddff0000ddff0000ddff0000ddff0000
def w251:=0xe0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0
def w252:=0xeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaea
def w253:=0xee00ee00ee00ee00ee00ee00ee00ee00
def w254:=0xeecc0000eecc0000eecc0000eecc0000
def w255:=0xeeccaa00eeccaa00eeccaa00eeccaa00
def w256:=0xf0f3f0f0f0f3f0f0f0f3f0f0f0f3f0f0
def w257:=0xf0fa0000f0fa0000f0fa0000f0fa0000
def w258:=0xf0fafafaf0fafafaf0fafafaf0fafafa
def w259:=0xf0fc0000f0fc0000f0fc0000f0fc0000
def w260:=0xf0fcfcfcf0fcfcfcf0fcfcfcf0fcfcfc
def w261:=0xf2f0fafaf2f0fafaf2f0fafaf2f0fafa
def w262:=0xf300f300f300f300f300f300f300f300
def w263:=0xf3ff0000f3ff0000f3ff0000f3ff0000
def w264:=0xf8f8fafaf8f8fafaf8f8fafaf8f8fafa
def w265:=0xf8faf8faf8faf8faf8faf8faf8faf8fa
def w266:=0xfaf00000faf00000faf00000faf00000
def w267:=0xfaf0f0f0faf0f0f0faf0f0f0faf0f0f0
def w268:=0xfaffaaaafaffaaaafaffaaaafaffaaaa
def w269:=0xfc30fc30fc30fc30fc30fc30fc30fc30
def w270:=0xfcf00000fcf00000fcf00000fcf00000
def w271:=0xfcf0fcfcfcf0fcfcfcf0fcfcfcf0fcfc
def w272:=0xfdf0fdf0fdf0fdf0fdf0fdf0fdf0fdf0
def w273:=0xfdfff0f0fdfff0f0fdfff0f0fdfff0f0
def w274:=0xfeccaa88feccaa88feccaa88feccaa88
def w275:=0xfeccfac8feccfac8feccfac8feccfac8
def w276:=0xfeffaaaafeffaaaafeffaaaafeffaaaa
def w277:=0xfefffafafefffafafefffafafefffafa
def w278:=0xff005500ff005500ff005500ff005500
def w279:=0xff00cc00ff00cc00ff00cc00ff00cc00
def w280:=0xff00ffaaff00ffaaff00ffaaff00ffaa
def w281:=0xff030000ff030000ff030000ff030000
def w282:=0xff0c0000ff0c0000ff0c0000ff0c0000
def w283:=0xff33cc00ff33cc00ff33cc00ff33cc00
def w284:=0xff33f030ff33f030ff33f030ff33f030
def w285:=0xffcc00ccffcc00ccffcc00ccffcc00cc
def w286:=0xffccf0c0ffccf0c0ffccf0c0ffccf0c0
def w287:=0xffdd0000ffdd0000ffdd0000ffdd0000
def w288:=0xfff30000fff30000fff30000fff30000
def w289:=0xffff00ccffff00ccffff00ccffff00cc
def w290:=0xffff0a0affff0a0affff0a0affff0a0a
def w291:=0xffffaa88ffffaa88ffffaa88ffffaa88
def w292:=0xffffcc00ffffcc00ffffcc00ffffcc00
def w293:=0xffffffff00000000ffffffff00000000
def s1_T : Nat := 0x6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
theorem s1_B : baseOK s1_T s1_R s1_E = true := rfl
def s1_Z : List SliceD := []
theorem s1_Y : ∀ s ∈ s1_Z, SliceN true s1_R s1_T s := by
  intro s hs; cases hs
def s1_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s1_t : Tabs := (0,5,s1_C.map (mkCut true s1_Z),(RN (RN (RN (RL (1,0)) (RL (3,7))) (RL (2,0))) (RN (RL (6,7)) (RL (5,7)))),RE)
theorem s1_W : TabsP true s1_R s1_T s1_t := ⟨cutsGoodT s1_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s1_D0 : BTree StP := BL []
theorem s1_I0 : LevelNT true s1_T 0 s1_D0 := levelEmpty
noncomputable def s1_G1x0:=[([w4,w238],[1,2]),([w133,w2],[1,2])]
noncomputable def s1_D1:=(BL s1_G1x0)
theorem s1_C1x0 : K true s1_T s1_t 0 s1_D0 s1_G1x0 = true := rfl
theorem s1_I1 : LevelNT true s1_T 1 s1_D1 := (LL s1_B s1_W s1_I0 s1_C1x0)
noncomputable def s1_G2x0:=[([w34,w4,w2],[1,2,5,3,0]),([w4,w67,w2],[1,2,4]),([w131,w4,w2],[3,4,2]),([w5,w4,w2],[3,4,1,5,0])]
noncomputable def s1_D2:=(BL s1_G2x0)
set_option maxHeartbeats 0 in theorem s1_C2x0 : K true s1_T s1_t 1 s1_D1 s1_G2x0 = true := rfl
theorem s1_I2 : LevelNT true s1_T 2 s1_D2 := (LL s1_B s1_W s1_I1 s1_C2x0)
noncomputable def s1_G3x0:=[([w4,w2,w3],[1,2,3,4,5,0])]
noncomputable def s1_D3:=(BL s1_G3x0)
theorem s1_C3x0 : K true s1_T s1_t 2 s1_D2 s1_G3x0 = true := rfl
theorem s1_I3 : LevelNT true s1_T 3 s1_D3 := (LL s1_B s1_W s1_I2 s1_C3x0)
theorem s1_L : LowN true s1_R s1_T 4 := lowSearchT s1_B s1_I3 63 (rfl)
def s2_T : Nat := 0x2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
theorem s2_B : baseOK s2_T s2_R s2_E = true := rfl
def s2_Z : List SliceD := []
theorem s2_Y : ∀ s ∈ s2_Z, SliceN true s2_R s2_T s := by
  intro s hs; cases hs
def s2_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s2_t : Tabs := (0,8,s2_C.map (mkCut true s2_Z),(RN (RN (RN (RL (2,1)) (RL (2,0))) (RN (RL (5,1)) (RL (3,6)))) (RN (RN (RL (5,4)) (RL (5,6))) (RN (RL (5,7)) (RL (2,6))))),RE)
theorem s2_W : TabsP true s2_R s2_T s2_t := ⟨cutsGoodT s2_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s2_D0 : BTree StP := BL []
theorem s2_I0 : LevelNT true s2_T 0 s2_D0 := levelEmpty
noncomputable def s2_G1x0:=[([w249,w3],[1,2]),([w2,w251],[1,6])]
noncomputable def s2_D1:=(BL s2_G1x0)
theorem s2_C1x0 : K true s2_T s2_t 0 s2_D0 s2_G1x0 = true := rfl
theorem s2_I1 : LevelNT true s2_T 1 s2_D1 := (LL s2_B s2_W s2_I0 s2_C1x0)
noncomputable def s2_G2x0:=[([w131,w2,w3],[1,4,3]),([w128,w2,w3],[1,4,2,7,0]),([w2,w70,w3],[3,5,1,6,2,0]),([w24,w2,w3],[7,3,1])]
noncomputable def s2_D2:=(BL s2_G2x0)
set_option maxHeartbeats 0 in theorem s2_C2x0 : K true s2_T s2_t 1 s2_D1 s2_G2x0 = true := rfl
theorem s2_I2 : LevelNT true s2_T 2 s2_D2 := (LL s2_B s2_W s2_I1 s2_C2x0)
noncomputable def s2_G3x0:=[([w4,w2,w3],[2,5,4,8,3,0])]
noncomputable def s2_D3:=(BL s2_G3x0)
theorem s2_C3x0 : K true s2_T s2_t 2 s2_D2 s2_G3x0 = true := rfl
theorem s2_I3 : LevelNT true s2_T 3 s2_D3 := (LL s2_B s2_W s2_I2 s2_C3x0)
theorem s2_L : LowN true s2_R s2_T 4 := lowSearchT s2_B s2_I3 63 (rfl)
def s3_T : Nat := 0x2e2e2e2e2e2e2e2e2e2e2e2e2e2e2e2e
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
theorem s3_B : baseOK s3_T s3_R s3_E = true := rfl
def s3_Z : List SliceD := []
theorem s3_Y : ∀ s ∈ s3_Z, SliceN true s3_R s3_T s := by
  intro s hs; cases hs
def s3_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s3_t : Tabs := (0,4,s3_C.map (mkCut true s3_Z),(RN (RN (RL (1,0)) (RL (5,4))) (RN (RL (2,0)) (RL (5,7)))),RE)
theorem s3_W : TabsP true s3_R s3_T s3_t := ⟨cutsGoodT s3_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s3_D1 : BTree StP := BL []
theorem s3_I1 : LevelNT true s3_T 1 s3_D1 := levelEmpty
noncomputable def s3_G2x0:=[([w4,w2,w3],[1,2,4,3])]
noncomputable def s3_D2:=(BL s3_G2x0)
theorem s3_C2x0 : K true s3_T s3_t 1 s3_D1 s3_G2x0 = true := rfl
theorem s3_I2 : LevelNT true s3_T 2 s3_D2 := (LL s3_B s3_W s3_I1 s3_C2x0)
theorem s3_L : LowN true s3_R s3_T 3 := lowSearchT s3_B s3_I2 63 (rfl)
def s4_T : Nat := 0x2ac82ac82ac82ac82ac82ac82ac82ac8
def s4_R : List Nat := [0,1,2,3]
def s4_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
theorem s4_B : baseOK s4_T s4_R s4_E = true := rfl
def s4_Z : List SliceD := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,4,[1,3,2]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,4,[0,1,3]),(0xcccccccccccccccccccccccccccccccc,3,[0,2,3])]
theorem s4_Y : ∀ s ∈ s4_Z, SliceN true s4_R s4_T s := by
  unfold s4_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=1) s4_B s1_B s1_L rfl,mkSlice (w:=4) s4_B s2_B s2_L rfl,mkSlice (w:=2) s4_B s3_B s3_L rfl,by simp⟩
def s4_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RL (2,[])) (RL (1,[]))) (RN (RL (0,[])) (RL (0,[(0,0,2)]))))
def s4_t : Tabs := (4,12,s4_C.map (mkCut true s4_Z),(RN (RN (RN (RN (RL (9,8)) (RL (9,5))) (RL (6,4))) (RN (RN (RL (6,2)) (RL (7,14))) (RL (9,1)))) (RN (RN (RN (RL (3,2)) (RL (6,14))) (RL (3,1))) (RN (RN (RL (11,15)) (RL (11,10))) (RL (13,15))))),RE)
theorem s4_W : TabsP true s4_R s4_T s4_t := ⟨cutsGoodT s4_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s4_D2 : BTree StP := BL []
theorem s4_I2 : LevelNT true s4_T 2 s4_D2 := levelEmpty
noncomputable def s4_G3x0:=[([w202,w67,w2,w1],[9,11,1,2,5,14]),([w6,w4,w67,w1],[1,4,3,2,13])]
noncomputable def s4_D3:=(BL s4_G3x0)
theorem s4_C3x0 : K true s4_T s4_t 2 s4_D2 s4_G3x0 = true := rfl
theorem s4_I3 : LevelNT true s4_T 3 s4_D3 := (LL s4_B s4_W s4_I2 s4_C3x0)
noncomputable def s4_G4x0:=[([w4,w21,w2,w3,w1],[1,3,4,12,2,6,8,5,7,13]),([w6,w4,w2,w3,w1],[1,4,2,3,8,5,7,13,0]),([w4,w67,w2,w1],[1,9,10,2,3,4,6,16,5,15,13,0])]
noncomputable def s4_D4:=(BL s4_G4x0)
set_option maxHeartbeats 0 in theorem s4_C4x0 : K true s4_T s4_t 3 s4_D3 s4_G4x0 = true := rfl
theorem s4_I4 : LevelNT true s4_T 4 s4_D4 := (LL s4_B s4_W s4_I3 s4_C4x0)
noncomputable def s4_G5x0:=[([w4,w2,w3,w1],[1,15,6,7,2,10,14,3,8,4,13,0])]
noncomputable def s4_D5:=(BL s4_G5x0)
theorem s4_C5x0 : K true s4_T s4_t 4 s4_D4 s4_G5x0 = true := rfl
theorem s4_I5 : LevelNT true s4_T 5 s4_D5 := (LL s4_B s4_W s4_I4 s4_C5x0)
theorem s4_L : LowN true s4_R s4_T 6 := lowSearchT s4_B s4_I5 5 (rfl)
def s5_T : Nat := 0x1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
theorem s5_B : baseOK s5_T s5_R s5_E = true := rfl
def s5_Z : List SliceD := []
theorem s5_Y : ∀ s ∈ s5_Z, SliceN true s5_R s5_T s := by
  intro s hs; cases hs
def s5_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s5_t : Tabs := (0,8,s5_C.map (mkCut true s5_Z),(RN (RN (RN (RL (1,0)) (RL (4,5))) (RN (RL (3,5)) (RL (1,2)))) (RN (RN (RL (4,6)) (RL (3,7))) (RN (RL (4,0)) (RL (3,2))))),RE)
theorem s5_W : TabsP true s5_R s5_T s5_t := ⟨cutsGoodT s5_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s5_D0 : BTree StP := BL []
theorem s5_I0 : LevelNT true s5_T 0 s5_D0 := levelEmpty
noncomputable def s5_G1x0:=[([w252,w3],[1,2]),([w4,w237],[1,3,2])]
noncomputable def s5_D1:=(BL s5_G1x0)
theorem s5_C1x0 : K true s5_T s5_t 0 s5_D0 s5_G1x0 = true := rfl
theorem s5_I1 : LevelNT true s5_T 1 s5_D1 := (LL s5_B s5_W s5_I0 s5_C1x0)
noncomputable def s5_G2x0:=[([w4,w67,w3],[1,2,3,4,6,0]),([w203,w4,w3],[1,5,3]),([w4,w70,w3],[3,4,1]),([w212,w4,w3],[3,4,7,2,0])]
noncomputable def s5_D2:=(BL s5_G2x0)
set_option maxHeartbeats 0 in theorem s5_C2x0 : K true s5_T s5_t 1 s5_D1 s5_G2x0 = true := rfl
theorem s5_I2 : LevelNT true s5_T 2 s5_D2 := (LL s5_B s5_W s5_I1 s5_C2x0)
noncomputable def s5_G3x0:=[([w4,w2,w3],[1,2,4,6,8,5,0])]
noncomputable def s5_D3:=(BL s5_G3x0)
theorem s5_C3x0 : K true s5_T s5_t 2 s5_D2 s5_G3x0 = true := rfl
theorem s5_I3 : LevelNT true s5_T 3 s5_D3 := (LL s5_B s5_W s5_I2 s5_C3x0)
theorem s5_L : LowN true s5_R s5_T 4 := lowSearchT s5_B s5_I3 63 (rfl)
def s6_T : Nat := 0x1afe1afe1afe1afe1afe1afe1afe1afe
def s6_R : List Nat := [0,1,2,3]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
theorem s6_B : baseOK s6_T s6_R s6_E = true := rfl
def s6_Z : List SliceD := [(0xff00ff00ff00ff00ff00ff00ff00ff00,4,[0,1,2]),(0x33333333333333333333333333333333,4,[0,2,3]),(0x55555555555555555555555555555555,3,[2,1,3])]
theorem s6_Y : ∀ s ∈ s6_Z, SliceN true s6_R s6_T s := by
  unfold s6_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=8) s6_B s5_B s5_L rfl,mkSlice (w:=0) s6_B s1_B s1_L rfl,mkSlice (w:=0) s6_B s3_B s3_L rfl,by simp⟩
def s6_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RL (2,[])) (RL (0,[]))) (RN (RL (1,[])) (RL (0,[(1,0,1)]))))
def s6_t : Tabs := (4,12,s6_C.map (mkCut true s6_Z),(RN (RN (RN (RN (RL (2,0)) (RL (5,13))) (RL (4,0))) (RN (RN (RL (1,0)) (RL (7,13))) (RL (12,14)))) (RN (RN (RN (RL (2,10)) (RL (11,13))) (RL (12,13))) (RN (RN (RL (9,10)) (RL (6,14))) (RL (9,13))))),RE)
theorem s6_W : TabsP true s6_R s6_T s6_t := ⟨cutsGoodT s6_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s6_D2 : BTree StP := BL []
theorem s6_I2 : LevelNT true s6_T 2 s6_D2 := levelEmpty
noncomputable def s6_G3x0:=[([w4,w253,w70,w3],[10,5,4,3,13,14,15]),([w70,w3,w12,w1],[1,6,2,11,5])]
noncomputable def s6_D3:=(BL s6_G3x0)
theorem s6_C3x0 : K true s6_T s6_t 2 s6_D2 s6_G3x0 = true := rfl
theorem s6_I3 : LevelNT true s6_T 3 s6_D3 := (LL s6_B s6_W s6_I2 s6_C3x0)
noncomputable def s6_G4x0:=[([w4,w70,w3,w1],[5,10,11,2,1,7,4,14,16,13,0]),([w128,w4,w2,w3,w1],[7,2,1,12,3,6,4,8,9,13]),([w4,w2,w3,w12,w1],[9,2,1,7,6,8,3,13,0])]
noncomputable def s6_D4:=(BL s6_G4x0)
set_option maxHeartbeats 0 in theorem s6_C4x0 : K true s6_T s6_t 3 s6_D3 s6_G4x0 = true := rfl
theorem s6_I4 : LevelNT true s6_T 4 s6_D4 := (LL s6_B s6_W s6_I3 s6_C4x0)
noncomputable def s6_G5x0:=[([w4,w2,w3,w1],[3,15,1,5,14,6,8,9,7,2,4,13,0])]
noncomputable def s6_D5:=(BL s6_G5x0)
theorem s6_C5x0 : K true s6_T s6_t 4 s6_D4 s6_G5x0 = true := rfl
theorem s6_I5 : LevelNT true s6_T 5 s6_D5 := (LL s6_B s6_W s6_I4 s6_C5x0)
theorem s6_L : LowN true s6_R s6_T 6 := lowSearchT s6_B s6_I5 5 (rfl)
def s7_T : Nat := 0x2cc02cc02cc02cc02cc02cc02cc02cc
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,9,13),(3,1,9)]
theorem s7_B : baseOK s7_T s7_R s7_E = true := rfl
def s7_Z : List SliceD := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,4,[1,2,3])]
theorem s7_Y : ∀ s ∈ s7_Z, SliceN true s7_R s7_T s := by
  unfold s7_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=1) s7_B s5_B s5_L rfl,by simp⟩
def s7_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s7_t : Tabs := (1,0,s7_C.map (mkCut true s7_Z),RE,RE)
theorem s7_W : TabsP true s7_R s7_T s7_t := ⟨cutsGoodT s7_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s7_D3 : BTree StP := BL []
theorem s7_I3 : LevelNT true s7_T 3 s7_D3 := levelEmpty
noncomputable def s7_G4x0:=[([w4,w2,w3,w1],[1])]
noncomputable def s7_D4:=(BL s7_G4x0)
theorem s7_C4x0 : K true s7_T s7_t 3 s7_D3 s7_G4x0 = true := rfl
theorem s7_I4 : LevelNT true s7_T 4 s7_D4 := (LL s7_B s7_W s7_I3 s7_C4x0)
theorem s7_L : LowN true s7_R s7_T 5 := lowSearchT s7_B s7_I4 5 (rfl)
def s8_T : Nat := 0xefe0efe0efe0efe0efe0efe0efe0efe
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
theorem s8_B : baseOK s8_T s8_R s8_E = true := rfl
def s8_Z : List SliceD := [(0x55555555555555555555555555555555,3,[1,2,3])]
theorem s8_Y : ∀ s ∈ s8_Z, SliceN true s8_R s8_T s := by
  unfold s8_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s8_B s3_B s3_L rfl,by simp⟩
def s8_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s8_t : Tabs := (1,0,s8_C.map (mkCut true s8_Z),RE,RE)
theorem s8_W : TabsP true s8_R s8_T s8_t := ⟨cutsGoodT s8_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s8_D2 : BTree StP := BL []
theorem s8_I2 : LevelNT true s8_T 2 s8_D2 := levelEmpty
noncomputable def s8_G3x0:=[([w4,w2,w3,w1],[1])]
noncomputable def s8_D3:=(BL s8_G3x0)
theorem s8_C3x0 : K true s8_T s8_t 2 s8_D2 s8_G3x0 = true := rfl
theorem s8_I3 : LevelNT true s8_T 3 s8_D3 := (LL s8_B s8_W s8_I2 s8_C3x0)
theorem s8_L : LowN true s8_R s8_T 4 := lowSearchT s8_B s8_I3 5 (rfl)
def s9_T : Nat := 0xaca0aca0aca0aca0aca0aca0aca0aca
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,6,14)]
theorem s9_B : baseOK s9_T s9_R s9_E = true := rfl
def s9_Z : List SliceD := [(0xcccccccccccccccccccccccccccccccc,3,[0,2,3])]
theorem s9_Y : ∀ s ∈ s9_Z, SliceN true s9_R s9_T s := by
  unfold s9_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=2) s9_B s3_B s3_L rfl,by simp⟩
def s9_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s9_t : Tabs := (1,0,s9_C.map (mkCut true s9_Z),RE,RE)
theorem s9_W : TabsP true s9_R s9_T s9_t := ⟨cutsGoodT s9_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s9_D2 : BTree StP := BL []
theorem s9_I2 : LevelNT true s9_T 2 s9_D2 := levelEmpty
noncomputable def s9_G3x0:=[([w4,w2,w3,w1],[1])]
noncomputable def s9_D3:=(BL s9_G3x0)
theorem s9_C3x0 : K true s9_T s9_t 2 s9_D2 s9_G3x0 = true := rfl
theorem s9_I3 : LevelNT true s9_T 3 s9_D3 := (LL s9_B s9_W s9_I2 s9_C3x0)
theorem s9_L : LowN true s9_R s9_T 4 := lowSearchT s9_B s9_I3 5 (rfl)
def s10_T : Nat := 0xacacacacacacacacacacacacacacacac
def s10_R : List Nat := [0,1,2]
def s10_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
theorem s10_B : baseOK s10_T s10_R s10_E = true := rfl
def s10_Z : List SliceD := []
theorem s10_Y : ∀ s ∈ s10_Z, SliceN true s10_R s10_T s := by
  intro s hs; cases hs
def s10_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s10_t : Tabs := (0,6,s10_C.map (mkCut true s10_Z),(RN (RN (RN (RL (2,1)) (RL (5,1))) (RL (3,6))) (RN (RN (RL (2,0)) (RL (2,4))) (RL (5,4)))),RE)
theorem s10_W : TabsP true s10_R s10_T s10_t := ⟨cutsGoodT s10_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s10_D1 : BTree StP := BL []
theorem s10_I1 : LevelNT true s10_T 1 s10_D1 := levelEmpty
noncomputable def s10_G2x0:=[([w4,w2,w3],[2,4,5,1,3,6])]
noncomputable def s10_D2:=(BL s10_G2x0)
theorem s10_C2x0 : K true s10_T s10_t 1 s10_D1 s10_G2x0 = true := rfl
theorem s10_I2 : LevelNT true s10_T 2 s10_D2 := (LL s10_B s10_W s10_I1 s10_C2x0)
theorem s10_L : LowN true s10_R s10_T 3 := lowSearchT s10_B s10_I2 63 (rfl)
def s11_T : Nat := 0x2ccfaf802ccfaf802ccfaf802ccfaf8
def s11_R : List Nat := [0,1,2,3,4]
def s11_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,1,9),(4,2,18)]
theorem s11_B : baseOK s11_T s11_R s11_E = true := rfl
def s11_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,6,[0,1,4,3]),(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,6,[1,2,3,4]),(0xffff0000ffff0000ffff0000ffff0000,5,[0,1,2,3]),(0xaaaa0000aaaa0000aaaa0000aaaa0000,4,[1,2,3]),(0xf0f00000f0f00000f0f00000f0f0000,4,[0,1,3]),(0xcccccccccccccccccccccccccccccccc,4,[0,2,4,3]),(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a,4,[1,3,4]),(0x22222222222222222222222222222222,3,[3,2,4]),(0x55555555555555555555555555555555,4,[2,1,4,3]),(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c,3,[0,4,3]),(0x550055005500550055005500550055,3,[1,2,4]),(0x33003300330033003300330033003300,3,[0,2,4]),(0x44444444444444444444444444444444,3,[2,4,3])]
theorem s11_Y : ∀ s ∈ s11_Z, SliceN true s11_R s11_T s := by
  unfold s11_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s11_B s4_B s4_L rfl,mkSlice (w:=1) s11_B s6_B s6_L rfl,mkSlice (w:=16) s11_B s7_B s7_L rfl,mkSlice (w:=17) s11_B s5_B s5_L rfl,mkSlice (w:=16) s11_B s2_B s2_L rfl,mkSlice (w:=2) s11_B s8_B s8_L rfl,mkSlice (w:=1) s11_B s1_B s1_L rfl,mkSlice (w:=1) s11_B s3_B s3_L rfl,mkSlice (w:=0) s11_B s9_B s9_L rfl,mkSlice (w:=2) s11_B s3_B s3_L rfl,mkSlice (w:=0) s11_B s10_B s10_L rfl,mkSlice (w:=8) s11_B s3_B s3_L rfl,mkSlice (w:=2) s11_B s3_B s3_L rfl,by simp⟩
def s11_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RN (RL (11,[])) (RL (1,[(1,0,1),(1,0,2)]))) (RL (3,[(1,0,1)]))) (RN (RL (5,[])) (RL (1,[(1,0,1)])))) (RN (RN (RN (RL (4,[])) (RL (1,[(1,1,2),(0,4,3)]))) (RL (0,[(0,1,3)]))) (RN (RL (0,[])) (RL (1,[(3,0,2)]))))) (RN (RN (RN (RN (RL (12,[])) (RL (0,[(0,1,2),(1,0,4)]))) (RL (0,[(0,1,2),(3,4,0)]))) (RN (RL (2,[])) (RL (0,[(0,0,1)])))) (RN (RN (RN (RL (3,[])) (RL (2,[(2,0,1)]))) (RL (2,[(1,1,2),(3,4,0)]))) (RN (RL (0,[(0,1,2)])) (RL (2,[(3,2,3),(0,4,0)])))))) (RN (RN (RN (RN (RN (RL (10,[])) (RL (0,[(2,0,3),(3,4,2)]))) (RL (0,[(2,2,3),(3,4,0)]))) (RN (RL (1,[])) (RL (1,[(1,0,2)])))) (RN (RN (RN (RL (9,[])) (RL (3,[(3,0,1)]))) (RL (1,[(1,0,1),(0,3,4)]))) (RN (RL (1,[(3,2,3),(1,4,1)])) (RL (3,[(3,1,2)]))))) (RN (RN (RN (RN (RL (7,[])) (RL (6,[(0,0,2)]))) (RL (0,[(2,1,3),(0,1,2)]))) (RN (RL (8,[])) (RL (4,[(0,0,2)])))) (RN (RN (RN (RL (6,[])) (RL (5,[(1,0,1)]))) (RL (4,[(2,0,1)]))) (RN (RL (0,[(2,1,3)])) (RL (0,[(0,0,1),(0,1,2)])))))))
def s11_t : Tabs := (40,62,s11_C.map (mkCut true s11_Z),(RN (RN (RN (RN (RN (RN (RL (3,2)) (RL (11,26))) (RN (RL (25,17)) (RL (3,21)))) (RN (RN (RL (25,27)) (RL (25,1))) (RN (RL (19,21)) (RL (3,27))))) (RN (RN (RN (RL (4,20)) (RL (9,17))) (RN (RL (18,24)) (RL (18,0)))) (RN (RN (RL (4,1)) (RL (18,17))) (RN (RL (12,8)) (RL (6,20)))))) (RN (RN (RN (RN (RL (4,0)) (RL (14,10))) (RN (RL (6,2)) (RL (12,24)))) (RN (RN (RL (11,27)) (RL (23,29))) (RN (RL (19,20)) (RL (5,17))))) (RN (RN (RN (RL (18,2)) (RL (5,21))) (RN (RL (23,27)) (RL (18,20)))) (RN (RN (RL (23,21)) (RL (3,10))) (RL (13,29)))))) (RN (RN (RN (RN (RN (RL (9,1)) (RL (11,1))) (RN (RL (4,8)) (RL (14,2)))) (RN (RN (RL (3,1)) (RL (15,31))) (RN (RL (4,2)) (RL (4,21))))) (RN (RN (RN (RL (9,8)) (RL (9,24))) (RN (RL (15,27)) (RL (3,0)))) (RN (RN (RL (22,30)) (RL (22,2))) (RN (RL (11,10)) (RL (9,29)))))) (RN (RN (RN (RN (RL (25,29)) (RL (5,1))) (RN (RL (4,16)) (RL (25,8)))) (RN (RN (RL (25,24)) (RL (3,17))) (RN (RL (22,20)) (RL (3,16))))) (RN (RN (RN (RL (18,16)) (RL (9,10))) (RN (RL (14,30)) (RL (18,10)))) (RN (RN (RL (18,26)) (RL (23,31))) (RL (19,27))))))),RE)
theorem s11_W : TabsP true s11_R s11_T s11_t := ⟨cutsGoodT s11_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s11_D2 : BTree StP := BL []
theorem s11_I2 : LevelNT true s11_T 2 s11_D2 := levelEmpty
noncomputable def s11_G3x0:=[([w9,w275,w1,w0],[27,3,4,5,22,23,63]),([w6,w20,w28,w0],[8,1,5,7,23,64]),([w184,w4,w9,w0],[16,2,6,22,3,13,5,21]),([w3,w14,w274,w1],[3,16,5,33,1,27,18,6]),([w6,w20,w40,w0],[8,5,7,27,71]),([w185,w4,w3,w14],[6,2,3,39,21,18,13,65]),([w19,w20,w23,w0],[6,4,1,17,66])]
noncomputable def s11_D3:=(BL s11_G3x0)
set_option maxHeartbeats 0 in theorem s11_C3x0 : K true s11_T s11_t 2 s11_D2 s11_G3x0 = true := rfl
theorem s11_I3 : LevelNT true s11_T 3 s11_D3 := (LL s11_B s11_W s11_I2 s11_C3x0)
noncomputable def s11_G4x0:=[([w2,w3,w85,w13,w0],[8,3,6,5,7,26,23,17,11,64,66,68,69]),([w4,w20,w1,w35,w0],[2,12,3,4,21,6,68]),([w4,w153,w9,w7,w0],[6,22,5,3,21,16,13,28,27,66,63,0]),([w182,w2,w9,w1,w0],[1,3,2,16,5,22,7,63,65,72,67]),([w95,w3,w12,w1,w0],[8,5,21,7,13,4,66,11,64]),([w4,w68,w9,w1,w0],[1,5,63,68,66,8,64,67]),([w33,w2,w9,w1,w290],[10,23,2,27,22,5,7,70,68,65])]
noncomputable def s11_G4x1:=[([w4,w2,w273,w1,w0],[6,22,8,2,20,1,68,73,64]),([w4,w3,w152,w14,w7],[6,3,39,21,32,28,2,13,23,65,63,0]),([w4,w2,w148,w1,w0],[6,11,20,8,2,1,70,21,74,71,63]),([w2,w3,w261,w1,w0],[8,2,5,16,13,4,65,67,68]),([w2,w53,w277,w1,w0],[8,23,20,2,10,1,12,13,69,74]),([w4,w47,w9,w1,w0],[28,6,22,5,1,63,64,13,68,66]),([w2,w16,w73,w1,w0],[13,1,8,14,2,5,11,65,63,67]),([w2,w74,w156,w1,w0],[23,20,1,2,8,13,63,10,22,7,69]),([w22,w2,w148,w1,w0],[6,11,20,8,9,1,64,63,73])]
noncomputable def s11_G4x2:=[([w4,w11,w105,w20,w1],[6,8,16,25,23,13,1,2,66,65,73]),([w12,w52,w1,w7,w0],[6,7,13,4,22,8,64,5,66]),([w12,w9,w1,w7,w0],[1,4,5,22,12,64,55,8,66,67,65]),([w2,w14,w9,w86,w1],[27,23,2,10,1,6,81,70]),([w12,w10,w1,w35,w0],[1,12,13,4,2,23,65]),([w12,w10,w1,w55,w0],[1,12,13,4,5,22,66]),([w18,w4,w2,w23,w17],[1,2,9,10,6,3,20,13,11,68,63,70]),([w125,w2,w74,w1,w0],[2,20,22,1,23,8,3,4,13,63,7])]
noncomputable def s11_G4x3:=[([w6,w3,w14,w62,w1],[3,10,2,15,6,1,33,39,13,18,65]),([w3,w14,w62,w1,w7],[3,16,15,39,33,1,13,23,6,2,65,0]),([w2,w14,w9,w62,w1],[27,23,2,1,3,6,22,5,13,66,65,70]),([w2,w69,w14,w9,w1],[2,1,23,22,3,5,6,13,65,70]),([w38,w2,w12,w51,w1],[8,13,6,22,1,4,65,2,30]),([w2,w3,w61,w276,w1],[8,3,2,6,65,69,22,13,18,64]),([w31,w2,w40,w1,w0],[8,6,16,4,5,9,24,65,64,68,70,73])]
noncomputable def s11_G4x4:=[([w12,w10,w13,w7,w0],[1,4,13,12,27,2,26,17,22]),([w6,w18,w4,w60,w0],[6,20,1,7,4,2,8,13,33,68,63,64]),([w4,w59,w2,w16,w0],[1,20,11,8,6,18,13,64,63,67,71])]
noncomputable def s11_G4x5:=[([w22,w11,w3,w13,w0],[4,6,3,9,28,7,69,66,65,63]),([w78,w22,w2,w3,w0],[3,1,17,7,19,63,4,71]),([w81,w11,w3,w1,w0],[1,3,16,9,28,5,4,18,31,68,67,63]),([w81,w2,w1,w0,w17],[6,8,23,20,3,22,9,29,68,70,73]),([w4,w54,w1,w7,w0],[1,20,3,22,6,8,66,63,68]),([w93,w10,w1,w0],[1,8,2,23,7,13,31,4,67,63,81,79]),([w8,w5,w2,w28,w0],[10,15,4,3,1,69,64,70]),([w120,w2,w16,w1,w0],[8,1,3,2,11,10,9,18,41,63,70,67]),([w6,w116,w4,w3,w14],[6,3,1,5,7,25,23,18,13,39,68,63,0]),([w3,w144,w1,w7,w0],[7,24,8,21,4,13,66,5,64]),([w9,w86,w1,w7,w0],[5,13,4,1,22,12,66,64,0])]
noncomputable def s11_G4x6:=[([w44,w2,w12,w14,w1],[6,4,7,1,27,13,65,2]),([w4,w14,w9,w1,w7],[6,5,3,29,1,28,13,27,63,2,66,68]),([w6,w115,w4,w9,w0],[1,5,23,10,6,3,37,2,13,22,7,63,0]),([w4,w9,w13,w7,w0],[6,4,3,12,28,2,17,63]),([w4,w9,w1,w87,w0],[6,22,5,1,8,68,64,13,63,67]),([w11,w3,w85,w1,w0],[4,6,16,3,9,8,5,31,55,66,68]),([w6,w18,w4,w9,w0],[1,5,3,6,10,2,37,13,38,68,67,63]),([w4,w3,w14,w13,w7],[6,3,9,28,2,13,64,38,23,17,65,63,68]),([w36,w2,w14,w9,w1],[1,27,23,2,10,5,13,66,65,69])]
noncomputable def s11_G4x7:=[([w4,w2,w61,w53,w1],[6,8,2,22,20,3,1,68,13,18]),([w80,w2,w1,w0,w17],[6,8,16,20,3,9,24,29,68,73,70]),([w43,w4,w3,w14,w1],[1,3,7,2,6,63,25,13,18,67,65,66]),([w4,w2,w106,w14,w1],[6,3,7,2,23,1,66,13,65]),([w8,w15,w22,w3,w0],[6,4,3,14,8,69,7,63,68]),([w4,w2,w9,w61,w1],[6,5,3,2,68,13,1,18,66,67]),([w6,w4,w14,w9,w1],[6,10,2,5,3,1,13,18,67,68,63,66]),([w4,w2,w41,w54,w1],[6,8,2,23,20,1,3,68,13,66]),([w93,w3,w1,w7,w0],[7,13,4,31,8,21,66,5,63,64]),([w4,w2,w71,w14,w1],[6,5,11,3,1,2,14,13,65]),([w4,w2,w16,w61,w1],[6,20,11,3,1,8,14,2,13,71])]
noncomputable def s11_G4x8:=[([w2,w37,w28,w1,w0],[8,4,1,5,9,6,11,7,70]),([w6,w12,w14,w10,w1],[6,1,7,22,13,10,4,2,65]),([w2,w12,w53,w1,w0],[8,2,5,1,23,12,68,67,72,74]),([w2,w12,w155,w1,w0],[6,17,5,7,68,66,22,64]),([w4,w2,w9,w41,w1],[6,5,3,2,68,13,1,18,67,63]),([w6,w19,w20,w0],[1,4,7,22,27,6,8,17,23,64,66,0]),([w80,w11,w3,w1,w0],[16,9,15,5,1,3,4,18,31,68,63,73]),([w8,w2,w3,w40,w0],[9,14,31,8,4,11,6,27,69,64,68])]
noncomputable def s11_G4x9:=[([w2,w139,w9,w1,w0],[23,10,1,3,2,70,67,44,66,63]),([w8,w5,w2,w37,w0],[10,8,6,3,67,64,33,70]),([w6,w4,w3,w14,w167],[6,3,16,1,24,2,25,21,13,33,4,18,71,64]),([w2,w3,w40,w13,w0],[8,4,1,12,9,5,7,27,64,11]),([w32,w22,w2,w3,w0],[6,4,8,3,11,63,1,26,64,69,71]),([w224,w2,w16,w1,w0],[1,3,8,14,2,20,11,63,72,71])]
noncomputable def s11_G4x10:=[([w8,w81,w2,w3,w0],[9,6,3,8,31,11,14,17,4,26,68,64]),([w4,w20,w1,w23,w0],[6,3,4,7,63,66,64,0]),([w2,w20,w28,w1,w0],[8,4,1,5,6,23,7,22,65,64,0]),([w2,w72,w10,w1,w0],[16,2,31,7,13,27,8,63,71,69]),([w6,w26,w3,w28,w0],[1,8,5,7,14,15,64,11,68,0]),([w8,w2,w3,w85,w0],[8,3,1,14,31,11,7,26,69,4,66,68]),([w15,w22,w3,w13,w0],[6,4,3,12,8,9,63])]
noncomputable def s11_G4x11:=[([w39,w2,w16,w1,w0],[8,14,2,20,11,1,3,63,72,65]),([w5,w2,w71,w1,w0],[1,5,11,14,2,66,75]),([w188,w2,w71,w1,w0],[5,11,14,2,27,1,66,65]),([w121,w2,w9,w1,w0],[1,16,15,10,2,3,69,67,63]),([w119,w2,w16,w1,w0],[8,1,14,2,10,3,70,67,63]),([w12,w10,w1,w23,w0],[1,12,13,4,2,17,66]),([w12,w10,w1,w42,w0],[1,22,13,7,4,63,65]),([w33,w2,w9,w1,w0],[23,2,27,22,1,66,7,65,67]),([w5,w2,w1,w23,w17],[6,2,9,10,1,20,3,18,11,70,66,68]),([w5,w2,w53,w1,w0],[1,20,8,2,16,68,38,63,72,74,67]),([w181,w2,w53,w1,w0],[20,8,23,2,1,3,38,22,7,63,72,65])]
noncomputable def s11_G4x12:=[([w114,w2,w14,w10,w1],[23,2,1,6,27,81,70,85]),([w92,w2,w16,w1,w0],[1,3,8,14,2,20,11,63,72,65]),([w56,w2,w9,w1,w0],[1,3,27,23,2,10,5,7,67,72])]
noncomputable def s11_G4x13:=[([w5,w2,w54,w1,w0],[1,2,20,6,68,66,18,37,85,64]),([w33,w2,w54,w1,w0],[8,22,2,1,6,85,21,18,65,66,64]),([w204,w2,w3,w1,w0],[8,13,2,16,10,4,64,27,73,75]),([w5,w2,w41,w1,w17],[6,8,2,16,20,3,68,13,73]),([w5,w2,w50,w1,w0],[6,11,20,8,2,1,21,66,65,67,70]),([w5,w2,w103,w1,w17],[6,8,2,20,3,1,13,21,7,18,67,68,65]),([w39,w2,w50,w1,w0],[11,20,8,2,6,1,3,21,18,72,65]),([w113,w4,w3,w14,w7],[2,28,6,3,32,14,24,13,33,4,64]),([w8,w4,w3,w14,w7],[32,3,2,28,6,20,13,33,4,63,64,65])]
noncomputable def s11_G4x14:=[([w2,w20,w40,w1,w0],[8,5,23,7,27,64,4,6,22,0]),([w6,w19,w3,w20,w0],[7,5,6,8,1,32,63,27,37,64,68,0]),([w5,w2,w147,w1,w0],[6,8,2,20,11,1,4,21,67,66,64]),([w8,w80,w2,w3,w0],[9,15,31,11,14,17,4,6,68,64]),([w5,w2,w149,w1,w0],[6,8,2,20,11,1,4,21,18,66,69,64]),([w5,w2,w104,w1,w17],[6,8,2,17,1,21,7,68,66,70,65]),([w29,w2,w50,w1,w0],[6,11,20,8,2,1,21,63,65,72,64]),([w6,w56,w3,w14,w1],[3,1,7,24,6,27,10,13,18,2,65,66])]
noncomputable def s11_G4x15:=[([w26,w19,w3,w23,w0],[9,6,4,1,3,17,63,0]),([w33,w2,w14,w9,w1],[27,23,2,79,1,6,22,3,66,65]),([w15,w48,w12,w1,w0],[4,12,1,13,17,2,66]),([w5,w2,w41,w54,w1],[6,8,2,16,3,68,85,66]),([w45,w11,w20,w1,w0],[2,23,1,6,45,38,27,8,20,68,66,85]),([w8,w12,w10,w7,w0],[13,27,6,2,16,22,21,7,26,12,4,66,64]),([w22,w2,w3,w23,w0],[1,4,17,3,9,63,26,7,71]),([w33,w2,w9,w41,w1],[27,23,2,3,22,6,13,1,7,67,65,66]),([w114,w2,w10,w1,w0],[1,23,2,7,85,8,81]),([w11,w3,w40,w1,w0],[14,4,6,15,5,8,68,9,31,69,65]),([w56,w2,w14,w9,w1],[27,23,2,10,13,1,7,66,65])]
noncomputable def s11_G4x16:=[([w5,w11,w20,w1,w0],[2,6,3,15,5,45,38,8,21,18,37,69,65]),([w38,w6,w12,w10,w1],[6,1,7,22,2,13,8,65]),([w2,w16,w72,w1,w0],[13,8,1,2,10,11,9,41,69,67,74]),([w39,w2,w72,w1,w0],[8,2,16,10,7,13,20,75,69,64]),([w5,w2,w1,w109,w0],[6,8,2,20,10,4,1,21,37,70,74,67]),([w5,w2,w1,w166,w0],[6,2,5,68,4,1,67,18,37]),([w5,w2,w1,w164,w0],[6,2,14,20,7,4,1,66,67]),([w4,w10,w1,w23,w17],[6,2,4,10,1,5,7,11,70,66,68,63])]
noncomputable def s11_G4x17:=[([w5,w2,w1,w63,w109],[6,8,2,16,10,4,75]),([w5,w2,w1,w63,w17],[6,8,2,20,3,1,13,21,18,7,70,68,65]),([w6,w5,w9,w1,w0],[1,5,10,2,66,38,18,37,67,68,63,64,65]),([w6,w33,w9,w1,w0],[5,1,27,10,2,23,38,18,7,22,63,66,64,65]),([w2,w12,w154,w1,w0],[1,12,8,2,31,21,22,67,17,64,66])]
noncomputable def s11_G4x18:=[([w5,w9,w1,w7,w0],[1,5,9,24,15,16,27,38,21,65,66,63,67]),([w6,w5,w60,w1,w0],[1,4,20,7,17,2,8,68,66]),([w33,w9,w1,w7,w0],[5,1,29,22,27,10,23,38,21,7,66,63])]
noncomputable def s11_D4:=(BN (BN (BN (BN (BL s11_G4x0) (BL s11_G4x1)) (BN (BL s11_G4x2) (BL s11_G4x3))) (BN (BN (BN (BL s11_G4x4) (BL s11_G4x5)) (BL s11_G4x6)) (BN (BL s11_G4x7) (BL s11_G4x8)))) (BN (BN (BN (BL s11_G4x9) (BL s11_G4x10)) (BN (BN (BL s11_G4x11) (BL s11_G4x12)) (BN (BL s11_G4x13) (BL s11_G4x14)))) (BN (BL s11_G4x15) (BN (BN (BL s11_G4x16) (BL s11_G4x17)) (BL s11_G4x18)))))
set_option maxHeartbeats 0 in theorem s11_C4x0 : K true s11_T s11_t 3 s11_D3 s11_G4x0 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C4x1 : K true s11_T s11_t 3 s11_D3 s11_G4x1 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C4x2 : K true s11_T s11_t 3 s11_D3 s11_G4x2 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C4x3 : K true s11_T s11_t 3 s11_D3 s11_G4x3 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C4x4 : K true s11_T s11_t 3 s11_D3 s11_G4x4 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C4x5 : K true s11_T s11_t 3 s11_D3 s11_G4x5 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C4x6 : K true s11_T s11_t 3 s11_D3 s11_G4x6 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C4x7 : K true s11_T s11_t 3 s11_D3 s11_G4x7 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C4x8 : K true s11_T s11_t 3 s11_D3 s11_G4x8 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C4x9 : K true s11_T s11_t 3 s11_D3 s11_G4x9 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C4x10 : K true s11_T s11_t 3 s11_D3 s11_G4x10 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C4x11 : K true s11_T s11_t 3 s11_D3 s11_G4x11 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C4x12 : K true s11_T s11_t 3 s11_D3 s11_G4x12 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C4x13 : K true s11_T s11_t 3 s11_D3 s11_G4x13 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C4x14 : K true s11_T s11_t 3 s11_D3 s11_G4x14 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C4x15 : K true s11_T s11_t 3 s11_D3 s11_G4x15 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C4x16 : K true s11_T s11_t 3 s11_D3 s11_G4x16 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C4x17 : K true s11_T s11_t 3 s11_D3 s11_G4x17 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C4x18 : K true s11_T s11_t 3 s11_D3 s11_G4x18 = true := rfl
theorem s11_I4 : LevelNT true s11_T 4 s11_D4 := (LN (LN (LN (LN (LL s11_B s11_W s11_I3 s11_C4x0) (LL s11_B s11_W s11_I3 s11_C4x1)) (LN (LL s11_B s11_W s11_I3 s11_C4x2) (LL s11_B s11_W s11_I3 s11_C4x3))) (LN (LN (LN (LL s11_B s11_W s11_I3 s11_C4x4) (LL s11_B s11_W s11_I3 s11_C4x5)) (LL s11_B s11_W s11_I3 s11_C4x6)) (LN (LL s11_B s11_W s11_I3 s11_C4x7) (LL s11_B s11_W s11_I3 s11_C4x8)))) (LN (LN (LN (LL s11_B s11_W s11_I3 s11_C4x9) (LL s11_B s11_W s11_I3 s11_C4x10)) (LN (LN (LL s11_B s11_W s11_I3 s11_C4x11) (LL s11_B s11_W s11_I3 s11_C4x12)) (LN (LL s11_B s11_W s11_I3 s11_C4x13) (LL s11_B s11_W s11_I3 s11_C4x14)))) (LN (LL s11_B s11_W s11_I3 s11_C4x15) (LN (LN (LL s11_B s11_W s11_I3 s11_C4x16) (LL s11_B s11_W s11_I3 s11_C4x17)) (LL s11_B s11_W s11_I3 s11_C4x18)))))
noncomputable def s11_G5x0:=[([w2,w3,w85,w1,w0],[68,5,6,3,11,8,4,16,9,32,26,72,73,0]),([w8,w57,w5,w2,w3,w0],[10,15,11,24,14,9,70,17,13,64,63,0]),([w4,w2,w68,w3,w13,w0],[1,19,9,39,7,3,64,13,17,23,66,63,74,68]),([w19,w4,w2,w16,w1,w0],[9,20,11,8,1,63,70,2,69,74]),([w4,w2,w138,w3,w13,w0],[1,4,12,36,10,7,63,64,25,71]),([w18,w4,w2,w60,w1,w0],[6,7,15,1,11,4,20,68,67,64,70,63,0]),([w22,w2,w3,w1,w0],[68,64,4,6,9,63,3,72,73,71]),([w6,w25,w3,w12,w1,w0],[7,31,1,4,63,64,27,8,66,68,0]),([w5,w58,w2,w3,w1,w0],[10,2,1,3,8,69,65,18,70,0]),([w19,w4,w2,w9,w1,w0],[25,4,5,22,1,16,65,63,66,64,0]),([w22,w2,w3,w13,w0],[64,4,9,19,1,12,5,7,28,14,63,68,0]),([w81,w2,w3,w1,w0],[68,5,64,6,9,11,3,16,4,18,71,70,73,0])]
noncomputable def s11_G5x1:=[([w25,w2,w3,w12,w13,w0],[4,1,12,2,8,5,7,64,9,67,27,11,65,66]),([w94,w2,w3,w12,w1,w0],[8,7,31,4,1,13,16,66,27,63,68,64]),([w5,w32,w2,w3,w1,w0],[10,2,15,1,3,24,11,64,21,18,70,63,66,67,0]),([w8,w5,w2,w3,w7,w0],[32,31,9,2,11,14,1,19,3,21,13,12,67,64,0]),([w8,w19,w29,w2,w3,w0],[10,4,8,3,2,69,1,14,16,9,27,64]),([w4,w2,w9,w1,w0],[63,1,22,23,2,67,66,77,74,0]),([w4,w2,w106,w1,w0],[64,63,1,7,5,15,10,3,66,21,75]),([w78,w4,w2,w3,w13,w0],[3,1,12,9,4,2,19,5,7,64,63]),([w78,w4,w2,w3,w1,w0],[29,1,12,9,7,3,63,64,13,19,20]),([w6,w4,w100,w3,w1,w0],[19,7,1,63,3,64,13,33,20,71,66]),([w4,w2,w53,w1,w0],[63,1,20,25,16,2,22,10,12,68,8,74,72,71,75,0]),([w36,w124,w2,w1,w0],[86,66,7,63,1,65,21,8,69,64])]
noncomputable def s11_G5x2:=[([w4,w2,w150,w1,w0],[63,1,7,3,65,5,66,64,73]),([w4,w2,w151,w1,w0],[63,1,7,3,65,5,66,64,75]),([w24,w4,w2,w16,w1,w0],[14,2,20,11,1,8,59,66,25,74,63,71]),([w11,w3,w12,w1,w7,w0],[16,13,6,4,5,9,31,66,8,12,65,0]),([w5,w2,w3,w1,w63,w0],[8,2,1,12,3,10,13,65,18,37,96,64,70,0]),([w8,w39,w2,w3,w1,w0],[10,3,8,1,24,9,80,16,64,13,73,27,18,70,0]),([w8,w5,w2,w16,w1,w0],[10,1,8,2,67,20,64,9,63,69,0]),([w4,w2,w3,w1,w63],[63,1,3,5,65,2,4,99,64,75]),([w4,w2,w142,w1,w0],[63,1,7,3,65,2,5,76,64,75]),([w4,w3,w10,w1,w23,w0],[6,2,26,9,10,12,17,1,35,15,7,63,70,0]),([w4,w3,w10,w1,w42,w0],[6,7,1,26,10,9,63,33,22,65,0]),([w4,w2,w3,w1,w165],[63,1,3,65,2,4,68,12,16]),([w227,w2,w3,w1,w0],[66,7,3,4,65,63,5,64,72]),([w200,w2,w3,w1,w0],[63,7,3,65,4,66,5,64,72]),([w4,w11,w3,w13,w7,w0],[6,3,4,9,12,2,64,8,7,17,69,63,0]),([w78,w4,w2,w3,w7,w0],[1,3,7,5,19,12,14,13,17,64,66,0]),([w4,w2,w256,w1,w0],[63,1,7,3,65,2,12,68,16,75,72]),([w4,w2,w71,w1,w0],[63,1,5,11,3,25,14,2,10,66,12,75,0]),([w6,w4,w9,w1,w0],[63,1,5,3,4,10,12,2,66,67,23,17,82,0]),([w6,w18,w4,w11,w3,w0],[1,10,14,9,5,2,3,6,37,13,38,68,64,63,82,0]),([w4,w2,w153,w9,w1,w0],[1,22,25,5,3,2,63,13,8,23,7,66,67,0]),([w4,w11,w3,w1,w87,w0],[1,3,2,5,9,65,6,13,12,8,63,64,68,0]),([w235,w2,w3,w1,w0],[63,65,2,4,3,6,80,64,72,71]),([w4,w2,w16,w1,w0],[63,1,11,20,25,14,2,10,76,67,74,0]),([w8,w119,w2,w3,w1,w0],[10,15,3,1,2,69,5,9,18,70,67,74,0]),([w29,w4,w2,w84,w1,w0],[7,8,16,2,11,63,64,69,45,68,65]),([w8,w39,w2,w16,w1,w0],[10,8,2,24,1,14,20,9,18,41,80,67,64,69,0])]
noncomputable def s11_G5x3:=[([w117,w4,w2,w3,w1,w0],[6,8,2,3,11,5,1,4,7,13,25,21,18,72,71,64,63]),([w4,w2,w54,w1,w0],[66,20,23,6,2,8,10,1,64,22,85,63,68,0]),([w2,w16,w12,w1,w0],[10,1,2,5,8,14,11,76,67,9,65,63,66,0]),([w4,w2,w50,w1,w0],[6,8,20,11,2,16,10,1,93,9,74,63,70,71,0]),([w193,w4,w2,w3,w1,w0],[6,8,2,3,10,12,5,4,7,1,13,25,21,18,46,37,72,67]),([w194,w4,w2,w3,w1,w0],[6,15,2,3,12,10,1,5,68,4,13,18,37,67,63]),([w191,w4,w2,w3,w1,w0],[6,10,14,2,3,12,7,5,4,11,1,13,25,64,71]),([w6,w15,w4,w3,w27,w0],[1,12,18,17,4,14,7,63,8,3,67,71]),([w2,w3,w144,w1,w0],[66,7,14,2,15,24,8,13,4,1,10,74,63,72,0]),([w2,w9,w86,w1,w0],[79,2,23,5,10,1,13,4,22,63,66,67,74,0]),([w115,w4,w2,w9,w1,w0],[1,25,22,6,5,3,23,63,2,13,8,7,67,0]),([w91,w4,w2,w9,w1,w0],[12,17,1,3,5,68,13,18,2,67,77]),([w195,w4,w2,w3,w1,w0],[1,5,11,15,9,3,63,13,67,74,72]),([w192,w4,w2,w3,w1,w0],[7,1,10,17,11,3,63,68,13,25,5,74,72]),([w18,w4,w2,w16,w1,w0],[1,9,20,11,8,6,67,70,64]),([w2,w3,w73,w1,w0],[8,2,5,7,14,15,6,13,4,16,65,9,10,11,72]),([w4,w2,w3,w73,w1,w0],[15,2,11,5,4,65,7,64,72,63]),([w2,w16,w74,w1,w0],[10,2,20,14,1,11,13,8,76,9,63,69,67,74,0]),([w122,w4,w2,w16,w1,w0],[6,9,8,20,2,12,67,11,13,1,10,64])]
noncomputable def s11_G5x4:=[([w59,w2,w3,w12,w1,w0],[8,5,11,6,13,17,68,64,27,4,7,66,0]),([w19,w2,w3,w37,w1,w0],[9,5,6,1,63,64,70,33,65,69,0]),([w58,w29,w2,w3,w1,w0],[3,2,10,69,1,65,6,13,18,63,80,0]),([w57,w2,w3,w37,w1,w0],[8,5,11,14,15,9,70,74,0]),([w4,w2,w3,w51,w14,w1],[6,3,15,2,35,30,65,63,13,33,64,82,68]),([w4,w2,w3,w152,w14,w1],[6,3,10,39,2,7,1,13,25,18,16,56,65,84,67,63,0]),([w183,w4,w2,w3,w1,w0],[6,15,2,3,5,8,11,4,7,1,13,21,18,74,72,63,71]),([w18,w4,w2,w9,w1,w0],[1,25,5,3,6,14,10,63,67,22,70,0]),([w4,w2,w47,w3,w13,w0],[1,3,12,9,5,7,19,64,13,17,23,68,69,63])]
noncomputable def s11_G5x5:=[([w45,w5,w2,w1,w0,w17],[2,20,3,8,1,68,17,70,6,30,67,0]),([w19,w4,w2,w50,w1,w0],[8,20,11,9,16,1,69,6,74,2,47,70]),([w65,w4,w11,w3,w1,w0],[1,5,15,9,3,63,68,28,13,38,69,67,0]),([w18,w4,w2,w49,w1,w17],[1,8,9,11,3,6,20,67,7,70])]
noncomputable def s11_G5x6:=[([w4,w102,w3,w1,w7,w0],[6,3,4,8,21,10,31,64,12,66,68,0]),([w6,w12,w10,w1,w0],[1,12,7,22,13,2,4,66,17,65,8,83,67,0]),([w5,w2,w37,w1,w0],[65,3,5,11,70,8,9,10,16,67,64,0]),([w31,w4,w2,w28,w1,w0],[8,1,16,3,10,4,5,9,70,64,24,73]),([w187,w4,w2,w3,w1,w0],[6,15,2,3,11,5,8,76,7,1,13,21,18,63]),([w4,w2,w3,w37,w13,w0],[6,8,5,14,15,7,12,64,13,9,70,67,63]),([w6,w91,w4,w3,w1,w0],[1,3,5,17,6,7,2,8,25,4,13,33,18,68,66,64,82]),([w95,w4,w3,w1,w0],[64,4,15,63,3,1,5,10,12,68,66,0]),([w31,w22,w2,w3,w1,w0],[6,8,16,3,5,9,24,67,4,68,26,18,63,64,70,0]),([w4,w2,w3,w265,w1,w0],[32,11,5,65,63,7,68,13,64,34]),([w4,w2,w3,w264,w1,w0],[12,2,11,8,15,5,7,65,13,23,64,68,63]),([w8,w18,w29,w2,w3,w0],[10,1,24,8,14,9,80,16,67,13,27,63,64,70,69]),([w4,w2,w3,w258,w1,w0],[15,12,2,42,7,8,14,74,13,5,72,67])]
noncomputable def s11_G5x7:=[([w6,w4,w20,w1,w0],[63,7,3,4,64,25,66,8,5,65,0]),([w36,w2,w3,w1,w0],[66,7,3,64,69,65,63,5]),([w5,w46,w2,w3,w1,w0],[17,10,12,1,3,2,69,65,18,75,0]),([w8,w4,w2,w3,w28,w0],[10,1,15,14,11,4,2,24,70,8,64,67,63,0]),([w32,w4,w2,w3,w27,w0],[6,15,4,2,18,12,17,8,63,1,11,67,64]),([w97,w2,w3,w1,w35,w0],[3,1,2,5,65,4,63,69]),([w233,w2,w3,w1,w0],[63,7,3,65,4,66,5,64,72]),([w198,w2,w3,w1,w0],[66,7,3,64,69,65,63,5])]
noncomputable def s11_G5x8:=[([w24,w2,w20,w1,w0],[66,1,23,7,2,4,102,22,40]),([w4,w2,w141,w1,w0],[63,7,3,65,66,5,64,40,73]),([w2,w3,w12,w1,w35,w0],[10,2,13,1,12,4,5,68,37,67,65,66,0]),([w2,w3,w12,w1,w55,w0],[10,11,5,1,12,13,4,66,21,3,68,0]),([w36,w2,w9,w1,w0],[63,1,5,27,10,23,2,66,65,69,67,81,0])]
noncomputable def s11_G5x9:=[([w19,w2,w20,w1,w0],[64,4,22,1,63,6,8,7,40,12,27,21,66,65,0]),([w4,w2,w3,w1,w161],[63,1,3,5,65,4,66,64,75]),([w80,w2,w3,w1,w0],[68,5,6,64,9,11,3,16,4,18,70,73,65,0]),([w231,w2,w3,w1,w0],[68,64,4,6,9,63,3,70,73,65]),([w135,w2,w3,w1,w0],[90,64,4,9,63,3,6,65,72])]
noncomputable def s11_G5x10:=[([w4,w2,w3,w154,w1,w0],[1,19,12,8,2,11,63,21,22,71,17,64,0]),([w34,w4,w3,w13,w7,w0],[1,7,3,4,12,28,2,63,19,8,17,68]),([w4,w2,w3,w1,w286,w0],[6,3,10,2,5,4,12,68,1,26,37,73,63]),([w15,w4,w3,w48,w1,w0],[12,14,1,26,2,9,15,24,11,63,0]),([w77,w18,w4,w2,w3,w0],[1,9,5,11,3,6,14,10,16,8,7,13,26,70,63]),([w4,w11,w2,w3,w49,w1],[6,3,2,14,11,1,65,63,13,67,22,26,64,69]),([w18,w4,w83,w2,w3,w0],[1,5,11,6,3,2,8,14,21,13,10,25,67,63])]
noncomputable def s11_G5x11:=[([w26,w4,w3,w1,w35,w0],[32,3,4,10,9,6,12,2,71,65,0]),([w4,w2,w3,w1,w287,w0],[1,2,4,12,3,71,63,64]),([w24,w4,w3,w1,w35,w0],[4,3,2,21,9,10,39,65,69,63]),([w24,w4,w3,w1,w55,w0],[3,4,5,21,66,63,74]),([w2,w12,w51,w10,w1,w0],[5,30,27,22,1,13,2,65,8,7,4,63,66,0]),([w45,w5,w11,w3,w1,w0],[2,5,15,1,3,10,68,9,66,60,21,18,37,65,67,70]),([w4,w2,w3,w13,w159,w0],[1,3,15,4,12,9,7,2,17,63,64,69]),([w4,w2,w3,w1,w35,w0],[1,2,3,12,4,71,5,63,73]),([w4,w2,w3,w13,w55,w0],[1,3,12,10,4,9,2,26,17,63,64])]
noncomputable def s11_G5x12:=[([w93,w2,w3,w1,w0],[86,66,7,31,1,8,4,13,21,63,74,0]),([w64,w5,w2,w1,w0,w17],[8,10,20,29,16,70,1,9,24,67,64,0]),([w22,w2,w3,w1,w35,w0],[4,1,12,9,3,5,63,71,21,64]),([w8,w15,w4,w3,w7,w0],[6,3,2,4,32,12,14,73,21,7,63,0]),([w4,w11,w2,w14,w9,w1],[6,2,23,1,3,67,5,13,61,66,65,0]),([w117,w4,w2,w20,w1,w0],[6,8,16,2,25,22,3,5,7,13,18,46,74,66,73]),([w31,w4,w2,w20,w1,w0],[3,6,8,16,2,12,5,73,40,24,18,75,66,65,68]),([w5,w2,w143,w1,w0],[66,64,1,4,68,2,17,75,72]),([w2,w3,w14,w62,w1],[3,10,2,39,33,1,6,15,16,84,29,97,65,0]),([w65,w4,w2,w1,w0,w17],[9,6,16,20,3,68,12,70,8,2,1,21,24,63,0]),([w6,w36,w3,w1,w0],[63,1,7,3,4,64,28,10,5,66,65])]
noncomputable def s11_G5x13:=[([w12,w10,w1,w7,w0],[65,12,5,1,13,4,23,22,95,26,66,67,0]),([w8,w2,w3,w72,w1,w0],[10,13,8,6,4,2,69,7,27,9,80,64,0]),([w6,w5,w15,w3,w1,w0],[1,3,12,11,7,9,68,8,26,18,24,66,64,0]),([w8,w19,w4,w2,w84,w0],[10,1,11,24,8,2,23,16,14,7,9,26,63,69,64,70]),([w135,w2,w3,w107,w0],[90,63,3,1,4,9,8,5,11,27,69]),([w82,w2,w16,w1,w0],[63,1,3,11,8,24,2,48,10,76,70,67,0]),([w2,w12,w10,w13,w1,w0],[1,12,27,4,13,2,5,67,7,22,66,65,0]),([w4,w2,w51,w1,w0,w17],[6,8,22,20,4,2,1,30,13,64,21,29,63,68,70,71]),([w111,w22,w2,w3,w1,w0],[6,29,8,4,5,9,63,3,69,71,64]),([w6,w18,w4,w2,w0,w17],[6,20,19,1,2,9,4,12,8,63,34,24,68,67,0])]
noncomputable def s11_G5x14:=[([w21,w3,w12,w1,w7,w0],[11,5,30,4,13,64,8,7,68,66,0]),([w30,w8,w5,w2,w3,w0],[15,2,10,14,6,3,69,1,64,70,0]),([w44,w15,w4,w3,w1,w0],[26,4,12,7,17,6,63,65,8,69]),([w6,w22,w2,w3,w0],[63,1,7,65,4,14,3,17,68,64,0]),([w22,w11,w3,w1,w0],[63,3,5,4,9,28,6,14,31,68,69,66,0]),([w97,w2,w3,w13,w7,w0],[29,1,7,5,3,19,63,65,23,17,64,66,68]),([w15,w96,w4,w3,w1,w0],[12,4,3,17,2,11,63,65,71,69]),([w8,w98,w4,w2,w3,w0],[10,4,15,3,14,11,64,70,2,69,63])]
noncomputable def s11_G5x15:=[([w6,w26,w19,w3,w0],[64,4,9,14,7,1,5,8,17,6,3,63,32,0]),([w2,w3,w12,w13,w7,w0],[13,1,9,4,12,5,7,17,11,64,66,65,69,0]),([w8,w5,w19,w2,w3,w0],[10,15,2,1,3,69,14,9,70,64,63,0]),([w4,w2,w254,w3,w1,w0],[6,3,2,4,65,5,1,63,38,37,69]),([w58,w225,w4,w2,w1,w0],[6,10,2,16,8,3,11,7,69,52,76,70,80,65]),([w4,w2,w255,w3,w1,w0],[1,4,5,3,63,65,66]),([w38,w44,w4,w2,w3,w1],[7,1,9,19,4,6,2,63,71,8]),([w22,w21,w2,w3,w0],[63,30,11,4,3,68,17,16,64,9,23,71,0]),([w18,w4,w21,w2,w0,w17],[1,2,12,8,4,10,30,20,24,50,21,9,68,67,64]),([w22,w4,w11,w3,w1,w0],[4,3,9,28,5,10,63,66,65,67])]
noncomputable def s11_G5x16:=[([w8,w5,w25,w2,w3,w0],[10,15,1,3,2,24,32,14,11,17,13,9,18,64,63,67]),([w4,w21,w2,w3,w37,w0],[30,11,5,14,63,65,13,9,70,66]),([w6,w4,w2,w3,w37,w0],[7,30,5,14,63,65,13,33,70,68,64]),([w38,w6,w4,w3,w10,w1],[1,6,35,7,19,2,63,65,8,4,82,0]),([w90,w4,w2,w1,w0,w17],[6,22,1,20,8,68,63,9,2,51,13,64,34,73]),([w65,w4,w2,w3,w13,w0],[6,15,2,3,12,9,5,7,14,1,13,63,68,64]),([w4,w2,w47,w1,w0,w17],[6,22,20,3,1,68,13,8,21,9,2,70,63,0]),([w8,w2,w3,w12,w13,w1],[8,9,13,12,4,5,7,69,27,64]),([w22,w2,w3,w13,w7,w0],[4,19,1,12,7,5,3,64,63,69,71,0]),([w6,w94,w4,w3,w0],[63,1,7,3,4,64,15,10,5,21,66]),([w43,w25,w4,w3,w0],[63,1,7,3,4,64,15,10,5,21,66]),([w29,w2,w84,w1,w0],[63,7,10,6,16,2,80,8,11,64,69,70,65])]
noncomputable def s11_G5x17:=[([w4,w2,w3,w1,w281,w0],[1,3,12,10,4,9,2,63,25,7,73]),([w4,w2,w3,w14,w13,w1],[6,3,15,2,1,67,64,63,13,38,51,18,65,69,0]),([w4,w2,w3,w1,w282,w0],[3,1,12,15,4,2,10,63,5,68,73]),([w34,w4,w3,w1,w35,w0],[2,1,12,3,4,5,68,63,71,67]),([w4,w9,w1,w7,w0],[63,5,1,4,28,10,16,22,12,64,71,66,68,0]),([w4,w2,w248,w3,w1,w0],[1,3,5,11,10,9,63,13,26,75,72,74]),([w4,w2,w247,w3,w1,w0],[6,3,2,5,71,12,63,13,1,4,18,37,67,68]),([w43,w18,w4,w2,w3,w0],[7,1,14,9,6,19,2,63,37,13,38,20,64,68]),([w4,w2,w16,w13,w1,w0],[1,8,12,9,67,10,64,63,69])]
noncomputable def s11_G5x18:=[([w4,w3,w14,w1,w7],[65,3,6,16,68,28,1,29,63,82,13,33,15,64,0]),([w95,w4,w2,w3,w0],[63,68,2,3,65,4,66,73]),([w4,w2,w3,w158,w7,w0],[1,3,5,12,7,19,64,13,23,63,17,68,69]),([w4,w2,w3,w13,w7,w0],[1,19,12,7,3,2,63,64,13,23,20,17,68,69]),([w4,w2,w3,w1,w285,w0],[1,19,2,7,63,3,64,13,12,21,20,72]),([w4,w2,w9,w13,w1,w0],[1,25,4,12,3,10,2,63,67,0])]
noncomputable def s11_G5x19:=[([w5,w2,w3,w104,w1,w0],[8,2,1,3,10,17,11,65,18,70,66,0]),([w8,w4,w3,w10,w7,w0],[6,28,2,32,11,14,9,19,21,7,1,12,22,63,0]),([w4,w2,w14,w9,w1],[6,28,16,2,10,5,36,29,1,68,66,63,0]),([w2,w69,w9,w1,w0],[79,2,63,1,10,3,23,5,67,0]),([w39,w2,w3,w16,w1,w0],[8,14,2,11,5,10,15,3,72,0]),([w4,w11,w68,w3,w1,w0],[3,5,9,63,65,66,8,64,68,0]),([w64,w2,w3,w28,w1,w0],[10,5,9,4,6,11,70,1,7,65,90,64,0]),([w33,w2,w3,w9,w1,w0],[15,16,10,2,5,14,81,66,1,67])]
noncomputable def s11_G5x20:=[([w4,w11,w20,w1,w0],[79,16,63,5,8,3,6,12,23,66,65,0]),([w4,w21,w2,w3,w14,w1],[30,35,11,3,6,2,65,66,13,82,64]),([w6,w4,w3,w14,w1],[6,3,7,15,2,1,10,82,65,63,36,29,19,66,0]),([w6,w4,w2,w3,w14,w1],[1,19,7,6,3,2,63,65,15,13,18,66]),([w29,w2,w3,w16,w1,w0],[1,8,14,2,11,5,63,27,65,72,0]),([w4,w20,w1,w7,w0],[63,3,5,4,64,25,95,7,8,65,66,0]),([w5,w2,w3,w41,w1,w0],[2,10,16,3,6,86,13,18,65,68,0]),([w5,w2,w3,w103,w1,w0],[8,2,1,3,10,11,65,13,18,67,64,0]),([w5,w2,w3,w1,w23,w0],[10,2,1,12,3,9,17,26,18,7,66,70,0]),([w5,w2,w3,w1,w42,w0],[10,24,1,3,9,7,29,63,13,33,65]),([w4,w2,w3,w61,w1],[64,68,6,8,2,3,16,10,13,18,71,72,63,0]),([w207,w4,w2,w3,w1],[65,4,2,3,63,69,17,67,71])]
noncomputable def s11_G5x21:=[([w4,w2,w3,w41,w1],[68,64,6,8,2,3,16,10,13,18,86,71,66,0]),([w2,w12,w14,w10,w1],[6,2,23,1,7,27,22,65,84,77,13,67,0]),([w2,w48,w12,w1,w0],[66,7,14,1,2,12,11,27,4,13,9,0]),([w36,w3,w1,w7,w0],[63,3,5,1,4,64,10,12,28,7,66,0]),([w31,w4,w2,w3,w1,w23],[6,5,2,9,7,3,10,1,4,13,70,46,18,66,63,68]),([w4,w11,w47,w3,w1,w0],[1,3,5,9,63,65,13,38,8,64,69,68,67,0]),([w15,w4,w3,w20,w1,w0],[12,17,14,24,15,8,7,65,6,79,63]),([w2,w12,w52,w1,w0],[66,7,23,1,2,22,15,12,13,10,67,64,0]),([w2,w12,w9,w1,w0],[66,23,22,1,2,67,13,27,4,63,5,74,77,0]),([w215,w4,w2,w3,w1,w0],[3,1,2,10,8,11,65,4,13,18,22,72,64,63]),([w218,w4,w2,w3,w1,w0],[4,1,2,3,11,65,63,64,72]),([w216,w4,w2,w3,w1,w0],[3,1,12,2,10,8,42,4,13,65,18,62,72,64])]
noncomputable def s11_G5x22:=[([w11,w12,w10,w1,w0],[23,1,2,13,5,66,4,67,27,63,31,65,77,0]),([w56,w2,w3,w14,w1,w0],[3,10,2,15,16,6,13,18,20,67,81,65,72,0]),([w4,w2,w3,w23,w27,w0],[1,9,12,4,35,10,2,63,3,7,67]),([w214,w4,w2,w3,w1,w0],[3,1,2,10,8,4,11,65,76,63,64]),([w5,w2,w101,w3,w1,w0],[8,2,1,3,10,31,65,13,38,18,64,70,67,68,0]),([w116,w4,w2,w3,w14,w1],[6,29,10,1,3,39,7,16,2,13,25,57,65,67,63,0]),([w4,w242,w2,w3,w1,w0],[4,1,7,8,17,14,29,63,33,25,74,72,68]),([w92,w2,w3,w49,w1,w0],[8,3,14,2,10,1,13,27,22,64,80,72,67,0]),([w180,w4,w2,w3,w1],[64,9,29,63,1,3,8,67,69,25])]
noncomputable def s11_G5x23:=[([w5,w2,w20,w1,w0],[65,2,11,3,12,32,8,7,64,40,6,15,5,69,66,0]),([w4,w2,w3,w141,w1,w0],[7,5,63,65,66,64,40]),([w5,w2,w102,w3,w1,w0],[16,2,3,6,69,1,65,18,67,66,0]),([w44,w4,w2,w3,w14,w1],[1,15,19,7,6,29,63,65,33,2,82,0]),([w6,w4,w3,w20,w1,w0],[7,8,15,5,63,64,66,65,0]),([w8,w2,w12,w10,w1,w0],[1,13,27,2,31,4,67,63,7,22,66,65,0]),([w64,w8,w5,w2,w3,w0],[10,15,14,24,11,70,1,2,4,64,67,0]),([w30,w32,w4,w2,w3,w0],[15,36,17,4,2,8,11,64,66,1,69]),([w22,w2,w3,w40,w1,w0],[32,11,8,5,9,4,65,7,64,68,63]),([w129,w22,w2,w3,w1,w0],[3,9,4,1,11,64,6,63,31,68,73,65,0])]
noncomputable def s11_G5x24:=[([w6,w15,w3,w12,w1,w0],[1,13,12,4,7,17,2,8,66,65,67,0]),([w5,w21,w2,w1,w0,w17],[6,20,35,24,30,2,4,8,1,9,64,21,68,66]),([w4,w3,w14,w1,w7,w0],[6,3,9,28,16,10,65,13,1,38,23,20,2,68,63,64,0]),([w2,w3,w40,w1,w0],[68,5,14,6,8,4,9,16,7,11,64,27,73,0]),([w4,w2,w3,w40,w1,w0],[15,32,11,5,4,74,9,7,72,68,64,63]),([w6,w127,w4,w3,w1,w0],[19,4,5,6,7,1,17,2,8,33,65,66,64]),([w19,w2,w3,w20,w1,w0],[11,5,1,6,63,64,65,68,66,69,0]),([w6,w24,w4,w3,w27,w0],[7,31,14,4,64,70,66,15,63]),([w236,w2,w3,w1,w0],[68,64,4,6,9,63,3,72,73,71]),([w129,w4,w2,w3,w1,w0],[3,1,2,10,8,4,11,65,72,75,63,64,0]),([w234,w2,w3,w1,w0],[68,64,4,6,2,63,3,72,71]),([w4,w59,w2,w3,w27,w0],[1,15,5,6,4,7,8,33,67,18,64,63,68])]
noncomputable def s11_G5x25:=[([w4,w2,w140,w3,w27,w0],[1,15,11,5,8,4,2,63,68,18,7,64]),([w25,w32,w4,w2,w3,w0],[1,4,3,8,11,63,64,21,25,71,66]),([w8,w22,w2,w3,w0],[63,11,24,9,4,3,28,32,14,6,69,64,0]),([w36,w2,w3,w9,w1,w0],[1,10,16,24,2,66,14,81,27,67,0]),([w8,w18,w82,w2,w3,w0],[10,1,3,24,11,8,9,17,48,2,13,27,64,63,70,67])]
noncomputable def s11_G5x26:=[([w4,w2,w105,w20,w1,w0],[6,8,16,25,2,7,3,13,38,5,18,20,64,66,73,63,0]),([w5,w26,w11,w3,w1,w0],[10,2,6,3,32,69,28,45,8,18,65,71,0]),([w5,w24,w11,w3,w1,w0],[2,1,3,69,28,65,66,21,18,70]),([w5,w2,w1,w7,w0,w17],[6,20,3,24,1,29,4,9,68,21,8,2,70,0]),([w4,w21,w2,w3,w28,w0],[1,11,5,2,4,15,65,70,9,23,7,64,68]),([w6,w4,w2,w3,w28,w0],[5,1,7,14,9,4,65,70,11,66,64,0]),([w18,w32,w4,w2,w3,w0],[1,10,17,3,8,2,14,24,11,6,21,13,25,63,70]),([w15,w22,w3,w1,w0],[65,4,11,3,6,16,9,7,68,69,64,63,0])]
noncomputable def s11_G5x27:=[([w5,w2,w3,w13,w7,w0],[1,3,12,9,2,5,7,19,14,64,13,17,11,68]),([w5,w25,w2,w1,w0,w17],[6,31,29,1,20,8,68,4,9,2,34,64]),([w33,w11,w2,w3,w1,w0],[16,2,3,1,86,65,18,20,70,66,81,0]),([w4,w11,w9,w10,w1,w0],[6,23,2,1,67,10,25,27,65,66,68]),([w4,w11,w3,w48,w1,w0],[6,15,5,9,26,1,10,63,28,49,66,68,67]),([w6,w96,w4,w3,w1,w0],[1,7,3,4,63,25,8,71,64,66])]
noncomputable def s11_G5x28:=[([w5,w11,w2,w9,w1,w0],[1,16,2,3,67,10,66,68,0]),([w5,w83,w2,w3,w1,w0],[5,11,2,1,19,66,10,21,8,18,63,67,64]),([w4,w3,w10,w1,w35,w0],[6,14,2,15,5,10,68,12,9,65,63,0]),([w4,w3,w10,w1,w55,w0],[6,5,11,1,26,10,9,63,66,0]),([w6,w15,w4,w3,w1,w0],[4,3,7,63,66,65,8,26,64,69,67]),([w4,w3,w52,w1,w7,w0],[6,5,15,8,7,64,1,63,40,33,66,0]),([w4,w3,w9,w1,w7,w0],[1,5,9,28,14,68,63,15,38,64,67,66,0]),([w121,w11,w2,w3,w1,w0],[16,1,3,2,10,69,33,26,18,70,63,74,0]),([w33,w11,w2,w9,w1,w0],[23,2,10,1,3,67,27,22,44,20,66,81,65,0]),([w43,w15,w4,w3,w1,w0],[3,1,4,7,63,66,8,26,64,67,65])]
noncomputable def s11_G5x29:=[([w46,w4,w2,w20,w1,w0],[3,66,65,63,64,69,40]),([w4,w2,w3,w104,w1,w0],[1,4,3,63,65,64,66]),([w4,w2,w3,w150,w1,w0],[1,7,5,63,65,66,64]),([w4,w2,w3,w151,w1,w0],[1,7,5,63,65,66,64]),([w45,w4,w11,w3,w1,w0],[2,3,5,15,65,66,6,9,10,21,18,37,68,73]),([w5,w2,w3,w1,w63],[65,2,3,5,14,1,12,8,96,64,13,10,0]),([w33,w2,w3,w1,w0],[65,2,3,5,14,1,8,7,64,10,15,85,66,73]),([w39,w2,w3,w1,w0],[65,2,3,5,11,10,6,64,93,13,80,18]),([w5,w2,w16,w1,w0],[8,1,14,2,20,11,10,67,9,65,63,66,72,76,0]),([w4,w2,w3,w142,w1,w0],[1,2,7,5,63,65,76,64]),([w134,w4,w11,w3,w1,w0],[32,3,10,2,65,66,70,25,18,20,49,71,67]),([w77,w4,w3,w10,w1,w0],[6,26,5,2,1,11,10,9,25,8,16,7,63,70,65,66]),([w38,w4,w2,w3,w51,w1],[1,8,35,6,2,19,63,68,64,15,9,65,69,0]),([w6,w4,w3,w146,w1,w0],[1,3,4,15,7,63,68,66,64]),([w6,w4,w3,w52,w1,w0],[1,7,15,8,5,63,64,66,68]),([w15,w4,w3,w13,w7,w0],[12,3,4,6,2,9,64,17,63,69,0]),([w4,w2,w3,w71,w1,w0],[1,5,11,10,14,2,66,25,63,74,75,0]),([w6,w4,w3,w9,w1,w0],[1,5,10,2,63,82,25,66,67,64,68,0]),([w230,w2,w3,w1,w0],[63,65,2,3,6,69,80,13,71]),([w39,w2,w16,w1,w0],[8,14,2,20,11,10,1,3,9,29,93,63,76,65])]
noncomputable def s11_G5x30:=[([w45,w2,w20,w1,w0],[2,23,5,8,3,68,6,7,64,12,40,27,66,85,0]),([w15,w4,w3,w1,w162,w0],[12,4,3,32,6,7,63,65,64,69]),([w8,w24,w4,w3,w7,w0],[4,8,2,3,14,31,9,64,66,63,68]),([w5,w2,w9,w1,w0],[15,1,16,2,5,29,10,67,24,66,63,98,64,77,0]),([w43,w5,w2,w3,w1,w0],[7,2,19,1,66,64,38,9,18,20,37,65,63]),([w30,w2,w3,w28,w1,w0],[15,39,11,9,6,4,70,65,64,69,0]),([w58,w4,w2,w50,w1,w0],[6,10,16,2,8,76,20,74,52,69,75,0]),([w4,w2,w10,w1,w88,w0],[6,2,23,5,1,7,65,63,67,51,70]),([w4,w2,w3,w263,w1,w0],[1,8,4,3,11,63,64,25,21,66,73]),([w4,w2,w3,w106,w1,w0],[1,15,7,8,5,63,64,66,21]),([w209,w4,w2,w3,w1,w0],[4,6,5,11,8,2,35,1,21,50,63,71,74,72]),([w4,w2,w3,w1,w23,w17],[6,10,2,4,9,5,1,7,3,11,70,66,68,63,0]),([w4,w2,w3,w53,w1,w0],[1,5,8,2,14,68,63,38,25,74,72,0]),([w33,w2,w9,w1,w0],[27,23,2,5,10,1,29,22,67,81,66,63,64,65,85,0]),([w4,w2,w3,w155,w1,w0],[6,8,17,5,15,7,1,11,64,18,68,0])]
noncomputable def s11_G5x31:=[([w26,w2,w3,w28,w1,w0],[11,5,6,4,1,8,65,64,15,47,68,69,0]),([w4,w2,w3,w41,w1,w0],[6,3,2,10,86,71,13,1,18,59,64,66,68,63]),([w15,w4,w3,w1,w160,w0],[4,3,2,7,63,64,66,65,69]),([w201,w4,w2,w3,w1,w0],[4,1,8,3,11,6,64,63,25,43,66,71]),([w2,w12,w14,w10,w1,w0],[6,2,23,27,1,67,65,77,70,0]),([w32,w2,w3,w12,w1,w0],[8,2,4,6,13,12,17,1,66,27,21,11,67,64]),([w2,w3,w12,w1,w23,w0],[10,2,1,13,12,9,4,17,3,66,0]),([w2,w3,w12,w1,w42,w0],[10,7,13,1,9,4,11,63,65,0]),([w5,w2,w28,w1,w0],[65,3,5,70,8,11,9,7,16,10,67,64,0]),([w4,w2,w3,w103,w1,w0],[1,8,3,2,10,11,65,13,18,22,70,63,76,64]),([w4,w2,w3,w28,w13,w0],[1,15,4,39,7,8,64,9,67,11,70,74]),([w4,w2,w3,w267,w1,w0],[1,2,5,7,4,65,6,33,63,37,64,72]),([w29,w2,w3,w1,w0],[63,65,2,3,6,69,80,13,71]),([w6,w4,w10,w1,w0,w17],[6,5,19,1,2,4,22,63,8,34,20,68,67,66,0]),([w4,w2,w3,w13,w168,w0],[1,4,12,18,9,7,2,63,25,8,3,17,64,69,71]),([w56,w2,w3,w1,w0],[65,2,3,5,1,14,8,7,64,10,66,15,85]),([w4,w2,w48,w1,w0,w17],[6,4,2,14,25,12,1,5,19,24,20,63,75,68]),([w196,w2,w3,w1,w0],[63,7,3,65,2,4,5,71,73,64,75,0]),([w92,w2,w3,w1,w0],[65,2,3,5,11,6,10,64,93,13,80,18]),([w29,w2,w16,w1,w0],[63,1,20,11,10,14,2,8,69,64,76,67,0])]
noncomputable def s11_G5x32:=[([w4,w2,w250,w3,w1,w0],[6,8,3,2,31,68,64,13,1,73,18,71,0]),([w4,w2,w3,w1,w284,w0],[6,4,19,2,9,10,12,17,1,73,63])]
noncomputable def s11_G5x33:=[([w4,w3,w20,w1,w7,w0],[5,8,15,7,64,95,63,65,66]),([w8,w2,w3,w12,w7,w0],[14,31,13,1,9,2,16,11,12,7,8,3,4,66,69,0]),([w2,w3,w14,w10,w62,w1],[2,1,16,19,6,15,33,27,10,3,23,66,65,84,69]),([w4,w2,w14,w9,w10,w1],[6,2,23,1,5,67,26,68,66,84,65]),([w6,w18,w15,w4,w3,w0],[6,11,3,7,1,9,68,8,14,17,12,13,24,63,0]),([w15,w4,w83,w3,w1,w0],[6,4,2,3,12,17,1,11,66,9,26,67,65])]
noncomputable def s11_G5x34:=[([w4,w2,w3,w272,w1,w0],[15,1,5,2,8,7,30,64,18,37,68,66]),([w4,w2,w3,w54,w1,w0],[6,5,8,14,2,68,66,25,74,0]),([w8,w2,w16,w12,w1,w0],[10,1,8,13,2,67,5,9,63,76,64,0]),([w4,w2,w3,w266,w1,w0],[6,3,15,2,10,7,1,13,33,21,75,18,20,5,37,74,69]),([w4,w2,w3,w50,w1,w0],[6,5,11,8,2,14,15,3,76,74,63,71,0]),([w4,w2,w14,w9,w1,w0],[6,2,23,10,67,1,13,65,66,68,0]),([w4,w2,w49,w16,w1,w0],[6,8,14,2,10,67,13,20,64,76,0]),([w8,w2,w3,w73,w1,w0],[10,13,6,8,4,2,11,69,16,15,9,41,64,80,0]),([w8,w2,w16,w74,w1,w0],[10,8,2,11,1,13,14,20,9,41,63,69,70,64,67,0])]
noncomputable def s11_G5x35:=[([w15,w4,w20,w1,w0],[79,3,6,17,23,8,22,7,65,63]),([w130,w46,w4,w2,w1,w0],[3,1,63,65,69,64,66]),([w219,w4,w2,w3,w1,w0],[4,1,3,63,65,64,66]),([w26,w4,w3,w1,w23,w0],[3,4,10,9,6,7,63,1,66,69,74,0]),([w24,w4,w3,w1,w23,w0],[3,4,2,10,9,1,17,66,30,7,63,74]),([w24,w4,w3,w1,w42,w0],[4,3,7,17,9,10,1,63,33,71]),([w5,w2,w60,w1,w0],[65,2,20,11,29,6,15,68,67,1,64,72,0]),([w6,w4,w3,w14,w10,w1],[1,7,6,35,19,2,63,65,10,3,9,66,0]),([w36,w11,w3,w10,w1,w0],[16,2,26,5,10,86,66,27,14,49,70,65]),([w4,w2,w3,w61,w1,w0],[6,8,3,2,16,10,65,13,38,18,51,68,72,63]),([w4,w2,w3,w14,w1,w167],[6,3,10,1,24,29,16,13,33,25,4,56,2,63,71,67,64,0]),([w4,w2,w3,w1,w23,w0],[1,3,10,4,9,7,63,26,66,73,74]),([w4,w2,w3,w270,w1,w0],[6,3,15,2,10,7,1,13,38,21,64,18,20,5,37,75,72]),([w4,w2,w3,w147,w1,w0],[6,5,11,8,2,14,4,1,25,3,72,74,63,73,0]),([w32,w4,w2,w3,w7,w0],[4,1,3,12,2,43,17,66,21,11,65,64,0]),([w4,w2,w3,w1,w283,w0],[3,2,7,4,65,66,63,71]),([w8,w65,w4,w2,w3,w0],[9,6,32,11,14,15,24,7,2,1,13,3,63,0]),([w4,w2,w3,w145,w13,w0],[1,15,12,4,18,8,7,63,64,71,67]),([w4,w2,w3,w13,w42,w0],[1,3,10,4,37,7,17,63,26,16,65,73,64])]
noncomputable def s11_G5x36:=[([w4,w2,w3,w105,w1,w0],[6,3,8,2,7,1,13,33,25,75,21,10,18,20,63,5,37,64]),([w4,w2,w3,w149,w1,w0],[6,11,5,15,2,14,8,4,3,73,74,63,0]),([w15,w12,w10,w1,w0],[79,2,12,1,13,65,17,27,4,7,22,66,0]),([w4,w2,w3,w257,w1,w0],[6,3,8,2,7,1,11,13,25,63,21,10,75,18,20,5,74,71]),([w6,w4,w3,w14,w1,w0],[6,3,10,2,1,12,17,67,25,13,4,18,20,63,71,64,66,82]),([w186,w4,w2,w3,w1,w0],[3,1,8,2,10,11,64,4,6,13,25,21,18,22,63,72]),([w32,w4,w2,w3,w1,w0],[4,1,8,3,11,63,64,25,21,66,73]),([w4,w2,w3,w259,w1,w0],[6,3,10,14,2,15,12,1,13,11,20,7,72,74,75,63]),([w6,w4,w3,w60,w1,w0],[6,5,15,17,7,4,2,1,68,33,71,66,64,0])]
noncomputable def s11_G5x37:=[([w5,w2,w3,w41,w1],[68,64,6,8,2,3,16,10,13,20,18,11,86,65,0]),([w19,w4,w2,w3,w23,w0],[9,3,4,10,1,17,2,66,7,26,63,74,0]),([w30,w4,w2,w3,w23,w0],[10,36,9,30,4,17,2,1,66,3,7,26,63,74]),([w6,w4,w3,w269,w1,w0],[1,19,7,63,5,71,66,64]),([w4,w2,w16,w10,w1,w0],[1,2,14,11,6,63,67,65,7,20,70]),([w4,w2,w3,w23,w7,w0],[1,3,4,7,17,2,63,19,65,10,66,0]),([w126,w4,w2,w3,w13,w0],[1,4,19,12,2,8,7,63,15,71]),([w4,w2,w3,w271,w1,w0],[1,5,8,11,19,63,71,66,21,7,74]),([w4,w2,w16,w156,w1,w0],[1,20,14,2,11,6,63,10,65,67,0])]
noncomputable def s11_G5x38:=[([w4,w2,w3,w1,w161,w0],[1,4,3,63,65,64,66]),([w8,w25,w2,w3,w12,w0],[4,1,8,10,13,12,14,16,2,17,9,27,64,67]),([w5,w11,w3,w1,w7,w0],[1,3,14,5,9,10,31,65,38,8,66,68,64,63,0]),([w4,w2,w9,w10,w1,w0],[6,2,23,1,67,68,66,65,77]),([w43,w4,w3,w10,w1,w0],[7,6,19,1,63,66,8,5,9,64,65,67,0]),([w4,w2,w3,w260,w1,w0],[1,7,14,19,63,66,67,5,11,74])]
noncomputable def s11_G5x39:=[([w2,w101,w3,w12,w1,w0],[8,2,16,13,10,1,4,12,27,68,72,64,0]),([w4,w3,w10,w13,w7,w0],[6,19,9,28,2,12,5,1,23,7,17,63,68,64,0]),([w11,w69,w3,w10,w1,w0],[16,26,1,2,5,10,25,63,45,49,65,66,70,67,69]),([w5,w2,w3,w1,w35,w0],[2,16,3,1,12,5,65,13,67,18,68,0]),([w6,w5,w11,w3,w1,w0],[1,3,10,2,9,5,26,64,38,18,37,63,65,67,66,82,0]),([w5,w2,w3,w1,w55,w0],[5,11,10,1,3,9,29,63,26,66]),([w176,w4,w2,w3,w1,w0],[36,1,12,2,7,3,17,65,66,18,20]),([w4,w10,w1,w7,w0,w17],[6,4,28,22,19,5,1,12,21,20,63,2,26,68,70]),([w4,w2,w14,w10,w1,w17],[6,2,23,1,67,68,5,26,70,77]),([w2,w69,w3,w9,w1,w0],[10,16,1,5,15,2,14,66,22,63,79,74,84,0])]
noncomputable def s11_G5x40:=[([w8,w4,w2,w3,w37,w0],[10,6,8,14,11,24,63,13,1,25,70,67,64,0]),([w6,w4,w137,w3,w1,w0],[19,7,17,66,2,3,64,65,18,20,69]),([w56,w2,w3,w14,w1],[65,2,3,5,6,15,81,16,1,29,24,13,84,0]),([w2,w3,w14,w62,w1,w0],[3,10,16,2,15,1,6,79,18,65,67]),([w18,w4,w2,w3,w23,w0],[1,9,12,10,3,2,17,13,26,14,7,63,67,0]),([w2,w3,w9,w86,w1,w0],[10,16,5,15,2,1,14,22,67,79,66,74,84,63,0]),([w18,w4,w2,w3,w42,w0],[6,7,10,1,11,3,63,68,13,26,24,64]),([w2,w3,w49,w268,w1,w0],[8,3,14,2,6,10,1,11,27,13,22,64,76,70]),([w2,w3,w16,w74,w1,w0],[8,14,11,2,5,1,15,10,13,63,74,67,0]),([w6,w46,w4,w3,w1,w0],[3,1,4,8,10,63,64,26,66,65]),([w25,w4,w2,w3,w23,w0],[1,3,4,10,2,7,63,9,26,71,66,64])]
noncomputable def s11_G5x41:=[([w79,w5,w2,w1,w0,w17],[2,32,20,8,70,16,65,24,67,68,66,0]),([w113,w4,w2,w3,w14,w1],[10,3,6,15,2,24,1,16,13,33,4,18,57,65,84,67,64,0]),([w8,w4,w2,w3,w14,w1],[10,3,6,15,2,1,63,64,67,20,13,18,65,84,69,0]),([w177,w4,w2,w3,w1,w0],[6,4,19,7,1,2,9,15,38,5,37,63,73]),([w96,w4,w2,w3,w1,w0],[4,2,7,3,65,66,63,71]),([w22,w2,w3,w1,w0,w291],[9,4,3,12,11,64,6,65,31,63,69]),([w15,w4,w2,w9,w1,w0],[12,17,3,1,2,67,66,68,63]),([w211,w4,w2,w3,w1,w0],[6,3,7,10,17,4,1,9,11,26,68]),([w15,w4,w99,w3,w1,w0],[3,1,4,7,63,66,64,8,26,65,67]),([w210,w4,w2,w3,w1,w0],[4,1,10,3,14,7,63,66,26,64,73])]
noncomputable def s11_G5x42:=[([w4,w11,w3,w20,w1,w0],[6,16,5,8,15,14,66,10,94,63,71,65,73,0]),([w46,w4,w3,w1,w7,w0],[12,4,3,1,10,63,64,69,66]),([w38,w4,w21,w2,w3,w1],[11,6,4,35,1,2,66,65,9,19,64,69]),([w38,w6,w4,w2,w3,w1],[7,19,4,6,1,63,65,8,2]),([w112,w15,w4,w3,w1,w0],[12,1,3,4,7,17,63,8,26,68]),([w15,w4,w2,w16,w1,w0],[6,4,2,14,3,12,1,63,67,71,0]),([w208,w4,w2,w3,w1,w0],[4,1,12,3,8,2,17,63,25,21,11,73]),([w29,w2,w3,w73,w1,w0],[10,2,11,5,8,4,65,7,64,75,63]),([w125,w4,w2,w16,w1,w0],[6,11,20,2,14,1,63,8,65,76,67,0])]
noncomputable def s11_G5x43:=[([w38,w2,w12,w10,w1],[79,65,6,1,2,7,22,13,27,4,67,66,0]),([w8,w4,w59,w2,w3,w0],[1,8,4,11,17,6,64,16,18,25,3,63,67,71,0]),([w2,w3,w72,w1,w0],[8,13,2,31,7,16,10,4,80,69,9,27,63,71,74,0]),([w57,w5,w2,w1,w0,w17],[8,20,29,9,16,70,10,6,24,67,64,0]),([w11,w2,w139,w3,w1,w0],[16,3,1,2,10,45,66,65,26,44,18,20,97,63,73,0]),([w5,w2,w1,w88,w0],[64,67,1,4,8,15,5,7,2,14,66,65]),([w4,w2,w3,w1,w109,w0],[6,15,2,14,5,10,12,4,1,3,20,74,75,0]),([w22,w2,w3,w1,w0,w17],[6,28,14,4,5,9,24,68,73,3,63,70,64,0]),([w4,w2,w3,w1,w166,w0],[6,10,2,14,5,4,12,68,25,3,73,0]),([w4,w2,w3,w1,w164,w0],[6,15,14,2,10,7,5,12,1,4,3,0])]
noncomputable def s11_G5x44:=[([w8,w123,w4,w2,w3,w0],[4,1,8,11,3,14,17,63,9,2,25,66,64,68,73]),([w77,w5,w2,w3,w1,w0],[1,3,5,11,10,2,8,16,7,26,9,18,70,66,74,63,0]),([w8,w120,w2,w3,w1,w0],[10,3,1,8,2,24,11,17,27,9,18,41,64,63,70,69,0]),([w8,w57,w4,w2,w3,w0],[10,1,11,3,8,24,14,9,17,6,4,13,25,70,64]),([w8,w4,w2,w68,w3,w0],[1,3,14,24,19,2,4,63,66,33,64,68,73]),([w8,w19,w4,w2,w16,w0],[10,8,1,2,24,48,76,14,20,9,64,69,63,70,67]),([w8,w22,w4,w2,w3,w0],[9,4,14,11,3,64,63,26,66,69,68]),([w8,w132,w4,w2,w3,w0],[10,36,8,14,24,2,6,11,70,64,1,25,67]),([w6,w5,w2,w1,w0,w17],[6,20,19,1,24,4,2,9,8,66,34,18,68,67,0]),([w4,w2,w52,w1,w0,w17],[6,8,4,2,10,22,5,1,30,64,21,20,3,68,70,66,63]),([w32,w4,w3,w1,w7,w0],[12,4,3,1,10,8,64,63,66])]
noncomputable def s11_G5x45:=[([w79,w5,w11,w3,w1,w0],[32,15,2,6,3,10,65,70,38,18,20,71,66,67,94,0]),([w8,w4,w2,w47,w3,w0],[1,3,32,11,9,2,14,12,19,21,13,22,67,64,63,0]),([w82,w2,w3,w16,w1,w0],[8,1,2,48,11,24,10,63,27,76,74,0]),([w29,w4,w2,w16,w1,w0],[10,14,2,8,20,11,74,69,63]),([w44,w2,w12,w10,w1,w0],[1,22,27,7,2,4,63,65,9,5,66,64,0]),([w4,w2,w3,w1,w63,w0],[1,2,4,12,3,65,63,64]),([w4,w2,w3,w1,w165,w0],[1,2,3,12,4,16,71,63]),([w4,w2,w3,w1,w288,w0],[1,3,15,14,4,10,7,63,66,74,73]),([w34,w4,w3,w1,w23,w0],[1,2,12,3,4,9,10,63,26,7,67])]
noncomputable def s11_G5x46:=[([w5,w4,w2,w16,w1,w0],[10,14,2,8,20,11,72,74,67]),([w32,w19,w4,w2,w3,w0],[4,15,3,17,1,2,8,11,66,43,64,69,63]),([w8,w90,w4,w2,w3,w0],[1,10,3,8,11,32,14,6,17,9,2,13,25,22,64,69,63]),([w6,w32,w4,w3,w1,w0],[1,3,4,8,10,63,64,25,21,66]),([w226,w4,w2,w16,w1,w0],[25,20,14,42,2,8,3,13,6,7,63,72,67,65,0]),([w39,w4,w2,w16,w1,w0],[10,14,2,8,20,11,6,76,74]),([w5,w2,w3,w1,w108,w0],[8,2,1,3,10,69,65,18,70,0]),([w5,w4,w2,w9,w1,w0],[10,16,2,28,5,66,67,22,65]),([w228,w4,w2,w9,w1,w0],[2,5,23,22,6,1,66,65,7,67,0]),([w33,w4,w2,w9,w1,w0],[10,23,28,2,5,16,66,6,7,65,67,0]),([w8,w18,w4,w2,w16,w0],[10,1,8,2,67,48,14,20,6,9,13,64])]
noncomputable def s11_D5:=(BN (BN (BN (BN (BN (BL s11_G5x0) (BN (BL s11_G5x1) (BL s11_G5x2))) (BN (BN (BL s11_G5x3) (BL s11_G5x4)) (BN (BL s11_G5x5) (BL s11_G5x6)))) (BN (BN (BN (BL s11_G5x7) (BL s11_G5x8)) (BL s11_G5x9)) (BN (BN (BL s11_G5x10) (BL s11_G5x11)) (BL s11_G5x12)))) (BN (BN (BN (BL s11_G5x13) (BN (BL s11_G5x14) (BL s11_G5x15))) (BN (BL s11_G5x16) (BN (BL s11_G5x17) (BL s11_G5x18)))) (BN (BN (BL s11_G5x19) (BL s11_G5x20)) (BN (BL s11_G5x21) (BL s11_G5x22))))) (BN (BN (BN (BN (BL s11_G5x23) (BL s11_G5x24)) (BN (BN (BL s11_G5x25) (BL s11_G5x26)) (BN (BL s11_G5x27) (BL s11_G5x28)))) (BN (BN (BN (BL s11_G5x29) (BL s11_G5x30)) (BN (BL s11_G5x31) (BL s11_G5x32))) (BN (BN (BL s11_G5x33) (BL s11_G5x34)) (BN (BL s11_G5x35) (BL s11_G5x36))))) (BN (BN (BN (BN (BL s11_G5x37) (BL s11_G5x38)) (BL s11_G5x39)) (BN (BL s11_G5x40) (BN (BL s11_G5x41) (BL s11_G5x42)))) (BN (BN (BL s11_G5x43) (BL s11_G5x44)) (BN (BL s11_G5x45) (BL s11_G5x46))))))
set_option maxHeartbeats 0 in theorem s11_C5x0 : K true s11_T s11_t 4 s11_D4 s11_G5x0 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C5x1 : K true s11_T s11_t 4 s11_D4 s11_G5x1 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C5x2 : K true s11_T s11_t 4 s11_D4 s11_G5x2 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C5x3 : K true s11_T s11_t 4 s11_D4 s11_G5x3 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C5x4 : K true s11_T s11_t 4 s11_D4 s11_G5x4 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C5x5 : K true s11_T s11_t 4 s11_D4 s11_G5x5 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C5x6 : K true s11_T s11_t 4 s11_D4 s11_G5x6 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C5x7 : K true s11_T s11_t 4 s11_D4 s11_G5x7 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C5x8 : K true s11_T s11_t 4 s11_D4 s11_G5x8 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C5x9 : K true s11_T s11_t 4 s11_D4 s11_G5x9 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C5x10 : K true s11_T s11_t 4 s11_D4 s11_G5x10 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C5x11 : K true s11_T s11_t 4 s11_D4 s11_G5x11 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C5x12 : K true s11_T s11_t 4 s11_D4 s11_G5x12 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C5x13 : K true s11_T s11_t 4 s11_D4 s11_G5x13 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C5x14 : K true s11_T s11_t 4 s11_D4 s11_G5x14 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C5x15 : K true s11_T s11_t 4 s11_D4 s11_G5x15 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C5x16 : K true s11_T s11_t 4 s11_D4 s11_G5x16 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C5x17 : K true s11_T s11_t 4 s11_D4 s11_G5x17 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C5x18 : K true s11_T s11_t 4 s11_D4 s11_G5x18 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C5x19 : K true s11_T s11_t 4 s11_D4 s11_G5x19 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C5x20 : K true s11_T s11_t 4 s11_D4 s11_G5x20 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C5x21 : K true s11_T s11_t 4 s11_D4 s11_G5x21 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C5x22 : K true s11_T s11_t 4 s11_D4 s11_G5x22 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C5x23 : K true s11_T s11_t 4 s11_D4 s11_G5x23 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C5x24 : K true s11_T s11_t 4 s11_D4 s11_G5x24 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C5x25 : K true s11_T s11_t 4 s11_D4 s11_G5x25 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C5x26 : K true s11_T s11_t 4 s11_D4 s11_G5x26 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C5x27 : K true s11_T s11_t 4 s11_D4 s11_G5x27 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C5x28 : K true s11_T s11_t 4 s11_D4 s11_G5x28 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C5x29 : K true s11_T s11_t 4 s11_D4 s11_G5x29 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C5x30 : K true s11_T s11_t 4 s11_D4 s11_G5x30 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C5x31 : K true s11_T s11_t 4 s11_D4 s11_G5x31 = true := rfl
theorem s11_C5x32 : K true s11_T s11_t 4 s11_D4 s11_G5x32 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C5x33 : K true s11_T s11_t 4 s11_D4 s11_G5x33 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C5x34 : K true s11_T s11_t 4 s11_D4 s11_G5x34 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C5x35 : K true s11_T s11_t 4 s11_D4 s11_G5x35 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C5x36 : K true s11_T s11_t 4 s11_D4 s11_G5x36 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C5x37 : K true s11_T s11_t 4 s11_D4 s11_G5x37 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C5x38 : K true s11_T s11_t 4 s11_D4 s11_G5x38 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C5x39 : K true s11_T s11_t 4 s11_D4 s11_G5x39 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C5x40 : K true s11_T s11_t 4 s11_D4 s11_G5x40 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C5x41 : K true s11_T s11_t 4 s11_D4 s11_G5x41 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C5x42 : K true s11_T s11_t 4 s11_D4 s11_G5x42 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C5x43 : K true s11_T s11_t 4 s11_D4 s11_G5x43 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C5x44 : K true s11_T s11_t 4 s11_D4 s11_G5x44 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C5x45 : K true s11_T s11_t 4 s11_D4 s11_G5x45 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C5x46 : K true s11_T s11_t 4 s11_D4 s11_G5x46 = true := rfl
theorem s11_I5 : LevelNT true s11_T 5 s11_D5 := (LN (LN (LN (LN (LN (LL s11_B s11_W s11_I4 s11_C5x0) (LN (LL s11_B s11_W s11_I4 s11_C5x1) (LL s11_B s11_W s11_I4 s11_C5x2))) (LN (LN (LL s11_B s11_W s11_I4 s11_C5x3) (LL s11_B s11_W s11_I4 s11_C5x4)) (LN (LL s11_B s11_W s11_I4 s11_C5x5) (LL s11_B s11_W s11_I4 s11_C5x6)))) (LN (LN (LN (LL s11_B s11_W s11_I4 s11_C5x7) (LL s11_B s11_W s11_I4 s11_C5x8)) (LL s11_B s11_W s11_I4 s11_C5x9)) (LN (LN (LL s11_B s11_W s11_I4 s11_C5x10) (LL s11_B s11_W s11_I4 s11_C5x11)) (LL s11_B s11_W s11_I4 s11_C5x12)))) (LN (LN (LN (LL s11_B s11_W s11_I4 s11_C5x13) (LN (LL s11_B s11_W s11_I4 s11_C5x14) (LL s11_B s11_W s11_I4 s11_C5x15))) (LN (LL s11_B s11_W s11_I4 s11_C5x16) (LN (LL s11_B s11_W s11_I4 s11_C5x17) (LL s11_B s11_W s11_I4 s11_C5x18)))) (LN (LN (LL s11_B s11_W s11_I4 s11_C5x19) (LL s11_B s11_W s11_I4 s11_C5x20)) (LN (LL s11_B s11_W s11_I4 s11_C5x21) (LL s11_B s11_W s11_I4 s11_C5x22))))) (LN (LN (LN (LN (LL s11_B s11_W s11_I4 s11_C5x23) (LL s11_B s11_W s11_I4 s11_C5x24)) (LN (LN (LL s11_B s11_W s11_I4 s11_C5x25) (LL s11_B s11_W s11_I4 s11_C5x26)) (LN (LL s11_B s11_W s11_I4 s11_C5x27) (LL s11_B s11_W s11_I4 s11_C5x28)))) (LN (LN (LN (LL s11_B s11_W s11_I4 s11_C5x29) (LL s11_B s11_W s11_I4 s11_C5x30)) (LN (LL s11_B s11_W s11_I4 s11_C5x31) (LL s11_B s11_W s11_I4 s11_C5x32))) (LN (LN (LL s11_B s11_W s11_I4 s11_C5x33) (LL s11_B s11_W s11_I4 s11_C5x34)) (LN (LL s11_B s11_W s11_I4 s11_C5x35) (LL s11_B s11_W s11_I4 s11_C5x36))))) (LN (LN (LN (LN (LL s11_B s11_W s11_I4 s11_C5x37) (LL s11_B s11_W s11_I4 s11_C5x38)) (LL s11_B s11_W s11_I4 s11_C5x39)) (LN (LL s11_B s11_W s11_I4 s11_C5x40) (LN (LL s11_B s11_W s11_I4 s11_C5x41) (LL s11_B s11_W s11_I4 s11_C5x42)))) (LN (LN (LL s11_B s11_W s11_I4 s11_C5x43) (LL s11_B s11_W s11_I4 s11_C5x44)) (LN (LL s11_B s11_W s11_I4 s11_C5x45) (LL s11_B s11_W s11_I4 s11_C5x46))))))
noncomputable def s11_G6x0:=[([w123,w4,w2,w3,w1,w0],[64,4,31,68,15,30,1,10,9,34,3,16,63,66,73,91,0]),([w171,w4,w2,w3,w1,w0],[63,36,39,1,68,64,9,15,12,4,71,66,73,0]),([w57,w4,w2,w3,w1,w0],[64,9,11,70,5,65,3,6,4,13,1,10,18,92,0]),([w118,w4,w2,w3,w1,w0],[64,9,67,2,65,3,17,5,69,18,70]),([w4,w2,w68,w3,w1,w0],[65,3,5,30,4,11,9,16,88,68,40,43,64,66,73,0]),([w229,w4,w2,w3,w1,w0],[64,9,4,69,65,5,2,7,12,11,33,6,15,14,75,0]),([w19,w4,w2,w3,w13,w0],[64,9,4,69,39,19,14,2,7,15,6,11,66,70,0]),([w4,w2,w138,w3,w1,w0],[63,65,1,3,4,7,12,16,68,15,34,74,66,72,0]),([w30,w4,w2,w3,w13,w0],[64,15,36,69,14,9,2,5,7,19,1,12,6,4,63,70,0]),([w34,w4,w2,w3,w13,w1,w0],[1,12,3,15,4,2,7,63,67,19,68,64,0]),([w22,w4,w2,w3,w1,w0],[64,9,4,11,32,5,14,65,3,88,28,71,75,73,0]),([w223,w4,w2,w3,w1,w0],[64,11,15,36,32,5,65,4,63,91,34,71,75,73,0]),([w132,w4,w2,w3,w1,w0],[65,36,42,70,15,5,9,64,1,10,18,92,0]),([w175,w4,w2,w3,w1,w0],[65,36,39,2,69,8,15,14,64,6,7,75,0]),([w8,w29,w4,w2,w3,w1,w0],[10,4,8,3,11,69,64,9,25,63,0])]
noncomputable def s11_G6x1:=[([w26,w19,w2,w3,w1,w0],[63,11,64,1,4,3,65,6,5,69,47,40,0]),([w6,w19,w4,w2,w3,w1,w0],[19,4,7,11,9,64,63,88,66]),([w4,w2,w3,w1,w108,w0],[69,3,8,6,2,15,14,4,39,12,65,1,9,63,10,96,0]),([w34,w4,w11,w3,w1,w0],[63,67,2,16,3,1,4,28,10,66,26,70,68]),([w22,w2,w3,w1,w0],[1,9,4,32,11,5,28,3,63,14,68,64,71,73,0]),([w111,w4,w2,w3,w1,w7,w0],[6,29,16,9,3,5,12,68,63,13,1,21,8,17,65,69,0]),([w31,w25,w4,w2,w3,w1,w0],[12,1,29,31,15,3,5,8,68,63,4,9,2,13,34,64]),([w18,w4,w2,w47,w3,w1,w0],[6,11,5,1,19,14,3,64,9,13,63,68,70,78]),([w8,w29,w2,w3,w1,w0],[63,1,10,3,4,15,11,24,2,69,9,41,64,80,0])]
noncomputable def s11_G6x2:=[([w6,w26,w4,w3,w1,w0],[64,11,4,9,63,28,3,8,66,5,7,1,34,72,65,0]),([w6,w24,w4,w3,w1,w0],[66,7,3,64,4,28,2,1,30,5,17,15,34,9,70,71,63,0]),([w25,w2,w3,w12,w1,w0],[68,31,12,4,1,7,13,8,16,91,9,27,34,10,66,67,64,0]),([w30,w19,w2,w3,w1,w0],[64,4,9,39,63,1,15,6,3,69,13,33,70,65,0]),([w8,w4,w2,w3,w10,w1,w0],[1,15,19,2,11,6,63,67,65,7,22,70,0]),([w189,w4,w2,w3,w1,w0],[63,30,11,64,4,8,3,1,83,9,35,25,21,10,66,68,73,0]),([w190,w4,w2,w3,w1,w0],[63,67,2,16,3,1,4,66,15,10,72,68,0]),([w6,w4,w2,w3,w1,w0],[63,1,19,7,4,66,78,9,12,34,2,17,64,71,73,0]),([w4,w239,w2,w3,w1,w0],[63,1,7,3,64,4,15,10,5,66,9,16,11,21,75,72,0]),([w4,w21,w2,w3,w1,w0],[63,30,35,11,64,4,83,1,9,21,8,10,66,71,73,0]),([w76,w6,w4,w2,w3,w1,w0],[1,29,6,19,7,9,63,64,2,16,13,12,20,0]),([w4,w2,w9,w1,w0],[6,28,3,16,2,5,10,79,22,63,1,67,75,66,72,77,0]),([w4,w11,w2,w3,w1,w89],[63,65,2,6,11,3,67,22,7,10,69,71,0]),([w4,w59,w2,w3,w1,w0],[64,11,29,1,15,5,6,10,17,4,71,12,9,21,73,63,75,0]),([w4,w99,w2,w3,w1,w0],[63,1,7,19,14,2,4,66,78,12,9,64,73,0]),([w43,w4,w2,w3,w1,w0],[63,1,19,7,2,4,9,66,5,12,17,73,64,75,71,0])]
noncomputable def s11_G6x3:=[([w24,w26,w2,w3,w1,w0],[66,11,68,3,4,7,30,1,2,17,72,71,101,0]),([w220,w4,w2,w3,w1,w0],[63,11,1,5,3,65,4,64,30,9,32,66,75,73,0]),([w173,w4,w2,w3,w1,w0],[63,7,3,65,4,66,5,64,1,15,32,40,75,73,0]),([w8,w5,w2,w3,w1,w0],[10,67,1,15,3,2,11,9,31,29,63,64,70,19,65,69,0]),([w8,w5,w4,w2,w3,w1,w0],[10,8,3,2,11,64,69,70,15,9,18,67,63,0]),([w213,w4,w2,w3,w1,w0],[63,65,1,2,3,4,14,7,5,66,74]),([w4,w240,w2,w3,w1,w0],[63,65,2,30,3,4,14,7,5,66,74]),([w30,w4,w2,w3,w1,w108,w0],[15,36,4,12,9,69,6,74,1,63,65,64]),([w199,w4,w2,w3,w1,w0],[66,64,14,15,7,2,5,3,4,65,63]),([w6,w4,w21,w3,w1,w0],[63,1,7,35,64,9,4,15,10,11,5,21,30,34,66,72,0]),([w4,w21,w2,w3,w7,w0],[63,30,11,5,3,65,16,4,2,9,23,68,17,66,64,0]),([w6,w4,w2,w3,w7,w0],[63,1,7,3,65,5,14,4,2,68,21,34,17,66,72,0]),([w4,w11,w3,w1,w7,w0],[63,3,5,1,9,4,16,10,12,66,68,21,8,14,64,69,0]),([w232,w4,w2,w3,w1,w0],[66,64,9,14,7,2,5,3,4,65,63]),([w4,w2,w3,w157,w0],[69,3,8,2,67,6,1,9,5,19,63,7,18,71]),([w170,w4,w2,w3,w1,w0],[63,67,15,3,1,4,8,2,14,11,7,5,72,74,0]),([w4,w100,w3,w1,w0],[69,3,8,67,1,9,5,11,12,17,4,71,25,64,0]),([w4,w2,w100,w3,w1,w0],[65,67,6,3,17,5,11,12,69,23,64,63,71,0]),([w4,w136,w3,w1,w0],[69,3,8,16,5,67,2,6,1,19,9,63,7,18]),([w4,w136,w2,w3,w1,w0],[63,69,19,1,16,7,67,66]),([w4,w2,w16,w1,w0],[6,8,3,14,2,20,11,92,10,63,1,9,67,71,72,0])]
noncomputable def s11_G6x4:=[([w217,w4,w2,w3,w1,w0],[64,63,1,7,4,15,10,3,5,91,9,32,34,74]),([w31,w19,w4,w2,w3,w1,w0],[15,16,9,5,3,42,69,14,8,74,6,67,70,0]),([w30,w4,w2,w3,w37,w1,w0],[15,39,7,9,36,70,74,63,0]),([w4,w2,w3,w14,w10,w1,w0],[6,2,14,15,19,67,1,65,3,77,70,0]),([w4,w2,w3,w13,w1,w7,w0],[1,19,4,12,9,7,5,64,3,63,16,2,69,0]),([w15,w4,w2,w3,w1,w42,w0],[12,4,3,10,7,17,71,63,9,6,65,64,69,0]),([w122,w4,w2,w3,w1,w0],[64,9,67,6,19,1,5,7,12,3,14,2,4,11,13,71,63]),([w18,w4,w2,w3,w13,w0],[64,9,67,1,12,19,5,7,2,3,14,18,13,11,0]),([w4,w2,w3,w13,w1,w87,w0],[1,3,4,12,9,5,2,7,64,6,19,16,37,63,0])]
noncomputable def s11_G6x5:=[([w21,w2,w3,w12,w1,w0],[66,11,30,4,13,8,7,1,2,83,10,17,9,27,21,12,68,67,64,0]),([w6,w2,w3,w12,w1,w0],[66,7,1,4,13,12,9,2,78,17,11,8,34,3,68,67,0]),([w90,w4,w2,w3,w1,w0],[68,64,6,8,3,11,1,5,9,2,13,12,34,10,23,16,73,71,63,0]),([w91,w4,w2,w3,w1,w0],[68,12,17,5,3,1,11,15,67,65,29,4,13,63,64,77,0]),([w25,w4,w2,w3,w1,w0],[63,1,64,68,4,12,3,9,34,71,66]),([w6,w18,w4,w2,w3,w1,w0],[7,1,6,19,11,9,63,64,68,13,20]),([w6,w31,w4,w2,w3,w1,w0],[6,19,5,1,9,2,3,12,17,63,8,4,13,34,24,18,46,67,68,0]),([w205,w4,w2,w3,w1,w0],[68,64,4,12,1,2,5,10,16,9,17,8,3,63,71]),([w25,w4,w2,w3,w13,w0],[64,4,1,12,19,8,2,5,7,14,15,10,69,9,63,68,0]),([w94,w4,w2,w3,w1,w0],[64,63,1,7,4,15,10,3,12,5,9,16,73,66,0]),([w4,w2,w47,w3,w1,w0],[65,3,5,6,11,9,16,68,1,64,13,12,21,23,66,72,75,73,63,0])]
noncomputable def s11_G6x6:=[([w2,w12,w10,w1,w0],[6,23,5,87,2,1,22,67,13,4,27,65,66,7,0]),([w30,w31,w4,w2,w3,w1,w0],[8,15,5,36,16,3,39,70,24,64,1,9,18,67,69,63,0]),([w31,w4,w21,w2,w3,w1,w0],[6,8,2,3,5,15,24,12,35,30,64,4,13,1,9,21,46,68,67,63,0]),([w18,w4,w99,w2,w3,w1,w0],[1,11,6,19,7,9,63,64,68,13,20,78]),([w31,w26,w4,w2,w3,w1,w0],[2,3,32,5,42,8,69,16,65,26,18,67,68,63,0]),([w4,w2,w140,w3,w1,w0],[64,11,29,1,15,10,5,17,30,66,4,9,43,2,68,72,73,0]),([w31,w24,w4,w2,w3,w1,w0],[17,36,31,8,1,5,3,68,2,66,69,6,30,26,18,74]),([w4,w2,w3,w37,w1,w0],[70,5,8,11,14,6,15,36,9,10,65,30,1,12,63,92,0]),([w6,w25,w4,w3,w1,w0],[63,1,7,3,64,4,15,10,12,5,71,66,0]),([w15,w4,w11,w2,w3,w1],[66,68,5,63,3,11,7,73,4,65,22])]
noncomputable def s11_G6x7:=[([w4,w243,w2,w3,w1,w0],[63,69,65,2,3,67,54,66,0]),([w34,w4,w2,w10,w1,w0],[68,6,2,63,7,3,4,67,66,65]),([w36,w2,w3,w1,w0],[10,3,1,2,14,7,28,63,86,66,5,65,13,69,64,73,0]),([w4,w2,w20,w1,w0],[87,16,7,8,3,2,5,63,23,6,79,12,65,64,0]),([w26,w4,w2,w20,w1,w0],[66,23,22,7,3,65,63,79,40,64,89,0]),([w8,w15,w4,w2,w3,w1,w0],[6,4,10,3,2,12,69,1,63,65,7,26,67,0])]
noncomputable def s11_G6x8:=[([w34,w4,w3,w1,w7,w0],[63,3,1,7,4,68,14,28,12,66,8,5,71,70,0]),([w11,w2,w69,w3,w1,w0],[66,16,3,5,10,63,1,69,33,26,14,70,97,0]),([w4,w2,w3,w1,w107,w0],[63,69,3,8,5,9,11,67,1,25,0]),([w15,w4,w3,w10,w1,w0],[68,12,17,35,1,10,7,11,15,14,67,65,5,3,26,22,0]),([w4,w2,w3,w1,w159,w0],[63,3,1,7,15,9,4,5,16,12,68,66,74,72,73,0]),([w4,w2,w3,w1,w35,w0],[6,10,4,2,14,3,39,9,12,1,65,63,68,26,72,73,0]),([w4,w2,w3,w1,w55,w0],[63,1,3,5,10,11,9,4,16,12,66,26,14,74,75,73,0]),([w4,w11,w2,w3,w13,w1,w0],[1,3,12,4,10,2,69,64,63,7,26,67,0])]
noncomputable def s11_G6x9:=[([w79,w4,w2,w3,w1,w0],[66,32,11,5,64,4,65,3,10,63,40,87,68,73,0]),([w221,w4,w2,w3,w1,w0],[66,32,7,3,64,69,65,11,63,5,75,0]),([w4,w2,w3,w143,w1,w0],[68,5,66,14,8,15,2,1,4,36,11,30,72,63,86,74,0]),([w133,w4,w2,w3,w1,w0],[66,64,70,65,4,3,17,2,63]),([w36,w4,w2,w3,w1,w0],[66,64,14,7,69,2,5,65,63]),([w8,w4,w2,w3,w27,w0],[63,67,10,1,15,4,18,14,2,8,7,24,11,3,70,0])]
noncomputable def s11_G6x10:=[([w44,w4,w2,w3,w10,w1,w0],[7,6,1,19,15,63,2,65,33,5,78,64,0]),([w25,w4,w3,w1,w7,w0],[63,3,5,1,64,4,15,12,10,21,68,34,72]),([w6,w4,w11,w3,w1,w0],[63,1,3,9,5,10,4,2,12,66,69,26,16,7,17,82,0]),([w8,w4,w2,w3,w13,w1],[64,63,9,1,39,7,11,24,15,73,13,0]),([w26,w4,w11,w3,w1,w0],[66,32,3,5,10,6,28,69,14,63,8,1,65,94,0]),([w24,w4,w11,w3,w1,w0],[66,16,3,5,69,28,14,63,10,1,68,2,70,0])]
noncomputable def s11_G6x11:=[([w2,w3,w12,w13,w1,w0],[67,6,8,9,13,69,4,1,2,5,7,12,27,11,66,68,64,0]),([w19,w4,w21,w2,w3,w0],[64,11,4,15,14,66,3,17,5,70,43,2,9,65,63,0]),([w30,w4,w21,w2,w3,w0],[64,15,36,11,5,14,66,17,2,4,70,1,32,9,65,0]),([w30,w6,w4,w2,w3,w0],[63,7,36,30,17,65,14,4,2,5,70,1,66,34,9,64,0]),([w97,w2,w3,w1,w7,w0],[63,3,1,5,65,68,12,21,9,15,4,16,66,69,0]),([w2,w3,w12,w1,w7,w0],[68,5,12,13,1,9,4,16,88,11,21,8,66,65,67,0]),([w6,w19,w4,w2,w3,w0],[65,4,66,7,14,9,17,3,2,1,5,32,70,34,64,63,0]),([w4,w2,w3,w51,w1,w0],[64,11,35,1,5,10,2,83,30,12,3,8,13,9,21,17,71,63,73,0]),([w112,w4,w2,w3,w1,w0],[63,1,7,3,15,4,14,2,12,78,66,8,19,68,73,0]),([w18,w4,w2,w3,w1,w7,w0],[6,11,5,1,19,9,3,64,63,13,78,68,70]),([w31,w4,w2,w3,w1,w7,w0],[12,14,9,3,1,5,24,16,19,68,4,13,21,8,2,63,67,70,0]),([w77,w4,w2,w3,w1,w0],[63,1,3,5,11,10,4,2,66,9,8,16,7,12,26,17,75,72,0])]
noncomputable def s11_G6x12:=[([w4,w2,w3,w1,w160,w0],[64,63,1,9,7,4,3,28,5,66,74,0]),([w4,w2,w102,w3,w1,w0],[66,16,6,8,3,4,10,31,2,28,14,69,1,58,64,75,63,68,0]),([w66,w4,w2,w3,w1,w27,w0],[15,4,14,8,5,48,7,64,70,9,24,69,67]),([w18,w4,w21,w2,w3,w0],[64,11,1,5,10,17,14,19,83,12,3,8,21,2,30,13,9,71,63,78,0]),([w65,w4,w2,w3,w1,w0],[68,5,14,9,28,11,6,36,1,3,32,12,63,72,64,73,0]),([w124,w4,w11,w2,w1,w0],[63,67,2,3,1,23,66,26,10,69,70,68,0]),([w64,w5,w2,w3,w1,w0],[64,10,11,70,9,3,65,1,4,18,20,16,67,0]),([w38,w4,w2,w3,w10,w1],[65,2,67,1,5,6,11,15,35,19,4,77,0]),([w25,w4,w21,w2,w3,w0],[63,30,11,3,68,4,64,21,34,23,16,71,72,66,0]),([w22,w2,w3,w1,w7,w0],[63,1,3,7,65,5,4,12,16,68,21,9,72,64,0]),([w18,w4,w2,w1,w0,w17],[92,10,1,9,6,20,19,24,4,14,67,22,50,63,75,0])]
noncomputable def s11_G6x13:=[([w4,w2,w3,w1,w162,w0],[64,63,9,4,7,3,88,28,5,47,74,0]),([w5,w66,w2,w3,w1,w0],[65,67,2,3,64,69,70,5,18]),([w4,w2,w3,w278,w1,w0],[64,67,1,4,12,9,5,7,2,25,65,63]),([w4,w21,w3,w1,w7,w0],[63,5,11,30,35,64,15,4,10,1,9,12,68,66,0]),([w6,w18,w4,w2,w3,w0],[6,5,11,19,1,9,36,14,2,7,78,64,17,12,68,34,70,63,65,0]),([w36,w11,w2,w3,w1,w0],[66,16,3,5,10,4,1,63,69,26,44,14,81,2,65,0]),([w4,w2,w3,w279,w1,w0],[64,67,6,4,9,30,2,5,7,1,25,71,63]),([w4,w2,w3,w157,w1,w0],[64,63,1,9,7,67,25,3,69]),([w110,w15,w4,w2,w3,w1],[68,63,5,66,1,3,10,46,67,11,7,71,0]),([w98,w4,w2,w3,w1,w27,w0],[15,11,5,8,14,4,70,7,64,9,63]),([w18,w4,w2,w1,w27,w0],[64,63,1,9,10,4,29,7,67,33,3]),([w4,w2,w3,w158,w1,w0],[64,67,6,4,9,19,1,12,2,5,7,63,71,0]),([w4,w2,w3,w13,w1,w169],[64,63,1,9,11,5,7,4,67,12,25,2,0]),([w4,w2,w3,w13,w1,w0],[64,9,4,67,6,19,1,12,2,5,7,63,71,0]),([w8,w4,w2,w84,w1,w0],[63,67,10,3,1,8,2,24,11,7,26,9,70,69,0])]
noncomputable def s11_G6x14:=[([w26,w4,w3,w1,w7,w0],[65,32,11,5,3,4,9,8,88,64,15,28,63,71,66,0]),([w24,w4,w3,w1,w7,w0],[64,4,31,68,9,30,3,1,5,43,88,21,63,66,69,0]),([w4,w2,w3,w262,w1,w0],[64,63,1,68,4,12,3,25,8,9,34,75,66]),([w4,w2,w3,w13,w7,w0],[6,4,3,9,39,7,14,2,12,64,1,19,63,21,17,66,69,68,0]),([w76,w4,w2,w3,w1,w7,w0],[6,29,9,7,3,1,5,64,63,13,12,19,17,65,69,0]),([w4,w2,w3,w1,w7,w0],[63,1,3,7,65,5,4,12,16,68,21,9,72,64,66,73,0]),([w6,w25,w4,w2,w3,w0],[63,1,7,65,4,14,3,68,9,66,64,0]),([w6,w4,w2,w3,w13,w1,w0],[19,4,1,12,7,9,63,64,17,0]),([w4,w2,w3,w1,w163,w27,w0],[1,15,12,4,14,29,8,7,63,67,9,3]),([w4,w2,w3,w1,w87,w0],[65,2,3,5,6,4,1,68,16,12,9,63,64,0]),([w43,w4,w2,w3,w13,w1,w0],[19,4,1,12,2,7,9,63,64,17,71,0])]
noncomputable def s11_G6x15:=[([w130,w26,w4,w2,w1,w0],[66,23,22,64,89,3,65,63,10,40,69,87,68,100,0]),([w8,w4,w2,w3,w16,w1,w0],[10,6,8,2,11,24,67,63,5,1,25,9,69,0]),([w19,w4,w11,w2,w3,w1,w0],[4,10,31,3,5,1,16,66,65,63,69,70,0])]
noncomputable def s11_G6x16:=[([w6,w34,w4,w3,w1,w0],[63,1,7,3,15,4,9,2,78,12,66,19,34,17,68,0]),([w4,w11,w2,w9,w1,w0],[63,1,3,5,23,10,66,67,2,22,26,44,77,0]),([w4,w2,w3,w107,w0],[69,3,8,16,5,11,19,67,9,6,66,1,63,0]),([w4,w241,w2,w3,w1,w0],[63,30,7,35,2,4,11,8,83,12,10,66,3,1,15,21,17,71,73,0]),([w4,w244,w2,w3,w1,w0],[63,69,16,1,2,3,67,26,10,71,0]),([w4,w83,w2,w3,w1,w0],[63,1,19,11,5,2,4,15,66,12,10,8,21,17,73,75,71,0])]
noncomputable def s11_G6x17:=[([w45,w5,w2,w3,w1,w0],[65,2,3,5,70,64,17,8,18,67,63,87,0]),([w5,w15,w2,w3,w1,w0],[65,17,67,1,12,3,24,7,10,29,5,69,64,0]),([w34,w19,w4,w2,w3,w1,w0],[7,16,1,4,63,3,11,66,68,65,70]),([w4,w2,w3,w14,w1],[77,6,28,2,16,5,36,1,65,29,84,63,72,67,0]),([w4,w11,w2,w3,w1,w0],[63,69,16,1,2,3,67,26,10,71,0]),([w15,w4,w2,w3,w1,w27,w0],[12,1,4,35,14,10,7,63,68,3,67,0]),([w4,w245,w2,w3,w1,w0],[63,69,35,16,30,2,11,67,3])]
noncomputable def s11_G6x18:=[([w11,w2,w3,w12,w1,w0],[66,16,67,1,4,13,10,2,3,5,31,63,72,68,0]),([w4,w2,w3,w1,w35,w7,w0],[1,3,4,12,9,16,5,63,71,21,10,2,73,0]),([w18,w4,w11,w2,w3,w1,w0],[1,10,5,3,14,6,67,63,64,13,26,70,68,77,0]),([w76,w8,w4,w2,w3,w1],[63,64,1,9,11,24,5,7,69,2,25,67,0])]
noncomputable def s11_G6x19:=[([w4,w2,w3,w20,w1,w0],[6,15,16,7,8,5,2,14,87,63,89,68,12,64,79,0]),([w26,w4,w2,w3,w20,w1,w0],[32,11,5,66,65,7,15,40,63,64,68,89]),([w46,w4,w2,w3,w1,w0],[69,3,2,14,6,10,4,12,28,11,1,64,63,42,75,65,0]),([w15,w4,w21,w2,w3,w1,w0],[4,35,2,11,7,63,71,8,3,64,65,66,69,0]),([w4,w21,w2,w3,w27,w0],[63,30,11,15,4,18,8,7,14,2,83,12,1,9,10,17,64,70,68,0]),([w6,w4,w2,w3,w27,w0],[63,1,7,35,14,4,9,2,78,12,11,8,34,3,17,70,65,0]),([w15,w4,w59,w2,w3,w1,w0],[12,4,17,29,6,10,11,7,71,8,53,3,63,65,0])]
noncomputable def s11_G6x20:=[([w4,w2,w3,w51,w10,w1,w0],[6,5,11,1,35,15,19,65,2,25,8,78,70,63,0]),([w30,w8,w4,w2,w3,w0],[63,69,8,10,36,6,14,15,2,12,1,3,11,24,70,64,0]),([w4,w21,w2,w3,w1,w0,w89],[35,11,3,2,7,68,63,4,9,10,65,69,66,64,0]),([w4,w2,w3,w1,w7,w0,w17],[6,4,5,9,14,24,12,68,1,21,8,3,2,70,63,73,0]),([w6,w4,w2,w3,w1,w0,w289],[1,19,4,6,7,9,2,17,66,3,8,16,34,0]),([w6,w4,w2,w3,w1,w0,w89],[19,6,4,7,2,71,63,3,8,65,69,66,0])]
noncomputable def s11_G6x21:=[([w24,w15,w4,w3,w1,w0],[65,4,17,69,11,3,10,68,7,6,64,66,0]),([w79,w5,w2,w3,w1,w0],[65,32,11,5,3,70,2,8,64,18,71,67,66,0]),([w5,w2,w3,w1,w7,w0],[65,3,5,11,1,12,14,9,68,13,21,29,2,64,70,78,67,0]),([w5,w11,w2,w3,w1,w0],[2,67,1,16,3,10,5,65,29,63,70,26,31,69,64,98,77,0]),([w4,w2,w3,w1,w280,w0],[64,63,9,69,7,47,6,25,67,3,0]),([w4,w2,w3,w13,w1,w27,w0],[1,15,12,4,9,7,5,64,8,67,63]),([w4,w2,w3,w13,w1,w88,w0],[1,15,12,4,9,5,7,2,64,8,67,24]),([w5,w2,w3,w13,w1,w0],[64,9,67,1,12,19,5,7,3,2,18,11,69,65,0]),([w4,w11,w3,w10,w1,w0],[67,6,2,16,26,10,28,1,5,63,70,23,49,65,66,77,0]),([w6,w15,w4,w3,w1,w0],[6,19,4,11,2,7,9,1,10,12,17,65,24,64,8,63,69,0]),([w8,w4,w2,w3,w13,w1,w0],[10,6,4,3,9,12,8,69,1,25,64,67,0])]
noncomputable def s11_G6x22:=[([w19,w4,w2,w3,w28,w1,w0],[9,11,5,8,4,70,65,7,64,0]),([w4,w21,w2,w3,w52,w1,w0],[30,11,5,1,35,15,8,64,7,68,21,66,63,0]),([w15,w4,w3,w1,w7,w0],[65,4,3,12,11,9,16,10,1,7,68,21,73,2,63,64,0]),([w18,w4,w2,w3,w49,w1,w0],[1,9,3,8,14,11,6,67,64,29,13,25,10,70,0]),([w8,w4,w2,w3,w1,w0],[63,67,10,3,1,69,8,9,25,2,64,0]),([w4,w2,w3,w16,w1,w0],[67,6,15,5,11,14,9,1,2,8,63,76,74,71,72,0]),([w8,w4,w2,w16,w1,w0],[63,1,10,3,8,24,11,2,67,76,20,9,41,69,0])]
noncomputable def s11_G6x23:=[([w6,w5,w2,w3,w1,w0],[5,11,1,19,12,29,9,2,7,78,64,65,17,34,70,66,67,0]),([w34,w66,w4,w2,w3,w1,w0],[16,7,17,4,6,3,1,66,65,68,2,67]),([w4,w11,w2,w3,w10,w1,w0],[6,16,2,5,68,67,14,66,65,70,77,0]),([w4,w2,w3,w146,w1,w0],[68,12,17,3,4,28,1,10,7,2,16,66,63,64,0]),([w4,w2,w3,w52,w1,w0],[6,15,14,2,5,35,10,7,30,83,66,12,64,1,73,63,0]),([w8,w4,w2,w3,w7,w0],[63,1,3,32,24,4,2,9,11,14,12,21,73,7,19,8,0]),([w4,w2,w3,w9,w1,w0],[67,6,2,14,5,28,1,10,66,63,77,64,72,68,0])]
noncomputable def s11_G6x24:=[([w4,w2,w3,w28,w1,w0],[70,5,8,14,1,7,9,4,11,10,65,63,90,15,64,0]),([w4,w2,w3,w1,w168,w0],[63,1,65,5,4,68,12,14,21,9,8,3,29,2,73,72,0]),([w29,w2,w3,w1,w0],[6,10,4,2,14,11,5,15,3,90,65,1,63,9,64,0]),([w57,w5,w2,w3,w1,w0],[64,9,11,5,70,65,3,13,10,18,16,63,67,0]),([w118,w5,w2,w3,w1,w0],[65,17,67,64,9,3,5,70,18,2,69]),([w30,w5,w2,w3,w1,w0],[64,70,15,39,11,65,69,1,9,10,18,3,63,0]),([w4,w2,w10,w1,w0,w17],[79,2,6,23,1,5,19,22,28,4,70,26,20,63,67,0])]
noncomputable def s11_G6x25:=[([w58,w4,w2,w3,w1,w0],[69,3,10,6,2,15,14,11,1,65,9,31,4,75,52,63,64,0]),([w4,w2,w101,w3,w1,w0],[63,1,15,3,4,2,14,10,31,12,64,68,72,75,0]),([w8,w2,w3,w12,w1,w0],[10,67,1,13,8,2,69,9,4,63,7,27,31,11,3,66,68,0])]
noncomputable def s11_G6x26:=[([w4,w2,w3,w14,w1,w0],[67,6,2,16,36,10,1,29,28,65,72,20,77,64,63,84,0]),([w4,w2,w3,w1,w23,w0],[6,10,3,2,4,7,9,12,17,1,66,19,73,63,74,75,0]),([w4,w2,w3,w145,w1,w0],[68,63,14,1,4,29,12,15,8,7,11,32,34,65,0]),([w4,w2,w3,w60,w1,w0],[68,5,12,14,28,2,4,1,11,67,15,65,72,63,64,0]),([w4,w2,w3,w1,w42,w0],[63,1,7,3,10,4,9,17,12,11,24,65,26,72,75,73,0]),([w179,w4,w2,w3,w1,w0],[63,67,10,1,69,29,8,9,25,50,2,64,0]),([w75,w6,w4,w2,w3,w1,w0],[36,2,19,7,9,65,66,6,64,18,20,17,72,0]),([w4,w2,w3,w14,w10,w1],[68,6,5,2,19,11,16,15,65,35,1,25,3,67,77,0]),([w32,w4,w2,w3,w1,w0],[6,10,3,2,4,8,11,12,17,1,24,63,15,64,19,21,72,73,75,0]),([w6,w4,w2,w3,w1,w23,w0],[1,19,4,12,7,9,2,17,63,10,34,73,0]),([w4,w2,w3,w49,w1,w0],[67,6,15,36,2,14,10,1,11,64,19,9,72,29,22,63,71,0])]
noncomputable def s11_G6x27:=[([w172,w4,w2,w3,w1,w0],[63,1,7,3,65,2,4,68,12,8,17,5,16,72,75,0]),([w6,w4,w2,w3,w48,w1,w0],[1,7,6,19,11,9,63,78,15,34,5,66,68]),([w4,w11,w2,w3,w9,w1,w0],[1,16,2,10,5,67,14,66,77,63,68,0]),([w126,w4,w2,w3,w1,w0],[63,65,1,5,4,14,29,12,68,15,8,34,75,66,0]),([w127,w4,w2,w3,w1,w0],[65,67,4,6,17,19,10,12,2,7,11,63,71,64,69,0]),([w4,w21,w2,w3,w10,w1,w0],[11,5,35,63,68,66,8,19,65,64,78,70,0]),([w6,w4,w3,w10,w1,w0],[6,5,19,2,1,15,9,7,35,65,78,12,17,66,64,8,34,63,83,0]),([w6,w4,w2,w3,w10,w1,w0],[7,6,19,2,5,71,63,15,9,65,66,70,83,0]),([w4,w2,w3,w48,w1,w0],[6,28,14,2,7,9,19,11,1,5,78,66,12,74,63,73,0]),([w178,w4,w2,w3,w1,w0],[63,67,1,19,9,8,7,69])]
noncomputable def s11_G6x28:=[([w45,w4,w2,w3,w1,w0],[68,64,2,15,5,8,87,6,10,18,79,3,37,74,66,73,0]),([w197,w4,w2,w3,w1,w0],[68,64,4,17,6,5,69,12,33,2,71,74,66]),([w134,w4,w2,w3,w1,w0],[64,11,70,5,32,2,3,65,87,8,18,79,71,0]),([w4,w3,w10,w1,w7,w0],[68,5,6,14,28,9,11,19,1,65,78,12,21,63,70,64,0]),([w222,w4,w2,w3,w1,w0],[64,11,36,69,14,2,8,28,5,71,75,0]),([w46,w26,w4,w2,w3,w1,w0],[3,32,4,65,69,66,64,1,63,0]),([w4,w2,w3,w10,w13,w1,w0],[6,19,15,2,5,1,67,7,65,35,63,64,70,0]),([w18,w15,w4,w2,w3,w1,w0],[6,10,7,3,14,11,1,67,64,13,26,24,71,63,70,0])]
noncomputable def s11_G6x29:=[([w15,w4,w2,w3,w13,w1,w0],[4,6,3,10,2,69,1,64,63,26,67,65,0]),([w44,w4,w2,w3,w1,w0],[63,1,19,7,9,28,4,2,12,78,11,65,17,72,73,0]),([w34,w15,w4,w3,w1,w0],[68,12,17,3,4,1,7,10,2,67,28,65,63,66,0]),([w6,w15,w4,w2,w3,w1,w0],[19,4,12,7,17,71,63,10,9,65,69,66,0]),([w4,w2,w246,w3,w1,w0],[63,65,1,2,3,4,7,12,68,10,16]),([w5,w4,w11,w2,w3,w1,w0],[2,16,3,10,69,65,98,18,67,63,0]),([w4,w2,w137,w3,w1,w0],[65,67,1,4,12,5,17,3,11,64,63,0]),([w15,w26,w4,w3,w1,w0],[65,4,17,11,69,28,10,3,14,7,8,32,24,63,71,0]),([w15,w4,w2,w3,w1,w0],[65,4,17,67,6,3,10,12,2,63,7,71,64,69,0]),([w206,w4,w2,w3,w1,w0],[63,67,65,17,3,7,71,6,69])]
noncomputable def s11_G6x30:=[([w15,w2,w3,w12,w1,w0],[68,69,13,12,4,17,1,10,2,7,11,66,65,0]),([w58,w19,w4,w2,w3,w1,w0],[10,3,4,8,11,69,9,65,6,70,64,0]),([w8,w82,w2,w3,w1,w0],[63,69,10,1,3,15,2,11,24,39,9,70,0]),([w24,w4,w2,w3,w1,w27,w0],[31,7,4,1,28,63,64,68,70,66,0]),([w38,w4,w2,w3,w1],[69,19,8,67,1,5,11,4,9,6,2,71,0]),([w32,w4,w21,w2,w3,w1,w0],[3,30,8,4,10,1,11,64,35,21,66,63,73,0]),([w4,w2,w3,w13,w27,w0],[67,6,15,14,2,1,4,35,8,39,7,12,9,64,63,70,0]),([w4,w2,w3,w1,w88,w0],[67,6,15,42,14,2,8,7,1,4,12,64,9,5,72,63,71,0])]
noncomputable def s11_G6x31:=[([w5,w2,w1,w0,w17],[67,6,2,10,1,16,20,3,70,8,9,24,29,65,0]),([w19,w4,w2,w3,w1,w27,w0],[9,11,5,8,4,64,70,7,15,63]),([w8,w19,w4,w2,w3,w0],[69,3,10,14,2,1,15,11,9,4,24,19,63,8,70,66,64,0]),([w15,w4,w11,w2,w3,w1,w0],[12,4,17,16,3,71,2,69,65,66,67,0]),([w8,w18,w4,w2,w3,w1,w0],[10,1,11,6,9,24,67,8,64,63,13,25,70,0]),([w5,w25,w2,w3,w1,w0],[64,68,31,12,29,1,10,13,9,2,34,8,16,65,67,0]),([w4,w21,w2,w3,w1,w0,w17],[6,4,5,24,8,2,30,12,10,1,9,64,25,21,20,3,68,70,73,63,0]),([w6,w4,w2,w3,w1,w0,w17],[6,4,5,1,9,2,12,17,8,73,34,24,20,3,68,63,70,0])]
noncomputable def s11_G6x32:=[([w64,w4,w2,w3,w1,w0],[64,10,4,63,70,9,3,1,36,73,65,0]),([w8,w19,w4,w2,w3,w1,w0],[10,4,3,8,11,9,69,64,25,63,70,0]),([w174,w4,w2,w3,w1,w0],[64,15,63,69,7,5,65,39,33,6,2,75,0]),([w4,w21,w2,w3,w1,w0,w292],[30,35,3,11,1,8,10,64,4,9,16,21,63,66,0]),([w98,w4,w2,w3,w1,w0],[65,4,11,15,70,5,10,3,9,16,64,63,73,0]),([w29,w4,w2,w3,w1,w0],[65,4,2,11,10,5,69,15,14,3,64,63,75,0]),([w5,w19,w2,w3,w1,w0],[64,9,11,70,5,65,3,69,1,10,18,63,0]),([w75,w19,w2,w3,w1,w0],[90,10,65,4,1,9,3,24,64,13,47,52,72,0]),([w4,w2,w3,w1,w163,w0],[67,6,15,4,19,2,8,14,1,12,7,9,63,99,10,74,71])]
noncomputable def s11_G6x33:=[([w5,w26,w2,w3,w1,w0],[65,2,11,5,3,6,32,89,64,69,40,18,71,0]),([w5,w24,w2,w3,w1,w0],[68,31,64,2,1,8,69,3,54,33,18,75,65,63,0]),([w75,w24,w2,w3,w1,w0],[86,2,65,36,64,5,54,58,18,71,72,69,0]),([w8,w24,w4,w2,w3,w1,w0],[4,2,31,1,8,64,11,63,66,26,69,71,70,0]),([w8,w25,w4,w2,w3,w0],[63,1,11,3,32,4,10,24,14,15,2,12,17,8,9,64,69,0]),([w5,w21,w2,w3,w1,w0],[64,11,35,10,30,5,2,12,3,83,8,1,9,21,17,65,66,78,67,0]),([w6,w5,w4,w2,w3,w1,w0],[7,19,11,9,2,64,66,65,70,18,20,68]),([w6,w66,w4,w2,w3,w1,w0],[19,4,7,9,17,64,2,66,69,65,12]),([w25,w4,w2,w3,w1,w0,w17],[6,4,31,1,5,8,14,68,12,63,9,2,25,34,3,70,64,0]),([w8,w18,w4,w2,w3,w0],[67,6,10,14,2,36,8,1,11,19,9,24,70,63,64,0])]
noncomputable def s11_D6:=(BN (BN (BN (BN (BN (BN (BL s11_G6x0) (BL s11_G6x1)) (BN (BL s11_G6x2) (BL s11_G6x3))) (BN (BN (BL s11_G6x4) (BL s11_G6x5)) (BL s11_G6x6))) (BN (BL s11_G6x7) (BN (BL s11_G6x8) (BL s11_G6x9)))) (BN (BN (BN (BL s11_G6x10) (BL s11_G6x11)) (BN (BL s11_G6x12) (BN (BL s11_G6x13) (BL s11_G6x14)))) (BN (BN (BL s11_G6x15) (BN (BL s11_G6x16) (BL s11_G6x17))) (BL s11_G6x18)))) (BN (BN (BN (BL s11_G6x19) (BN (BL s11_G6x20) (BL s11_G6x21))) (BN (BN (BN (BL s11_G6x22) (BL s11_G6x23)) (BL s11_G6x24)) (BN (BL s11_G6x25) (BL s11_G6x26)))) (BN (BN (BN (BL s11_G6x27) (BL s11_G6x28)) (BL s11_G6x29)) (BN (BN (BL s11_G6x30) (BL s11_G6x31)) (BN (BL s11_G6x32) (BL s11_G6x33))))))
set_option maxHeartbeats 0 in theorem s11_C6x0 : K true s11_T s11_t 5 s11_D5 s11_G6x0 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C6x1 : K true s11_T s11_t 5 s11_D5 s11_G6x1 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C6x2 : K true s11_T s11_t 5 s11_D5 s11_G6x2 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C6x3 : K true s11_T s11_t 5 s11_D5 s11_G6x3 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C6x4 : K true s11_T s11_t 5 s11_D5 s11_G6x4 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C6x5 : K true s11_T s11_t 5 s11_D5 s11_G6x5 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C6x6 : K true s11_T s11_t 5 s11_D5 s11_G6x6 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C6x7 : K true s11_T s11_t 5 s11_D5 s11_G6x7 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C6x8 : K true s11_T s11_t 5 s11_D5 s11_G6x8 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C6x9 : K true s11_T s11_t 5 s11_D5 s11_G6x9 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C6x10 : K true s11_T s11_t 5 s11_D5 s11_G6x10 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C6x11 : K true s11_T s11_t 5 s11_D5 s11_G6x11 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C6x12 : K true s11_T s11_t 5 s11_D5 s11_G6x12 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C6x13 : K true s11_T s11_t 5 s11_D5 s11_G6x13 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C6x14 : K true s11_T s11_t 5 s11_D5 s11_G6x14 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C6x15 : K true s11_T s11_t 5 s11_D5 s11_G6x15 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C6x16 : K true s11_T s11_t 5 s11_D5 s11_G6x16 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C6x17 : K true s11_T s11_t 5 s11_D5 s11_G6x17 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C6x18 : K true s11_T s11_t 5 s11_D5 s11_G6x18 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C6x19 : K true s11_T s11_t 5 s11_D5 s11_G6x19 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C6x20 : K true s11_T s11_t 5 s11_D5 s11_G6x20 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C6x21 : K true s11_T s11_t 5 s11_D5 s11_G6x21 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C6x22 : K true s11_T s11_t 5 s11_D5 s11_G6x22 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C6x23 : K true s11_T s11_t 5 s11_D5 s11_G6x23 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C6x24 : K true s11_T s11_t 5 s11_D5 s11_G6x24 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C6x25 : K true s11_T s11_t 5 s11_D5 s11_G6x25 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C6x26 : K true s11_T s11_t 5 s11_D5 s11_G6x26 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C6x27 : K true s11_T s11_t 5 s11_D5 s11_G6x27 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C6x28 : K true s11_T s11_t 5 s11_D5 s11_G6x28 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C6x29 : K true s11_T s11_t 5 s11_D5 s11_G6x29 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C6x30 : K true s11_T s11_t 5 s11_D5 s11_G6x30 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C6x31 : K true s11_T s11_t 5 s11_D5 s11_G6x31 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C6x32 : K true s11_T s11_t 5 s11_D5 s11_G6x32 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C6x33 : K true s11_T s11_t 5 s11_D5 s11_G6x33 = true := rfl
theorem s11_I6 : LevelNT true s11_T 6 s11_D6 := (LN (LN (LN (LN (LN (LN (LL s11_B s11_W s11_I5 s11_C6x0) (LL s11_B s11_W s11_I5 s11_C6x1)) (LN (LL s11_B s11_W s11_I5 s11_C6x2) (LL s11_B s11_W s11_I5 s11_C6x3))) (LN (LN (LL s11_B s11_W s11_I5 s11_C6x4) (LL s11_B s11_W s11_I5 s11_C6x5)) (LL s11_B s11_W s11_I5 s11_C6x6))) (LN (LL s11_B s11_W s11_I5 s11_C6x7) (LN (LL s11_B s11_W s11_I5 s11_C6x8) (LL s11_B s11_W s11_I5 s11_C6x9)))) (LN (LN (LN (LL s11_B s11_W s11_I5 s11_C6x10) (LL s11_B s11_W s11_I5 s11_C6x11)) (LN (LL s11_B s11_W s11_I5 s11_C6x12) (LN (LL s11_B s11_W s11_I5 s11_C6x13) (LL s11_B s11_W s11_I5 s11_C6x14)))) (LN (LN (LL s11_B s11_W s11_I5 s11_C6x15) (LN (LL s11_B s11_W s11_I5 s11_C6x16) (LL s11_B s11_W s11_I5 s11_C6x17))) (LL s11_B s11_W s11_I5 s11_C6x18)))) (LN (LN (LN (LL s11_B s11_W s11_I5 s11_C6x19) (LN (LL s11_B s11_W s11_I5 s11_C6x20) (LL s11_B s11_W s11_I5 s11_C6x21))) (LN (LN (LN (LL s11_B s11_W s11_I5 s11_C6x22) (LL s11_B s11_W s11_I5 s11_C6x23)) (LL s11_B s11_W s11_I5 s11_C6x24)) (LN (LL s11_B s11_W s11_I5 s11_C6x25) (LL s11_B s11_W s11_I5 s11_C6x26)))) (LN (LN (LN (LL s11_B s11_W s11_I5 s11_C6x27) (LL s11_B s11_W s11_I5 s11_C6x28)) (LL s11_B s11_W s11_I5 s11_C6x29)) (LN (LN (LL s11_B s11_W s11_I5 s11_C6x30) (LL s11_B s11_W s11_I5 s11_C6x31)) (LN (LL s11_B s11_W s11_I5 s11_C6x32) (LL s11_B s11_W s11_I5 s11_C6x33))))))
noncomputable def s11_G7x0:=[([w19,w4,w2,w3,w1,w0],[8,4,7,3,72,16,9,11,65,5,1,15,70,69,10,14,6,64,0]),([w30,w4,w2,w3,w1,w0],[8,36,7,72,39,16,63,15,3,69,30,9,14,70,10,65,1,12,11,64,0]),([w2,w3,w12,w1,w0],[8,2,5,7,16,75,72,13,6,4,1,9,10,11,67,27,3,0]),([w18,w4,w2,w3,w1,w0],[1,8,7,75,6,11,9,64,14,36,5,67,19,70,10,4,0]),([w31,w4,w2,w3,w1,w0],[67,6,15,2,1,3,16,5,24,70,8,9,29,13,19,69,75,0]),([w4,w21,w2,w3,w1,w0],[6,3,7,35,66,15,11,30,2,10,64,4,1,83,12,5,17,63,9,16,21,72,73,0]),([w6,w4,w2,w3,w1,w0],[6,19,4,5,1,7,66,9,2,63,12,17,78,8,16,34,72,73,0]),([w25,w4,w2,w3,w1,w0],[1,4,7,31,12,3,65,15,63,8,16,91,10,14,64,9,2,34,75,73,68,0]),([w26,w4,w2,w3,w1,w0],[3,2,7,72,14,8,63,32,11,5,69,28,89,65,1,6,12,64,75,0]),([w24,w4,w2,w3,w1,w0],[4,16,7,31,2,3,72,8,68,28,66,1,14,69,6,30,75,71,64,0]),([w76,w4,w2,w3,w1,w0],[69,29,67,6,8,19,9,5,1,17,16,7,2,11,41,64,0])]
noncomputable def s11_G7x1:=[([w34,w4,w2,w3,w1,w0],[6,2,5,75,16,1,7,63,28,3,4,70,67,68,19,33,0]),([w110,w4,w2,w3,w1,w0],[69,19,67,1,2,16,63,8,9,5,10,7,3,53,18,0]),([w4,w2,w3,w13,w1,w0],[6,3,15,4,9,39,67,7,1,64,2,12,69,19,10,11,37,0]),([w4,w11,w2,w3,w1,w0],[6,3,16,2,69,5,10,63,1,67,19,14,4,66,38,7,44,77,72,75,0]),([w4,w2,w3,w1,w7,w0],[6,4,5,11,3,9,65,1,16,63,88,12,14,68,19,21,8,2,75,73,72,0])]
noncomputable def s11_G7x2:=[([w4,w2,w3,w10,w1,w0],[6,7,2,16,75,1,28,65,19,11,5,87,67,35,3,0]),([w5,w2,w3,w1,w0],[8,16,7,2,19,6,75,10,11,1,29,5,67,9,70,72,0]),([w8,w4,w2,w3,w1,w0],[6,10,3,69,24,2,8,63,11,1,67,15,9,19,7,13,18,41,72,75,0]),([w4,w2,w3,w1,w0,w89],[69,3,2,6,67,8,1,9,7,4,71,25,44,10,11,5,0]),([w4,w2,w3,w1,w0,w17],[69,2,10,6,14,75,5,1,4,9,24,73,25,3,0]),([w5,w4,w2,w3,w1,w0],[70,5,8,16,3,2,11,67,9,10,29,65,72,15,64,69,0]),([w66,w4,w2,w3,w1,w0],[69,3,8,2,14,7,6,15,5,1,70,9,4,65,24,64,73,72,0]),([w75,w4,w2,w3,w1,w0],[67,10,2,36,72,4,16,12,7,9,6,8,3,25,65,5,24,64,0]),([w4,w2,w3,w1,w27,w0],[6,8,7,75,1,11,9,63,14,35,4,70,10,67,3,0]),([w4,w2,w3,w1,w0,w169],[69,3,10,6,67,1,9,11,19,17,63,16,23,37,2,7,0]),([w15,w4,w2,w3,w1,w0],[6,4,2,3,14,67,11,10,65,12,1,17,69,24,7,5,26,53,68,0])]
noncomputable def s11_D7:=(BN (BN (BL s11_G7x0) (BL s11_G7x1)) (BL s11_G7x2))
set_option maxHeartbeats 0 in theorem s11_C7x0 : K true s11_T s11_t 6 s11_D6 s11_G7x0 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C7x1 : K true s11_T s11_t 6 s11_D6 s11_G7x1 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C7x2 : K true s11_T s11_t 6 s11_D6 s11_G7x2 = true := rfl
theorem s11_I7 : LevelNT true s11_T 7 s11_D7 := (LN (LN (LL s11_B s11_W s11_I6 s11_C7x0) (LL s11_B s11_W s11_I6 s11_C7x1)) (LL s11_B s11_W s11_I6 s11_C7x2))
noncomputable def s11_G8x0:=[([w4,w2,w3,w1,w0],[6,8,3,16,7,2,4,15,5,11,1,72,75,12,19,9,10,14,0])]
noncomputable def s11_D8:=(BL s11_G8x0)
theorem s11_C8x0 : K true s11_T s11_t 7 s11_D7 s11_G8x0 = true := rfl
theorem s11_I8 : LevelNT true s11_T 8 s11_D8 := (LL s11_B s11_W s11_I7 s11_C8x0)
theorem s11_L : LowN true s11_R s11_T 9 := lowSearchT s11_B s11_I8 48 (rfl)
def stop_T : Nat := 0x3f2e33a0ffee33003f2e33a0ffee3300
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,16,17),(1,8,10),(2,33,37),(3,0,8),(4,1,17),(5,5,37)]
theorem stop_B : baseOK stop_T stop_R stop_E = true := rfl
def stop_Z : List SliceD := [(0xffffffff00000000ffffffff00000000,9,[0,4,3,2,1])]
theorem stop_Y : ∀ s ∈ stop_Z, SliceN true stop_R stop_T s := by
  unfold stop_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=32) stop_B s11_B s11_L rfl,by simp⟩
def stop_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def stop_t : Tabs := (1,0,stop_C.map (mkCut true stop_Z),RE,RE)
theorem stop_W : TabsP true stop_R stop_T stop_t := ⟨cutsGoodT stop_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def stop_D8 : BTree StP := BL []
theorem stop_I8 : LevelNT true stop_T 8 stop_D8 := levelEmpty
noncomputable def stop_G9x0:=[([w4,w2,w3,w1,w0,w293],[1])]
noncomputable def stop_D9:=(BL stop_G9x0)
theorem stop_C9x0 : K true stop_T stop_t 8 stop_D8 stop_G9x0 = true := rfl
theorem stop_I9 : LevelNT true stop_T 9 stop_D9 := (LL stop_B stop_W stop_I8 stop_C9x0)
theorem stop_L : LowN true stop_R stop_T 10 := lowSearchT stop_B stop_I9 47 (rfl)

def target (x : Fin 6 → Bool) : Bool := (4552633039899734784 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)
def theInputs : List Sig := rootsW [0,1,2,3,4,5]
def graphF : Sig := W 83981256548544733276092417565858345728
def graph : Sig := W stop_T
theorem graphF_0 : bit ⟨0, by omega⟩ graphF = false := by decide +kernel
theorem nrm_graphF : nrm true graphF = graph := by
  have heq : graphF = graph := by decide +kernel
  change (if true && bit ⟨0, by omega⟩ graphF then neg graphF else graphF) = graph
  rw [graphF_0]
  simpa using heq
theorem graph_proper : proper graph := (baseOK_ok stop_B).prop
theorem graphF_proper : proper graphF := by unfold proper; decide +kernel
theorem hle01 : wiresLe ⟨8, by omega⟩ ⟨10, by omega⟩ theInputs := wiresLe_of_all (by decide +kernel)
theorem hle12 : wiresLe ⟨10, by omega⟩ ⟨26, by omega⟩ theInputs := wiresLe_of_all (by decide +kernel)
theorem hle23 : wiresLe ⟨26, by omega⟩ ⟨62, by omega⟩ theInputs := wiresLe_of_all (by decide +kernel)
theorem hT0 : bit ⟨8, by omega⟩ graphF = true := by decide +kernel
theorem hT1 : bit ⟨10, by omega⟩ graphF = false := by decide +kernel
theorem hT2 : bit ⟨26, by omega⟩ graphF = true := by decide +kernel
theorem hT3 : bit ⟨62, by omega⟩ graphF = false := by decide +kernel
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
theorem excludes (low : LowN true [0,1,2,3,4,5] stop_T 10) :
    ∀ k, k < 10 → ¬Live true graph k theInputs.toFinset := by
  intro k small run
  have steps := list_run run theInputs (by decide +kernel) rfl
  obtain ⟨q, bank, built, hit, limit⟩ := contraction (observe_proper graph_proper)
    steps (theInputs.map observe) Reach.start (fun _ h => Or.inl h)
  have bound := low q bank built hit
  omega
theorem lower (t : ℕ) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 target t) : 12 ≤ t := by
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

def tableWitness : Circuit := ⟨[⟨.and, [2, 5]⟩, ⟨.or, [4, 6]⟩, ⟨.and, [0, 7]⟩, ⟨.or, [3, 8]⟩, ⟨.and, [1, 4]⟩, ⟨.and, [1, 3]⟩, ⟨.and, [6, 10]⟩, ⟨.not, [12]⟩, ⟨.not, [11]⟩, ⟨.and, [9, 14]⟩, ⟨.or, [10, 15]⟩, ⟨.and, [13, 16]⟩], 17⟩

set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 6 LB.target 12 := by
  refine ⟨tableWitness, by simp [FanInTwo, tableWitness], by decide, ?_⟩
  decide +kernel

end Main

end PEqualNP.Outside.V_meta_129012__k12

theorem PEqualNP.Outside.V_meta_129012__k12 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4552633039899734784 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4552633039899734784 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_129012__k12.Main.upper, PEqualNP.Outside.V_meta_129012__k12.LB.lower⟩
