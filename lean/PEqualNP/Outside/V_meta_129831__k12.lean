import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_129831__k12

open PEqualNP.CircuitLowerBounds
abbrev Sig := BitVec 64
def zero : Sig := 0
def one : Sig := BitVec.allOnes 64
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
def bit (i : Fin 64) (a : Sig) : Bool := a.getLsbD i.val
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
abbrev Row := Fin 64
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
def W (a : Nat) : Sig := BitVec.ofNat 64 a
def full : Nat := 0xffffffffffffffff
def xN : Nat → Nat
  | 0 => 0xaaaaaaaaaaaaaaaa
  | 1 => 0xcccccccccccccccc
  | 2 => 0xf0f0f0f0f0f0f0f0
  | 3 => 0xff00ff00ff00ff00
  | 4 => 0xffff0000ffff0000
  | 5 => 0xffffffff00000000
  | _ => 0x0000000000000000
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
theorem W_inj {a b : Nat} (ha : a < 2^64) (hb : b < 2^64) (h : W a = W b) : a = b := by
  have := congrArg BitVec.toNat h
  simpa only [W,BitVec.toNat_ofNat,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] using this
def rootsW (R : List Nat) : List Sig := R.map fun i => W (xN i)
def LowN (u : Bool) (R : List Nat) (T L : Nat) : Prop := Lower u (rootsW R) (W T) L
abbrev SliceD := Nat × Nat × List Nat
def SliceN (u : Bool) (R : List Nat) (T : Nat) (s : SliceD) : Prop :=
  Slice u (rootsW R) (W T) (W s.1) s.2.1 ∧ ∀ v ∈ s.2.2, v ∈ R
def baseOK (T : Nat) (R : List Nat) (E : List (Nat × Nat × Nat)) : Bool :=
  decide (T < 2^64) && !(T.testBit 0) && (E.map Prod.fst == R) && !R.isEmpty && decide (rootsW R).Nodup &&
  R.all (fun i => !((xN i).testBit 0)) &&
  E.all (fun e => decide (e.2.1 < 64) && decide (e.2.2 < 64) && (T.testBit e.2.1 != T.testBit e.2.2) &&
    R.all (fun i => i == e.1 || (xN i).testBit e.2.1 == (xN i).testBit e.2.2))
abbrev BaseP (T : Nat) (R : List Nat) : Prop :=
  T < 2^64 ∧ plainWord (W T) = true ∧ (rootsW R).Nodup ∧ (rootsW R).all plainWord = true ∧
  (∀ a ∈ rootsW R, Essential (W T) (rootsW R) a) ∧ proper (W T)
theorem BaseP.lt {T R} (h : BaseP T R) : T < 2^64 := h.1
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
  (List.range 64).all (fun r => let q := rowOf vs w r
    Nat.blt q 64 && d.testBit q && (T.testBit q == G.testBit r)) &&
  R.all (fun i => (List.range 64).all (fun r => !((xN i).testBit (rowOf vs w r))) ||
    (List.range 64).all (fun r => (xN i).testBit (rowOf vs w r)) ||
    R'.any (fun j => (List.range 64).all (fun r => (xN i).testBit (rowOf vs w r) == (xN j).testBit r)))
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
def sepOK (T : Nat) (p : Nat × Nat) : Bool := Nat.blt p.1 64 && Nat.blt p.2 64 && T.testBit p.1 && !(T.testBit p.2)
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
  Nat.blt p 64 && Nat.blt n 64 && l.all (fun x => !(Nat.testBit x p) || Nat.testBit x n || Nat.beq x a)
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
    ∃ (hp : p < 64) (hn : n < 64), H.owns (W a) ⟨p,hp⟩ ⟨n,hn⟩ := by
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
theorem kw_sound {T k : Nat} {l : List Nat} (nd : (l.map W).Nodup) (size : l.length = k+1) (lt : ∀ x ∈ l, x < 2^64) (q : KwD)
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
    have fw : ∀ p n, findW l p n < 2^64 := by
      intro p n
      unfold findW
      cases hf : l.find? (fun x => Nat.testBit x p && !(Nat.testBit x n)) with
      | none => exact Nat.two_pow_pos 64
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
    let v := Nat.land (Nat.xor (Nat.shiftRight x 13) (Nat.xor (Nat.shiftRight x 29) (Nat.xor (Nat.shiftRight x 43) (Nat.shiftRight x 59)))) 63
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
  | [x] => Nat.blt x (2^64)
  | x::y::l => Nat.blt x y && asc (y::l)
theorem asc_ok {l : List Nat} (h : asc l = true) : l.Pairwise (· < ·) ∧ ∀ x ∈ l, x < 2^64 := by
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
      have sub : ∀ x ∈ kidN p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb, x < 2^64 := by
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
        · have l1 : p.1 < 2^64 := lt _ ((pm _).mpr (Or.inl rfl))
          have l2 : p.2.1 < 2^64 := lt _ ((pm _).mpr (Or.inr (Or.inl rfl)))
          have la : Nat.land p.1 p.2.1 < 2^64 := Nat.lt_of_le_of_lt (Nat.and_le_left) l1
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
      (Nat.land (Nat.xor (Nat.shiftRight x 13) (Nat.xor (Nat.shiftRight x 29)
        (Nat.xor (Nat.shiftRight x 43) (Nat.shiftRight x 59)))) 63)) 63) fun acc' =>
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
    (hr1 : ∀ r : Row, wiresLe r ⟨63, by omega⟩ w0)
    (hT0 : bit ⟨0, by omega⟩ T = true) (hT1 : bit ⟨63, by omega⟩ T = false)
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
  have hrw1 : ∀ r : Row, wiresLe r ⟨63, by omega⟩ w1 :=
    fun r => mono_exec gs1 w0 hleg1 h1not (hr1 r)
  have h_eq : h = neg T := by
    have h01_ne : bit ⟨0, by omega⟩ h ≠ bit ⟨63, by omega⟩ h := by
      intro heq
      have hle_all : wiresLe ⟨0, by omega⟩ ⟨63, by omega⟩ (w1 ++ [neg h]) :=
        wiresLe_append_not (h0w1 ⟨63, by omega⟩) (by rw [bit_neg, bit_neg, heq]; exact id)
      have hfinal := mono_exec gs2 (w1 ++ [neg h]) hleg2 h2not hle_all outIdx
      rw [hout2, hT0, hT1] at hfinal
      exact Bool.noConfusion (hfinal rfl)
    have hle_h : bit ⟨0, by omega⟩ h = true → bit ⟨63, by omega⟩ h = true := by
      cases hi : g.inputs with
      | nil => simp [h, hi, bit_zero]
      | cons idx _ =>
        simp only [h, hi, List.map_cons, List.headD_cons]
        exact h0w1 ⟨63, by omega⟩ idx
    have hh0 : bit ⟨0, by omega⟩ h = false := by
      cases hb : bit ⟨0, by omega⟩ h
      · rfl
      · exact False.elim (h01_ne (hb.trans (hle_h hb).symm))
    have hh1 : bit ⟨63, by omega⟩ h = true := by
      cases hb : bit ⟨63, by omega⟩ h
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
    · have hle_r : wiresLe r ⟨63, by omega⟩ (w1 ++ [neg h]) :=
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
    have := congrArg (bit ⟨63, by omega⟩) h_eq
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
-- Generic verifier adapted from b-chase's V_meta_127691__k13 (Apache-2.0).
-- All row-specific search states, hints and circuit gates are regenerated.
theorem phaseSlice {R T R' G E' d L vs w} {flip : Bool}
    (hB : baseOK G R' E' = true) (hL : LowN true R' G L)
    (h : sliceChk R (if flip then Nat.xor T full else T) R' G d vs w = true) :
    SliceN true R T (d,L,vs) := by
  have b := baseOK_ok hB
  simp only [sliceChk, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    beq_iff_eq, Bool.not_eq_true', List.any_eq_true, Nat.blt_eq, List.contains_eq_mem,
    decide_eq_true_eq] at h
  obtain ⟨⟨hv,hr⟩,hR⟩ := h
  let f : Row → Row := fun r => ⟨rowOf vs w r.val,(hr r.val r.isLt).1.1⟩
  have fe (r : Row) (a : Nat) : bit (f r) (W a) = a.testBit (rowOf vs w r.val) := bit_W _ _
  let v := restrictRows f (observe (W T))
  have e : (if flip then inv v else v) = observe (W G) := by
    funext r
    have eq := (hr r.val r.isLt).2
    change (if flip then Nat.xor T full else T).testBit (f r).val = G.testBit r.val at eq
    have hf : full.testBit (f r).val = true := by rw [← bit_W (f r) full, W_full, bit_one]
    have obs : v r = T.testBit (f r).val := bit_W _ _
    change (if flip then inv v else v) r = bit r (W G)
    rw [bit_W, ← eq]
    cases flip
    · exact obs
    · change Bool.not (v r) = (Nat.xor T full).testBit (f r).val
      rw [obs, tb_xor, hf]
      cases T.testBit (f r).val <;> rfl
  refine ⟨⟨f,rootsW R',?_,?_,?_,?_⟩,hv⟩
  · intro r
    rw [fe]
    exact (hr r.val r.isLt).1.2
  · intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    rcases hR i hi with (h | h) | ⟨j,hj,h⟩
    · exact Or.inr (Or.inl ⟨false,funext fun r => (fe r _).trans (h r.val r.isLt)⟩)
    · exact Or.inr (Or.inl ⟨true,funext fun r => (fe r _).trans (h r.val r.isLt)⟩)
    · have eq : restrictRows f (observe (W (xN i))) = observe (W (xN j)) := by
        funext r
        exact (fe r _).trans ((h r.val r.isLt).trans (bit_W r _).symm)
      rw [eq]
      exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hj))
  · intro hc
    apply observe_proper b.prop
    rw [← e]
    cases flip
    · exact hc
    · exact inv_constant hc
  · intro p bank run hit
    apply hL p bank run
    rw [← e]
    cases flip
    · exact hit
    · exact avail_inv rfl hit

theorem lowProjected {R T E d L vs k}
    (hB : baseOK T R E = true) (sl : SliceN true R T (d,L,vs))
    (h : k < L + sumc d (R.map xN)) : LowN true R T (k+1) := by
  have root := baseOK_ok hB
  obtain ⟨⟨f,roots,dom,rest,nc,lo⟩,_⟩ := sl
  apply lowOf hB
  intro j hj live
  have run := list_run live (rootsW R) root.nodup rfl
  have supply' : supply true (roots.map observe)
      (((rootsW R).map observe).map (restrictRows f)) := by
    intro v hv
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hv
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp ha
    exact rest w hw
  have cost' : sumc d (R.map xN) ≤ mass (((rootsW R).map observe).map (restrictRows f)) := by
    simpa only [rootsW, RF, List.map_map, Function.comp_def] using sumc_ok dom (R.map xN)
  have bound := projected_bound f run nc Reach.start supply' lo
  change L + mass (((rootsW R).map observe).map (restrictRows f)) ≤ 0+j at bound
  omega

def w0 : Nat := 0x0000aaaa0000aaaa
def w1 : Nat := 0x0000cccc0000cccc
def w2 : Nat := 0x0000eeee0000eeee
def w3 : Nat := 0x0000f0f00000f0f0
def w4 : Nat := 0x0000fcfc0000fcfc
def w5 : Nat := 0x0000ff000000ff00
def w6 : Nat := 0x00fc00fc00fc00fc
def w7 : Nat := 0x0303000003030000
def w8 : Nat := 0x0303030300000000
def w9 : Nat := 0x0a0a0a0a0a0a0a0a
def w10 : Nat := 0x0c0c0c0c0c0c0c0c
def w11 : Nat := 0x0f000f000f000f00
def w12 : Nat := 0x0f0f00000f0f0000
def w13 : Nat := 0x1111111100000000
def w14 : Nat := 0x2222000022220000
def w15 : Nat := 0x2222222200000000
def w16 : Nat := 0x2222222222222222
def w17 : Nat := 0x2222aaaa2222aaaa
def w18 : Nat := 0x22aa00aa22aa00aa
def w19 : Nat := 0x22aa22aa22aa22aa
def w20 : Nat := 0x3030000030300000
def w21 : Nat := 0x3030303000000000
def w22 : Nat := 0x3030303030303030
def w23 : Nat := 0x30f000f030f000f0
def w24 : Nat := 0x3131313100000000
def w25 : Nat := 0x3300000033000000
def w26 : Nat := 0x3300330033003300
def w27 : Nat := 0x3333000000000000
def w28 : Nat := 0x3333000033330000
def w29 : Nat := 0x3333222233332222
def w30 : Nat := 0x3333303033333030
def w31 : Nat := 0x3333333300000000
def w32 : Nat := 0x3333ffff00000000
def w33 : Nat := 0x33ff000033ff0000
def w34 : Nat := 0x33ff00ff00000000
def w35 : Nat := 0x33ff33ff00000000
def w36 : Nat := 0x5555005500000000
def w37 : Nat := 0x8888888888888888
def w38 : Nat := 0x8888aaaa8888aaaa
def w39 : Nat := 0xa0a0a0a0a0a0a0a0
def w40 : Nat := 0xaa00aa00aa00aa00
def w41 : Nat := 0xaaaa0000aaaa0000
def w42 : Nat := 0xaaaa00aa00000000
def w43 : Nat := 0xaaaa00aaaaaa00aa
def w44 : Nat := 0xaaaaa0a0aaaaa0a0
def w45 : Nat := 0xaaaaaaaaaaaaaaaa
def w46 : Nat := 0xbbbbaaaabbbbaaaa
def w47 : Nat := 0xc0c0c0c0f0f0f0f0
def w48 : Nat := 0xcc00cc00cc00cc00
def w49 : Nat := 0xcc00ee00cc00ee00
def w50 : Nat := 0xcc00ff00cc00ff00
def w51 : Nat := 0xcccc0000cccc0000
def w52 : Nat := 0xcccc0000ffff0000
def w53 : Nat := 0xcccccccccccccccc
def w54 : Nat := 0xcccceeeecccceeee
def w55 : Nat := 0xccccfcfcccccfcfc
def w56 : Nat := 0xccccffccccccffcc
def w57 : Nat := 0xcececececececece
def w58 : Nat := 0xcfcf0000cfcf0000
def w59 : Nat := 0xcfcfcccccfcfcccc
def w60 : Nat := 0xdd550000dd550000
def w61 : Nat := 0xdddd0000dddd0000
def w62 : Nat := 0xee00ee00cc00cc00
def w63 : Nat := 0xeeeeeeeecccccccc
def w64 : Nat := 0xeeeeeeeeeeeeeeee
def w65 : Nat := 0xf000f000f000f000
def w66 : Nat := 0xf0f00000f0f00000
def w67 : Nat := 0xf0f0f0f0f0f0f0f0
def w68 : Nat := 0xf0f0fcfcf0f0fcfc
def w69 : Nat := 0xf3f30000f0f00000
def w70 : Nat := 0xf3f30000f3f30000
def w71 : Nat := 0xf3f3f0f0f0f0f0f0
def w72 : Nat := 0xf3f3f3f3f0f0f0f0
def w73 : Nat := 0xf5f50000f5f50000
def w74 : Nat := 0xf5f5f5f500000000
def w75 : Nat := 0xfc00fc00fc00fc00
def w76 : Nat := 0xfcf0fcf0fcf0fcf0
def w77 : Nat := 0xfcf0fff0fcf0fff0
def w78 : Nat := 0xfcfc0000fcfc0000
def w79 : Nat := 0xfcfc00fcfcfc00fc
def w80 : Nat := 0xfcfcccccfcfccccc
def w81 : Nat := 0xfcfcf0f0fcfcf0f0
def w82 : Nat := 0xfcfcfcfcfcfcfcfc
def w83 : Nat := 0xff000000ff000000
def w84 : Nat := 0xff003300ff003300
def w85 : Nat := 0xff00cc00ff00cc00
def w86 : Nat := 0xff00f000ff00f000
def w87 : Nat := 0xff00ff00ff00ff00
def w88 : Nat := 0xff33ff00ff33ff00
def w89 : Nat := 0xffccccccffcccccc
def w90 : Nat := 0xffff0000ffff0000
def w91 : Nat := 0xffff00ff00000000
def w92 : Nat := 0xffff2222ffff2222
def w93 : Nat := 0xffff333300000000
def w94 : Nat := 0xffffaaaaffffaaaa
def w95 : Nat := 0xffffccccffffcccc
def w96 : Nat := 0xfffff0f000000000
def w97 : Nat := 0xfffff0f0fffff0f0
def w98 : Nat := 0xffffffff00000000
def s0_T : Nat := 0x6666666666666666
def s0_R : List Nat := [0,1]
def s0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2)]
theorem s0_B : baseOK s0_T s0_R s0_E = true := rfl
def s0_Z : List SliceD := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s0_Y : ∀ q ∈ s0_Z, SliceN true s0_R s0_T q := by
  intro q h; cases h
def s0_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s0_t : Tabs := (0,4,s0_C.map (mkCut true s0_Z),(RN (RN (RL (1,0)) (RL (2,0))) (RN (RL (1,3)) (RL (2,3)))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s0_W : TabsP true s0_R s0_T s0_t := ⟨cutsGoodT s0_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s0_D1 : BTree StP := BL []
theorem s0_I1 : LevelNT true s0_T 1 s0_D1 := levelEmpty
noncomputable def s0_G2x0 : List StP := [([w45,w53],[1,4,3,2])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s0_G2x0_ok : K true s0_T s0_t 1 s0_D1 s0_G2x0 = true := rfl
noncomputable def s0_D2 : BTree StP := (BL s0_G2x0)
theorem s0_I2 : LevelNT true s0_T 2 s0_D2 := (LL s0_B s0_W s0_I1 s0_G2x0_ok)
theorem s0_L : LowN true s0_R s0_T 3 := lowSearchT s0_B s0_I2 0 rfl
def s1_T : Nat := 0x6e6e6e6e6e6e6e6e
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
theorem s1_B : baseOK s1_T s1_R s1_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s1_slice : SliceN true s1_R s1_T (0x00000000000000f0,3,[0,1]) := mkSlice (w := 4) s1_B s0_B s0_L rfl
theorem s1_L : LowN true s1_R s1_T 4 := lowProjected (k := 3) s1_B s1_slice (by decide)
def s2_T : Nat := 0x1aba1aba1aba1aba
def s2_R : List Nat := [0,1,2,3]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,5,13)]
theorem s2_B : baseOK s2_T s2_R s2_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s2_slice : SliceN true s2_R s2_T (0x0000000000003333,4,[0,2,3]) := mkSlice (w := 0) s2_B s1_B s1_L rfl
theorem s2_L : LowN true s2_R s2_T 5 := lowProjected (k := 4) s2_B s2_slice (by decide)
def s3_T : Nat := 0x3efe3efe3efe3efe
def s3_R : List Nat := [0,1,2,3]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,6,14)]
theorem s3_B : baseOK s3_T s3_R s3_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s3_slice : SliceN true s3_R s3_T (0x0000000000005555,4,[1,2,3]) := mkSlice (w := 0) s3_B s1_B s1_L rfl
theorem s3_L : LowN true s3_R s3_T 5 := lowProjected (k := 4) s3_B s3_slice (by decide)
def s4_T : Nat := 0x3e3e3e3e3e3e3e3e
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
theorem s4_B : baseOK s4_T s4_R s4_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s4_slice : SliceN true s4_R s4_T (0x0000000000000055,3,[1,2]) := mkSlice (w := 0) s4_B s0_B s0_L rfl
theorem s4_L : LowN true s4_R s4_T 4 := lowProjected (k := 3) s4_B s4_slice (by decide)
def s5_T : Nat := 0x03ee03ee03ee03ee
def s5_R : List Nat := [0,1,2,3]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,0,8)]
theorem s5_B : baseOK s5_T s5_R s5_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s5_slice : SliceN true s5_R s5_T (0x0000000000000f0f,4,[0,1,3]) := mkSlice (w := 0) s5_B s4_B s4_L rfl
theorem s5_L : LowN true s5_R s5_T 5 := lowProjected (k := 4) s5_B s5_slice (by decide)
def s6_T : Nat := 0xacacacacacacacac
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
theorem s6_B : baseOK s6_T s6_R s6_E = true := rfl
def s6_Z : List SliceD := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s6_Y : ∀ q ∈ s6_Z, SliceN true s6_R s6_T q := by
  intro q h; cases h
def s6_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s6_t : Tabs := (0,5,s6_C.map (mkCut true s6_Z),(RN (RN (RN (RL (2,0)) (RL (5,1))) (RL (2,6))) (RN (RL (2,1)) (RL (3,0)))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s6_W : TabsP true s6_R s6_T s6_t := ⟨cutsGoodT s6_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s6_D1 : BTree StP := BL []
theorem s6_I1 : LevelNT true s6_T 1 s6_D1 := levelEmpty
noncomputable def s6_G2x0 : List StP := [([w45,w53,w67],[1,3,5,2,4])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s6_G2x0_ok : K true s6_T s6_t 1 s6_D1 s6_G2x0 = true := rfl
noncomputable def s6_D2 : BTree StP := (BL s6_G2x0)
theorem s6_I2 : LevelNT true s6_T 2 s6_D2 := (LL s6_B s6_W s6_I1 s6_G2x0_ok)
theorem s6_L : LowN true s6_R s6_T 3 := lowSearchT s6_B s6_I2 0 rfl
def s7_T : Nat := 0x2e2e2e2e2e2e2e2e
def s7_R : List Nat := [0,1,2]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
theorem s7_B : baseOK s7_T s7_R s7_E = true := rfl
def s7_Z : List SliceD := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s7_Y : ∀ q ∈ s7_Z, SliceN true s7_R s7_T q := by
  intro q h; cases h
def s7_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s7_t : Tabs := (0,6,s7_C.map (mkCut true s7_Z),(RN (RN (RN (RL (1,0)) (RL (2,6))) (RL (1,7))) (RN (RN (RL (1,4)) (RL (5,6))) (RL (2,0)))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s7_W : TabsP true s7_R s7_T s7_t := ⟨cutsGoodT s7_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s7_D1 : BTree StP := BL []
theorem s7_I1 : LevelNT true s7_T 1 s7_D1 := levelEmpty
noncomputable def s7_G2x0 : List StP := [([w45,w53,w67],[1,4,5,6,2,3])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s7_G2x0_ok : K true s7_T s7_t 1 s7_D1 s7_G2x0 = true := rfl
noncomputable def s7_D2 : BTree StP := (BL s7_G2x0)
theorem s7_I2 : LevelNT true s7_T 2 s7_D2 := (LL s7_B s7_W s7_I1 s7_G2x0_ok)
theorem s7_L : LowN true s7_R s7_T 3 := lowSearchT s7_B s7_I2 0 rfl
def s8_T : Nat := 0x88b088b088b088b0
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,0,4),(3,3,11)]
theorem s8_B : baseOK s8_T s8_R s8_E = true := rfl
def s8_Z : List SliceD := [(0x000000000000aaaa,3,[1,2,3]),(0x000000000000f0f0,3,[3,1,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s8_Y : ∀ q ∈ s8_Z, SliceN true s8_R s8_T q := by
  unfold s8_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 1) s8_B s6_B s6_L rfl,phaseSlice (w := 4) (flip := true) s7_B s7_L rfl,by simp⟩
def s8_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RL (0,[])) (RL (1,[])))
def s8_t : Tabs := (2,14,s8_C.map (mkCut true s8_Z),(RN (RN (RN (RN (RL (4,0)) (RL (5,0))) (RN (RL (7,3)) (RL (11,9)))) (RN (RN (RL (4,6)) (RL (11,1))) (RL (11,8)))) (RN (RN (RN (RL (11,3)) (RL (7,1))) (RN (RL (7,6)) (RL (11,10)))) (RN (RN (RL (4,12)) (RL (11,2))) (RL (4,8))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s8_W : TabsP true s8_R s8_T s8_t := ⟨cutsGoodT s8_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s8_D2 : BTree StP := BL []
theorem s8_I2 : LevelNT true s8_T 2 s8_D2 := levelEmpty
noncomputable def s8_G3x0 : List StP := [([w37,w53,w67,w87],[1,4,2,5,7]),([0x00f000f000f000f0,w45,w53,w87],[3,6,1,2,9,10,8,7,12,11])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s8_G3x0_ok : K true s8_T s8_t 2 s8_D2 s8_G3x0 = true := rfl
noncomputable def s8_D3 : BTree StP := (BL s8_G3x0)
theorem s8_I3 : LevelNT true s8_T 3 s8_D3 := (LL s8_B s8_W s8_I2 s8_G3x0_ok)
noncomputable def s8_G4x0 : List StP := [([w45,w53,w67,w87],[3,13,6,1,4,2,14,5,15,16,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s8_G4x0_ok : K true s8_T s8_t 3 s8_D3 s8_G4x0 = true := rfl
noncomputable def s8_D4 : BTree StP := (BL s8_G4x0)
theorem s8_I4 : LevelNT true s8_T 4 s8_D4 := (LL s8_B s8_W s8_I3 s8_G4x0_ok)
theorem s8_L : LowN true s8_R s8_T 5 := lowSearchT s8_B s8_I4 0 rfl
def s9_T : Nat := 0x08fa08fa08fa08fa
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,1,9)]
theorem s9_B : baseOK s9_T s9_R s9_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s9_slice : SliceN true s9_R s9_T (0x000000000000cccc,3,[0,2,3]) := mkSlice (w := 2) s9_B s7_B s7_L rfl
theorem s9_L : LowN true s9_R s9_T 4 := lowProjected (k := 3) s9_B s9_slice (by decide)
def s10_T : Nat := 0x1a1a1a1a1a1a1a1a
def s10_R : List Nat := [0,1,2]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
theorem s10_B : baseOK s10_T s10_R s10_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s10_slice : SliceN true s10_R s10_T (0x0000000000000033,3,[0,2]) := mkSlice (w := 0) s10_B s0_B s0_L rfl
theorem s10_L : LowN true s10_R s10_T 4 := lowProjected (k := 3) s10_B s10_slice (by decide)
def s11_T : Nat := 0x0aea0aea0aea0aea
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,5,13)]
theorem s11_B : baseOK s11_T s11_R s11_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s11_slice : SliceN true s11_R s11_T (0x000000000000cccc,3,[0,2,3]) := mkSlice (w := 2) s11_B s7_B s7_L rfl
theorem s11_L : LowN true s11_R s11_T 4 := lowProjected (k := 3) s11_B s11_slice (by decide)
def s12_T : Nat := 0x03cfeece03cfeece
def s12_R : List Nat := [0,1,2,3,4]
def s12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,5,13),(4,0,16)]
theorem s12_B : baseOK s12_T s12_R s12_E = true := rfl
def s12_Z : List SliceD := [(0x0000000055555555,5,[1,2,4,3]),(0x000000000f0f0f0f,5,[0,1,4,3]),(0x00000000ff00ff00,5,[0,1,2,4]),(0x00000000aaaaaaaa,5,[4,3,2,1]),(0x00000000a0a0a0a0,3,[1,3,4]),(0x0000000033333333,4,[0,3,4,2]),(0x000000000f000f00,4,[0,1,4]),(0x0000000033003300,3,[0,4,2]),(0x00000000aaaa0000,3,[3,2,1]),(0x0000000055550000,3,[3,2,1]),(0x0000000005050505,4,[1,4,3]),(0x0000000055005500,4,[1,2,4]),(0x00000000f0f0f0f0,4,[1,0,3,4])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s12_Y : ∀ q ∈ s12_Z, SliceN true s12_R s12_T q := by
  unfold s12_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 0) s12_B s2_B s2_L rfl,mkSlice (w := 0) s12_B s3_B s3_L rfl,mkSlice (w := 8) s12_B s5_B s5_L rfl,phaseSlice (w := 1) (flip := true) s8_B s8_L rfl,mkSlice (w := 5) s12_B s7_B s7_L rfl,mkSlice (w := 0) s12_B s9_B s9_L rfl,mkSlice (w := 8) s12_B s4_B s4_L rfl,mkSlice (w := 8) s12_B s7_B s7_L rfl,phaseSlice (w := 17) (flip := true) s6_B s6_L rfl,phaseSlice (w := 16) (flip := true) s6_B s6_L rfl,mkSlice (w := 0) s12_B s1_B s1_L rfl,mkSlice (w := 8) s12_B s10_B s10_L rfl,mkSlice (w := 4) s12_B s11_B s11_L rfl,by simp⟩
def s12_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RN (RL (0,[])) (RL (12,[]))) (RL (9,[]))) (RN (RL (5,[])) (RL (1,[(2,0,2)])))) (RN (RN (RN (RL (3,[(1,2,3)])) (RL (3,[(3,0,1)]))) (RL (11,[(1,0,1)]))) (RN (RL (2,[(1,0,1)])) (RL (1,[]))))) (RN (RN (RN (RN (RL (0,[(1,0,1)])) (RL (2,[]))) (RL (10,[]))) (RN (RL (1,[(2,0,2),(1,4,1)])) (RL (2,[(2,0,3)])))) (RN (RN (RN (RL (1,[(2,0,1)])) (RL (11,[(3,1,2)]))) (RL (1,[(1,0,2)]))) (RN (RL (8,[])) (RL (1,[(2,1,3)])))))) (RN (RN (RN (RN (RN (RL (1,[(1,0,1)])) (RL (6,[]))) (RL (3,[(0,0,1)]))) (RN (RL (6,[(1,0,1)])) (RL (2,[(1,0,3)])))) (RN (RN (RN (RL (4,[])) (RL (10,[(0,1,2)]))) (RL (2,[(2,0,1)]))) (RN (RL (7,[])) (RL (2,[(1,1,2)]))))) (RN (RN (RN (RN (RL (2,[(1,0,1),(1,1,2)])) (RL (2,[(3,1,2)]))) (RL (11,[]))) (RN (RL (3,[(2,2,3)])) (RL (10,[(0,0,2)])))) (RN (RN (RL (0,[(3,0,1)])) (RL (6,[(1,0,2)]))) (RN (RL (3,[])) (RL (1,[(0,1,3)])))))))
def s12_t : Tabs := (39,81,s12_C.map (mkCut true s12_Z),(RN (RN (RN (RN (RN (RN (RN (RL (1,0)) (RL (18,21))) (RL (2,12))) (RN (RN (RL (13,29)) (RL (25,27))) (RL (22,26)))) (RN (RN (RN (RL (6,5)) (RL (13,20))) (RL (1,20))) (RN (RL (18,20)) (RL (7,26))))) (RN (RN (RN (RN (RL (10,26)) (RL (9,29))) (RL (14,30))) (RN (RL (2,8)) (RL (6,26)))) (RN (RN (RN (RL (16,20)) (RL (23,20))) (RL (10,30))) (RN (RL (14,26)) (RL (15,26)))))) (RN (RN (RN (RN (RN (RL (13,5)) (RL (6,8))) (RL (10,12))) (RN (RL (22,20)) (RL (1,26)))) (RN (RN (RN (RL (9,0)) (RL (18,8))) (RL (10,0))) (RN (RL (7,5)) (RL (13,26))))) (RN (RN (RN (RN (RL (2,4)) (RL (10,5))) (RL (1,8))) (RN (RL (2,5)) (RL (19,26)))) (RN (RN (RN (RL (16,28)) (RL (24,8))) (RL (2,20))) (RN (RL (6,20)) (RL (16,26))))))) (RN (RN (RN (RN (RN (RN (RL (1,5)) (RL (22,30))) (RL (9,5))) (RN (RL (2,26)) (RL (1,21)))) (RN (RN (RN (RL (11,26)) (RL (17,29))) (RL (9,26))) (RN (RL (10,8)) (RL (9,28))))) (RN (RN (RN (RN (RL (18,26)) (RL (10,4))) (RL (25,26))) (RN (RL (13,28)) (RL (13,27)))) (RN (RN (RN (RL (13,12)) (RL (23,21))) (RL (18,0))) (RN (RL (3,26)) (RL (16,8)))))) (RN (RN (RN (RN (RN (RL (2,0)) (RL (6,21))) (RL (13,21))) (RN (RL (24,26)) (RL (1,28)))) (RN (RN (RN (RL (13,8)) (RL (22,21))) (RL (11,27))) (RN (RL (9,8)) (RL (14,12))))) (RN (RN (RN (RN (RL (16,0)) (RL (11,30))) (RL (6,4))) (RN (RL (9,27)) (RL (7,20)))) (RN (RN (RN (RL (24,28)) (RL (24,20))) (RL (3,5))) (RN (RL (16,4)) (RL (17,26)))))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s12_W : TabsP true s12_R s12_T s12_t := ⟨cutsGoodT s12_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s12_D2 : BTree StP := BL []
theorem s12_I2 : LevelNT true s12_T 2 s12_D2 := levelEmpty
noncomputable def s12_G3x0 : List StP := [([w22,w50,w64,w90],[2,64,1,3,42,12,59,11,8]),([w50,w53,w67,w92],[4,2,6,1,51,34,18,7,9,45]),([w53,w79,w87,w94],[2,7,30,1,4,43,23,52,5,18])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s12_G3x0_ok : K true s12_T s12_t 2 s12_D2 s12_G3x0 = true := rfl
noncomputable def s12_D3 : BTree StP := (BL s12_G3x0)
theorem s12_I3 : LevelNT true s12_T 3 s12_D3 := (LL s12_B s12_W s12_I2 s12_G3x0_ok)
noncomputable def s12_G4x0 : List StP := [([w16,w53,w75,w82,w90],[5,1,3,14,17,23,33,7,4,15,18,2,50]),([w0,w53,w75,w82,w90],[1,8,5,14,7,23,3,10,33,4,15]),([0x3030333030303330,w45,w53,w87,w90],[1,34,6,69,5,28,7,38,4])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s12_G4x0_ok : K true s12_T s12_t 3 s12_D3 s12_G4x0 = true := rfl
noncomputable def s12_G4x1 : List StP := [([w26,w53,w67,w83,w94],[2,30,22,1,16,4,21,39,11,7,9,12,18]),([w6,w45,w53,w78,w90],[1,6,2,7,25,15,8,87]),([w38,w50,w53,w67,w90],[1,4,5,2,6,3,9,12,10,7,24,29])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s12_G4x1_ok : K true s12_T s12_t 3 s12_D3 s12_G4x1 = true := rfl
noncomputable def s12_G4x2 : List StP := [([w53,w82,w83,w87,w94],[7,2,1,16,4,10,59,33,70,23,12,30,5,39,11]),([w5,w53,w82,w87,w94],[1,7,2,35,28,58,3,4,23,30,52,12,0]),([w5,w48,w53,w67,w94],[10,1,3,2,30,4,11,51,57,18,7,9,12]),([w49,w53,w54,w67,w90],[2,5,8,9,13,6,3,11,4,109]),([w45,w53,w79,w87,w90],[1,7,13,8,26,2,23,39,11,47,34,15,62,18,0]),([w23,w45,w50,w53,w90],[1,4,5,13,8,2,34,7,39,11,9,10,21,43])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s12_G4x2_ok : K true s12_T s12_t 3 s12_D3 s12_G4x2 = true := rfl
noncomputable def s12_G4x3 : List StP := [([0x3030202030302020,w29,w53,w87,w90],[22,3,5,12,2,15,20,1,11,4,21,18,86])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s12_G4x3_ok : K true s12_T s12_t 3 s12_D3 s12_G4x3 = true := rfl
noncomputable def s12_G4x4 : List StP := [([w2,w53,w82,w87,w90],[6,3,2,23,25,1,12,5,20,15,32,8]),([w2,w22,w53,w87,w90],[3,6,1,8,2,20,12,5,23,32,46,92]),([0x00eeeeee00eeeeee,w53,w67,w87,w90],[1,9,20,8,2,3,12,11,5,15,32,36]),([w28,w53,w67,w87,w92],[2,3,4,1,22,19,41,8,7,21,9,15,45,18,0]),([w29,w53,w82,w87,w90],[22,3,1,5,2,23,12,11,4,7,33,15,41,18]),([0x33ff22aa33ff22aa,w53,w67,w87,w90],[1,4,22,2,3,5,9,12,11,7,21,15,18]),([w29,w53,w67,w83,w87],[2,1,4,16,22,5,9,12,39,11,7,21,43,18]),([w46,w53,w67,w88,w90],[1,4,5,2,3,13,9,12,11,10,7,21,24,18])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s12_G4x4_ok : K true s12_T s12_t 3 s12_D3 s12_G4x4 = true := rfl
noncomputable def s12_G4x5 : List StP := [([w22,w29,w53,w87,w90],[22,3,5,1,2,12,7,15,20,11,4,21,18]),([0x0303020203030202,w29,w53,w87,w90],[5,6,3,22,2,1,15,41,23,93]),([w5,w29,w53,w67,w87],[2,1,4,28,26,58,5,3,9,12,7,53,52])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s12_G4x5_ok : K true s12_T s12_t 3 s12_D3 s12_G4x5 = true := rfl
noncomputable def s12_G4x6 : List StP := [([w0,w53,w81,w87,w90],[4,2,1,8,29,9,12,39,11,22,7,21,43,34,15])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s12_G4x6_ok : K true s12_T s12_t 3 s12_D3 s12_G4x6 = true := rfl
noncomputable def s12_G4x7 : List StP := [([w22,w28,w64,w87,w90],[2,1,3,13,42,15,20,64,17,11,46,51,92,0]),([w53,w82,w87,w90,w92],[3,7,2,25,6,1,4,15,22,41,12,11,5]),([w16,w50,w53,w67,w90],[5,2,6,3,1,4,9,12,7,8,29,0]),([w0,w50,w53,w67,w90],[4,2,6,3,1,8,9,12,10,7,31,29]),([w45,w50,w53,w82,w90],[1,5,3,7,2,11,23,12,10,33,18,4,54,50,112]),([w45,w82,w87,w89,w90],[1,7,5,2,20,3,11,23,10,33,18,54]),([w45,w50,w53,w67,w90],[1,4,5,2,6,3,9,12,10,7,24,29]),([w45,w50,w53,w77,w90],[1,4,5,28,34,2,9,10,67,6,53,7,24,50])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s12_G4x7_ok : K true s12_T s12_t 3 s12_D3 s12_G4x7 = true := rfl
noncomputable def s12_G4x8 : List StP := [([w50,w53,w64,w67,w90],[6,2,5,8,3,1,9,11,4,12,29,0]),([w2,w28,w53,w67,w87],[2,3,1,9,8,46,22,12,11,19,32,62,75,15]),([0x3333aaaa3333aaaa,w53,w67,w87,w90],[1,4,5,2,3,22,9,12,11,7,21,15,18]),([w50,w53,w67,w90,w94],[4,2,6,3,1,11,7,56,42,9,61,41,12,5]),([0xccccaaaaccccaaaa,w53,w67,w87,w90],[1,4,10,2,3,9,12,11,5,7,21,42,15,61,30]),([w53,w54,w82,w87,w90],[6,5,8,1,2,7,23,71,12,11,15,92]),([w22,w45,w50,w53,w90],[1,6,3,5,2,4,12,7,32,10,24,0]),([w46,w50,w53,w67,w90],[1,4,5,2,6,3,9,12,10,7,24,29])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s12_G4x8_ok : K true s12_T s12_t 3 s12_D3 s12_G4x8 = true := rfl
noncomputable def s12_D4 : BTree StP := (BN (BN (BN (BN (BL s12_G4x0) (BN (BL s12_G4x1) (BL s12_G4x2))) (BL s12_G4x3)) (BN (BL s12_G4x4) (BL s12_G4x5))) (BN (BN (BL s12_G4x6) (BL s12_G4x7)) (BL s12_G4x8)))
theorem s12_I4 : LevelNT true s12_T 4 s12_D4 := (LN (LN (LN (LN (LL s12_B s12_W s12_I3 s12_G4x0_ok) (LN (LL s12_B s12_W s12_I3 s12_G4x1_ok) (LL s12_B s12_W s12_I3 s12_G4x2_ok))) (LL s12_B s12_W s12_I3 s12_G4x3_ok)) (LN (LL s12_B s12_W s12_I3 s12_G4x4_ok) (LL s12_B s12_W s12_I3 s12_G4x5_ok))) (LN (LN (LL s12_B s12_W s12_I3 s12_G4x6_ok) (LL s12_B s12_W s12_I3 s12_G4x7_ok)) (LL s12_B s12_W s12_I3 s12_G4x8_ok)))
noncomputable def s12_G5x0 : List StP := [([w53,w64,w82,w87,w90],[3,17,8,1,13,23,14,6,2,5,16,65,7,38,87,85,84,83,0]),([w22,w53,w64,w87,w90],[17,6,3,14,5,8,13,2,38,23,1,4,91,90,93,0]),([w16,w53,w82,w87,w90],[17,6,2,3,5,13,1,7,25,8,23,14,4,102,88,86,0]),([w53,w82,w87,w90,w94],[3,7,6,2,22,1,16,10,14,35,25,4,5,87,104,84,0]),([w22,w53,w87,w90,w94],[4,20,6,2,3,22,1,10,7,16,14,5,105,93,86,106,0]),([w48,w53,w67,w87,w90,w94],[2,22,1,10,3,4,26,6,7,21,9,15,12,11,5,87,104,0]),([w26,w53,w67,w87,w90,w94],[2,10,1,16,22,28,4,6,26,3,7,43,9,12,5,0]),([w0,w53,w82,w87,w90],[8,5,6,1,48,2,3,13,25,14,10,4,102,106,86,0]),([w45,w53,w75,w82,w90],[1,5,8,7,6,3,14,35,25,13,2,4,15,87,113,111,0]),([w45,w53,w75,w82,w87,w90],[1,5,8,14,7,35,23,10,4,16,3,34,2,111]),([w6,w45,w53,w82,w90],[44,8,1,6,3,48,74,25,2,43,102,87,95,0]),([w45,w53,w67,w75,w90],[17,3,27,1,13,6,5,2,19,8,60,109,87]),([w45,w53,w82,w87,w90],[1,6,5,8,3,13,7,2,14,48,44,16,35,25,4,114,86,84,110]),([w45,w53,w76,w87,w90],[44,8,1,4,2,49,3,13,19,102,87,90])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s12_G5x0_ok : K true s12_T s12_t 4 s12_D4 s12_G5x0 = true := rfl
noncomputable def s12_G5x1 : List StP := [([w28,w45,w50,w53,w67,w90],[1,2,6,3,13,4,5,19,8,9,10,7,24,116,0]),([w53,w67,w83,w87,0xffaaaaaaffaaaaaa,w90],[2,4,20,16,1,8,3,7,12,55,10,11,36,82,99])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s12_G5x1_ok : K true s12_T s12_t 4 s12_D4 s12_G5x1 = true := rfl
noncomputable def s12_G5x2 : List StP := [([w53,w67,w83,w87,w90,w94],[2,4,20,16,1,3,7,12,6,10,73,11,8,108,98]),([w5,w45,w53,w82,w87,w90],[1,7,2,28,35,8,6,3,5,23,12,4,47,15,32,18,114,0]),([w5,w45,w48,w53,w67,w90],[1,2,3,8,6,4,11,21,5,55,9,12,26,49,18,7,31,32,113,0]),([w26,w45,w53,w67,w83,w90],[1,2,16,4,3,6,8,11,21,36,9,55,7,63,31,18,90,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s12_G5x2_ok : K true s12_T s12_t 4 s12_D4 s12_G5x2 = true := rfl
noncomputable def s12_G5x3 : List StP := [([w45,w53,w78,w82,w87,w90],[1,3,6,7,25,2,8,12,4,13,87,84,0]),([w4,w45,w53,w82,w87,w90],[1,6,3,25,14,7,8,13,2,20,15,87]),([w28,w38,w53,w67,w87,w90],[2,3,13,1,4,5,19,8,9,11,10,7,21,24,15,18,97,101,0]),([w30,w45,w53,w67,w87,w90],[1,13,6,3,5,17,14,4,87,110]),([w45,w53,w59,w67,w87,w90],[1,5,2,3,6,17,20,38,114,97,82,110])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s12_G5x3_ok : K true s12_T s12_t 4 s12_D4 s12_G5x3 = true := rfl
noncomputable def s12_G5x4 : List StP := [([w53,w64,w67,w83,w87,w90],[2,16,38,9,1,8,3,4,11,6,5,36,99,0]),([w53,w67,w83,w87,w94],[40,20,2,3,22,1,10,16,14,30,5,105,99,98,108,0]),([w5,w53,w67,w87,w94],[40,22,2,1,10,30,3,57,14,105,98,0]),([w45,w53,w82,w83,w87,w90],[1,7,2,16,8,3,23,11,4,33,47,6,5,36,86,84,90,0]),([w45,w53,w67,w78,w87,w90],[1,4,2,6,3,19,8,12,13,87,82])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s12_G5x4_ok : K true s12_T s12_t 4 s12_D4 s12_G5x4 = true := rfl
noncomputable def s12_G5x5 : List StP := [([w2,w53,w67,w87,w90],[9,2,3,6,20,1,8,14,16,5,79,98,82,87,0]),([w29,w53,w67,w87,w90],[2,6,3,5,22,1,4,14,16,40,26,98,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s12_G5x5_ok : K true s12_T s12_t 4 s12_D4 s12_G5x5 = true := rfl
noncomputable def s12_G5x6 : List StP := [([w45,w53,w67,w70,w87,w90],[1,4,2,3,66,19,13,9,10,5,15,17,97,82]),([w45,w53,w81,w87,w90],[4,8,6,13,3,29,1,2,26,25,16,14,87,90,0]),([w45,w53,w68,w87,w90],[48,2,3,6,1,20,45,8,14,16,72,98,90]),([w45,w53,0xf0f0fff0f0f0fff0,w87,w90],[27,2,1,8,6,34,4,45,19,120,87,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s12_G5x6_ok : K true s12_T s12_t 4 s12_D4 s12_G5x6 = true := rfl
noncomputable def s12_G5x7 : List StP := [([w53,w67,w87,w90,w92],[4,2,3,6,1,14,40,22,26,16,5,98,100,97,101,0]),([w25,w45,w53,w67,w87,w90],[1,2,16,4,5,3,20,17,9,11,10,7,21,24,18,97,82,0]),([w28,w45,w53,w67,w88,w90],[1,2,13,4,5,3,63,36,9,11,10,7,21,24,18,101,0]),([w28,w45,w53,w67,w83,w87],[1,2,16,4,8,5,3,31,36,9,10,11,7,24,21,18,99,116]),([w45,w53,w67,w87,w89,w90],[1,5,2,3,6,16,8,20,38,10,4,97,82,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s12_G5x7_ok : K true s12_T s12_t 4 s12_D4 s12_G5x7 = true := rfl
noncomputable def s12_G5x8 : List StP := [([w28,w53,w64,w67,w87,w90],[2,3,1,13,6,9,5,76,17,4,42,11,97,82,94,0]),([w51,w53,w67,w87,w90,w94],[2,3,6,4,1,22,19,10,7,56,9,41,12,11,8,87,104,0]),([w28,w53,w67,w87,w90,w94],[2,3,4,13,1,10,19,22,7,21,42,9,15,12,30,11,5,107,0]),([w28,w45,w53,w82,w87,w90],[1,3,2,13,7,5,25,17,23,11,10,4,33,54,15,18,86,84,111,0]),([w33,w45,w53,w67,w87,w90],[1,4,2,3,19,13,5,6,17,9,11,10,21,15,18,97,82,0]),([w28,w45,w53,w67,w87,w90],[1,2,3,13,4,5,19,17,9,11,10,7,21,24,15,18,97,82,116,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s12_G5x8_ok : K true s12_T s12_t 4 s12_D4 s12_G5x8 = true := rfl
noncomputable def s12_G5x9 : List StP := [([w45,w53,w67,w84,w90],[27,2,3,6,1,20,8,17,14,16,98,90]),([w45,w50,w53,w67,w90],[1,6,3,4,13,5,27,2,8,14,44,26,19,37,0]),([w45,w53,w56,w67,w87,w90],[1,5,2,6,8,26,28,12,10,4,35,21,3,49,29,96,114,110,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s12_G5x9_ok : K true s12_T s12_t 4 s12_D4 s12_G5x9 = true := rfl
noncomputable def s12_G5x10 : List StP := [([w45,w53,w67,w86,w90],[27,3,17,1,13,6,37,2,60,19,119,87])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s12_G5x10_ok : K true s12_T s12_t 4 s12_D4 s12_G5x10 = true := rfl
noncomputable def s12_G5x11 : List StP := [([w53,w54,w67,w87,w90],[2,3,8,37,6,1,9,16,14,100,98,101,0]),([w45,w53,w67,w83,w87,w95],[1,2,16,31,20,8,3,68,10,5,11,4,18,17,36,99]),([w28,w46,w53,w67,w87,w90],[2,3,1,13,4,5,77,22,9,12,11,10,7,21,24,15,18,82,0]),([w45,w50,w53,w67,w87,w90],[1,4,5,2,8,28,26,9,12,10,3,7,80,15,29,114,110]),([w5,w28,w45,w53,w67,w87],[1,2,4,18,28,26,8,17,45,5,3,31,32,9,12,7,53,118,116])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s12_G5x11_ok : K true s12_T s12_t 4 s12_D4 s12_G5x11 = true := rfl
noncomputable def s12_G5x12 : List StP := [([w16,w28,w53,w67,w87,w90],[2,3,1,13,5,4,9,11,19,17,7,21,46,15,18,97,82,103,0]),([w0,w51,w53,w67,w87,w90],[2,3,6,4,1,8,9,12,22,19,5,7,31,32,106,0]),([w0,w28,w53,w67,w87,w90],[2,3,13,4,1,5,9,11,10,19,8,7,21,46,15,18,108,0]),([w45,w53,w82,w87,w90,w95],[1,6,3,2,13,25,5,65,10,20,47,7,15,17,86,84]),([w22,w45,w53,w87,w90,w95],[1,3,6,2,13,20,5,25,38,10,4,17,93,89,90]),([w22,w28,w45,w53,w87,w90],[1,3,2,13,4,5,7,15,20,17,11,10,21,24,18,93,89,117,0]),([w45,w53,w67,w85,w87,w90],[1,4,5,2,16,20,8,9,39,11,10,7,6,97,82])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s12_G5x12_ok : K true s12_T s12_t 4 s12_D4 s12_G5x12 = true := rfl
noncomputable def s12_D5 : BTree StP := (BN (BN (BN (BN (BN (BN (BL s12_G5x0) (BL [])) (BL s12_G5x1)) (BN (BN (BL s12_G5x2) (BL s12_G5x3)) (BL s12_G5x4))) (BL [])) (BL s12_G5x5)) (BN (BN (BL s12_G5x6) (BN (BL s12_G5x7) (BN (BL s12_G5x8) (BL s12_G5x9)))) (BN (BL s12_G5x10) (BN (BL s12_G5x11) (BL s12_G5x12)))))
theorem s12_I5 : LevelNT true s12_T 5 s12_D5 := (LN (LN (LN (LN (LN (LN (LL s12_B s12_W s12_I4 s12_G5x0_ok) levelEmpty) (LL s12_B s12_W s12_I4 s12_G5x1_ok)) (LN (LN (LL s12_B s12_W s12_I4 s12_G5x2_ok) (LL s12_B s12_W s12_I4 s12_G5x3_ok)) (LL s12_B s12_W s12_I4 s12_G5x4_ok))) levelEmpty) (LL s12_B s12_W s12_I4 s12_G5x5_ok)) (LN (LN (LL s12_B s12_W s12_I4 s12_G5x6_ok) (LN (LL s12_B s12_W s12_I4 s12_G5x7_ok) (LN (LL s12_B s12_W s12_I4 s12_G5x8_ok) (LL s12_B s12_W s12_I4 s12_G5x9_ok)))) (LN (LL s12_B s12_W s12_I4 s12_G5x10_ok) (LN (LL s12_B s12_W s12_I4 s12_G5x11_ok) (LL s12_B s12_W s12_I4 s12_G5x12_ok)))))
noncomputable def s12_G6x0 : List StP := [([w53,w64,w67,w87,w90],[2,3,17,6,1,38,9,8,16,5,14,4,97,95,83,87,96,82,0]),([w16,w53,w67,w87,w90],[3,17,40,2,6,5,19,9,1,13,100,101,90,97,98,0]),([w53,w67,w87,w90,w94],[2,4,3,19,6,1,22,10,16,14,5,97,107,104,87,98,82,0]),([w0,w53,w67,w87,w90],[27,3,37,2,8,6,19,1,13,10,100,101,98,97,0]),([w45,w53,w82,w87,w90],[1,6,5,8,3,13,7,2,14,35,25,23,10,16,95,86,84,110,114,0]),([w45,w53,w67,w82,w87,w90],[8,6,14,40,5,1,3,19,2,87,115,100,98,0]),([w10,w45,w53,w67,w87,w90],[6,5,14,40,8,3,19,87,115,100,97,98,0]),([w22,w45,w53,w87,w90],[3,17,81,14,6,5,4,13,2,7,100,115,90,0]),([w45,w48,w53,w67,w87,w90],[2,44,17,1,27,3,4,13,14,6,19,8,101,90,110,97,114,98,113,0]),([w26,w45,w53,w67,w87,w90],[1,2,5,16,4,17,6,27,3,14,19,66,8,95,101,110,114,98,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s12_G6x0_ok : K true s12_T s12_t 5 s12_D5 s12_G6x0 = true := rfl
noncomputable def s12_G6x1 : List StP := [([w45,w53,w67,w83,w87,w90],[27,2,20,1,16,8,3,6,101,115,90,98,97,0]),([w5,w45,w53,w67,w87,w90],[27,1,2,8,28,26,6,3,49,98,115,90,96,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s12_G6x1_ok : K true s12_T s12_t 5 s12_D5 s12_G6x1 = true := rfl
noncomputable def s12_G6x2 : List StP := [([w45,w51,w53,w67,w87,w90],[1,13,4,8,2,6,3,17,27,14,19,5,31,95,82,97,110,114,98,0]),([w45,w53,w67,w87,w90,w95],[2,3,1,6,19,5,20,14,16,10,31,4,37,17,96,98,97,82,90,110,114,116,0]),([w1,w45,w53,w67,w87,w90],[2,3,78,1,20,8,17,4,5,14,6,24,95,98,110,82,97,114,116,0]),([w28,w45,w53,w67,w87,w90],[1,2,3,6,16,4,5,27,14,44,26,37,24,98,90,97,116,110,114,82,0]),([w45,w53,w67,w87,w90,w97],[4,6,14,37,3,17,1,19,2,87,115,100,90,0]),([w12,w45,w53,w67,w87,w90],[20,6,14,4,3,37,17,13,87,115,100,97,90,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s12_G6x2_ok : K true s12_T s12_t 5 s12_D5 s12_G6x2 = true := rfl
noncomputable def s12_D6 : BTree StP := (BN (BN (BN (BN (BN (BN (BL s12_G6x0) (BL [])) (BL [])) (BL s12_G6x1)) (BL [])) (BL [])) (BL s12_G6x2))
theorem s12_I6 : LevelNT true s12_T 6 s12_D6 := (LN (LN (LN (LN (LN (LN (LL s12_B s12_W s12_I5 s12_G6x0_ok) levelEmpty) levelEmpty) (LL s12_B s12_W s12_I5 s12_G6x1_ok)) levelEmpty) levelEmpty) (LL s12_B s12_W s12_I5 s12_G6x2_ok))
noncomputable def s12_G7x0 : List StP := [([w45,w53,w67,w87,w90],[1,4,13,6,3,5,17,27,2,14,19,16,8,115,82,97,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s12_G7x0_ok : K true s12_T s12_t 6 s12_D6 s12_G7x0 = true := rfl
noncomputable def s12_D7 : BTree StP := (BL s12_G7x0)
theorem s12_I7 : LevelNT true s12_T 7 s12_D7 := (LL s12_B s12_W s12_I6 s12_G7x0_ok)
theorem s12_L : LowN true s12_R s12_T 8 := lowSearchT s12_B s12_I7 0 rfl
def s13_T : Nat := 0x2aea2aea2aea2aea
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,6,14)]
theorem s13_B : baseOK s13_T s13_R s13_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s13_slice : SliceN true s13_R s13_T (0x000000000000cccc,3,[0,2,3]) := mkSlice (w := 2) s13_B s7_B s7_L rfl
theorem s13_L : LowN true s13_R s13_T 4 := lowProjected (k := 3) s13_B s13_slice (by decide)
def s14_T : Nat := 0x08aafaaa08aafaaa
def s14_R : List Nat := [0,1,2,3,4]
def s14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,25,27),(2,8,12),(3,4,12),(4,9,25)]
theorem s14_B : baseOK s14_T s14_R s14_E = true := rfl
def s14_Z : List SliceD := [(0x0000000033333333,4,[0,2,3,4]),(0x00000000cccccccc,4,[0,2,3,4]),(0x00000000ff00ff00,4,[0,1,2,4])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s14_Y : ∀ q ∈ s14_Z, SliceN true s14_R s14_T q := by
  unfold s14_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 0) s14_B s11_B s11_L rfl,mkSlice (w := 2) s14_B s13_B s13_L rfl,mkSlice (w := 8) s14_B s9_B s9_L rfl,by simp⟩
def s14_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RL (0,[])) (RL (2,[]))) (RL (1,[])))
def s14_t : Tabs := (3,10,s14_C.map (mkCut true s14_Z),(RN (RN (RN (RN (RL (1,0)) (RL (27,25))) (RL (12,8))) (RN (RL (9,25)) (RL (17,16)))) (RN (RN (RN (RL (5,4)) (RL (27,31))) (RL (12,28))) (RN (RL (12,4)) (RL (17,25))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s14_W : TabsP true s14_R s14_T s14_t := ⟨cutsGoodT s14_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s14_D4 : BTree StP := BL []
theorem s14_I4 : LevelNT true s14_T 4 s14_D4 := levelEmpty
noncomputable def s14_G5x0 : List StP := [([w45,w53,w67,w87,w90],[1,9,5,4,6,10,8,3,2,7,12,13,11])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s14_G5x0_ok : K true s14_T s14_t 4 s14_D4 s14_G5x0 = true := rfl
noncomputable def s14_D5 : BTree StP := (BL s14_G5x0)
theorem s14_I5 : LevelNT true s14_T 5 s14_D5 := (LL s14_B s14_W s14_I4 s14_G5x0_ok)
theorem s14_L : LowN true s14_R s14_T 6 := lowSearchT s14_B s14_I5 0 rfl
def s15_T : Nat := 0x2eee2eee2eee2eee
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,10,14),(3,6,14)]
theorem s15_B : baseOK s15_T s15_R s15_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s15_slice : SliceN true s15_R s15_T (0x000000000000f0f0,3,[0,1,3]) := mkSlice (w := 4) s15_B s7_B s7_L rfl
theorem s15_L : LowN true s15_R s15_T 4 := lowProjected (k := 3) s15_B s15_slice (by decide)
def s16_T : Nat := 0x02ee02ee02ee02ee
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,9,13),(3,2,10)]
theorem s16_B : baseOK s16_T s16_R s16_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s16_slice : SliceN true s16_R s16_T (0x0000000000000f0f,3,[0,1,3]) := mkSlice (w := 0) s16_B s7_B s7_L rfl
theorem s16_L : LowN true s16_R s16_T 4 := lowProjected (k := 3) s16_B s16_slice (by decide)
def s17_T : Nat := 0x02ce02ce02ce02ce
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,2,10)]
theorem s17_B : baseOK s17_T s17_R s17_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s17_slice : SliceN true s17_R s17_T (0x0000000000000f0f,3,[0,1,3]) := mkSlice (w := 0) s17_B s7_B s7_L rfl
theorem s17_L : LowN true s17_R s17_T 4 := lowProjected (k := 3) s17_B s17_slice (by decide)
def s18_T : Nat := 0x02ceeece02ceeece
def s18_R : List Nat := [0,1,2,3,4]
def s18_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,5,13),(4,10,26)]
theorem s18_B : baseOK s18_T s18_R s18_E = true := rfl
def s18_Z : List SliceD := [(0x00000000aaaaaaaa,5,[4,3,2,1]),(0x000000000f0f0f0f,4,[0,1,3,4]),(0x00000000f0f0f0f0,4,[1,0,3,4]),(0x000000000f000f00,3,[0,1,4]),(0x00000000ff00ff00,4,[0,1,2,4]),(0x00000000ffff0000,4,[0,1,2,3])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s18_Y : ∀ q ∈ s18_Z, SliceN true s18_R s18_T q := by
  unfold s18_Z
  simp only [List.forall_mem_cons]
  exact ⟨phaseSlice (w := 1) (flip := true) s8_B s8_L rfl,mkSlice (w := 0) s18_B s15_B s15_L rfl,mkSlice (w := 4) s18_B s11_B s11_L rfl,mkSlice (w := 8) s18_B s7_B s7_L rfl,mkSlice (w := 8) s18_B s16_B s16_L rfl,mkSlice (w := 16) s18_B s17_B s17_L rfl,by simp⟩
def s18_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RL (0,[])) (RL (0,[(0,0,1)]))) (RL (2,[]))) (RN (RL (0,[(2,2,3)])) (RL (4,[])))) (RN (RN (RN (RL (0,[(1,2,3)])) (RL (0,[(3,0,1)]))) (RL (3,[]))) (RN (RL (1,[])) (RL (5,[])))))
def s18_t : Tabs := (10,49,s18_C.map (mkCut true s18_Z),(RN (RN (RN (RN (RN (RN (RL (1,0)) (RL (25,24))) (RN (RL (2,5)) (RL (18,20)))) (RN (RN (RL (2,26)) (RL (6,4))) (RL (10,0)))) (RN (RN (RN (RL (13,5)) (RL (2,16))) (RL (1,21))) (RN (RN (RL (25,29)) (RL (13,27))) (RL (2,12))))) (RN (RN (RN (RN (RL (10,26)) (RL (1,16))) (RL (1,8))) (RN (RN (RL (9,0)) (RL (10,4))) (RL (25,27)))) (RN (RN (RN (RL (13,29)) (RL (3,26))) (RL (7,5))) (RN (RN (RL (17,29)) (RL (17,0))) (RL (9,29)))))) (RN (RN (RN (RN (RN (RL (1,5)) (RL (25,26))) (RL (10,8))) (RN (RN (RL (6,5)) (RL (9,24))) (RL (18,16)))) (RN (RN (RN (RL (2,4)) (RL (3,5))) (RL (6,26))) (RN (RN (RL (2,8)) (RL (14,26))) (RL (9,27))))) (RN (RN (RN (RN (RL (2,0)) (RL (1,27))) (RL (17,16))) (RN (RN (RL (18,26)) (RL (13,21))) (RL (1,29)))) (RN (RN (RN (RL (13,8)) (RL (3,27))) (RL (9,8))) (RN (RN (RL (13,12)) (RL (17,21))) (RL (10,12))))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s18_W : TabsP true s18_R s18_T s18_t := ⟨cutsGoodT s18_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s18_D2 : BTree StP := BL []
theorem s18_I2 : LevelNT true s18_T 2 s18_D2 := levelEmpty
noncomputable def s18_G3x0 : List StP := [([w45,w53,w79,w87],[1,6,3,2,9,17,19,25])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s18_G3x0_ok : K true s18_T s18_t 2 s18_D2 s18_G3x0 = true := rfl
noncomputable def s18_D3 : BTree StP := (BL s18_G3x0)
theorem s18_I3 : LevelNT true s18_T 3 s18_D3 := (LL s18_B s18_W s18_I2 s18_G3x0_ok)
noncomputable def s18_G4x0 : List StP := [([0x2020202020202020,w16,w53,w87,w90],[7,5,3,8,2,15,34,1,11,4,14,9,51]),([0x0202020202020202,w16,w53,w87,w90],[3,12,5,7,2,1,15,21,17,52]),([w16,w53,w82,w87,w90],[3,5,1,7,2,17,8,11,4,6,29,15,21,9]),([w16,w22,w53,w87,w90],[3,5,7,1,2,8,34,11,6,15,4,14,9]),([w19,w53,w67,w87,w90],[1,4,3,2,5,7,10,8,11,6,14,15,9])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s18_G4x0_ok : K true s18_T s18_t 3 s18_D3 s18_G4x0 = true := rfl
noncomputable def s18_G4x1 : List StP := [([w16,w53,w67,w83,w87],[2,1,4,13,3,7,10,8,19,11,6,14,25,9]),([w5,w16,w53,w67,w87],[2,1,4,24,18,31,3,5,10,8,6,22,28]),([w45,w53,w82,w83,w87],[1,6,2,13,3,17,8,42,19,11,4,45,29,43,9]),([w5,w45,w53,w82,w87],[1,6,2,24,32,31,5,17,8,4,9,28,0]),([w5,w45,w48,w53,w67],[1,3,5,2,9,4,39,10,8,36,22,6]),([w26,w45,w53,w67,w83],[1,2,9,7,13,4,19,11,14,10,8,6])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s18_G4x1_ok : K true s18_T s18_t 3 s18_D3 s18_G4x1 = true := rfl
noncomputable def s18_G4x2 : List StP := [([w17,w53,w67,w87,w90],[1,4,3,2,5,7,10,8,11,6,14,15,9]),([w45,w50,w53,w67,w90],[1,4,3,2,12,5,10,8,35,6,30,46])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s18_G4x2_ok : K true s18_T s18_t 3 s18_D3 s18_G4x2 = true := rfl
noncomputable def s18_D4 : BTree StP := (BN (BN (BN (BN (BL s18_G4x0) (BL s18_G4x1)) (BL [])) (BL [])) (BL s18_G4x2))
theorem s18_I4 : LevelNT true s18_T 4 s18_D4 := (LN (LN (LN (LN (LL s18_B s18_W s18_I3 s18_G4x0_ok) (LL s18_B s18_W s18_I3 s18_G4x1_ok)) levelEmpty) levelEmpty) (LL s18_B s18_W s18_I3 s18_G4x2_ok))
noncomputable def s18_G5x0 : List StP := [([w16,w53,w67,w87,w90],[2,12,5,3,7,1,4,16,13,41,20,18,26,10,50,0]),([w45,w53,w82,w87,w90],[1,12,3,5,2,6,7,13,16,38,20,32,49,4,54,51,52,0]),([w22,w45,w53,w87,w90],[1,7,4,12,5,3,27,2,20,16,6,13,55,52,51,0]),([w45,w48,w53,w67,w87,w90],[1,3,2,7,5,4,10,8,11,18,12,6,14,15,50,54,53,0]),([w26,w45,w53,w67,w87,w90],[1,2,3,7,24,13,4,12,18,5,10,8,6,25,0]),([w45,w53,w67,w83,w87],[23,1,7,2,3,4,5,33,27,13,16,9,55,58,57,0]),([w45,w53,w67,w83,w87,w90],[1,4,2,27,33,13,8,6,12,3,44,5,57]),([w5,w45,w53,w67,w87],[23,1,7,3,2,18,16,9,5,40,22,55,57,59,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s18_G5x0_ok : K true s18_T s18_t 4 s18_D4 s18_G5x0 = true := rfl
noncomputable def s18_G5x1 : List StP := [([w45,w51,w53,w67,w87,w90],[1,2,5,12,4,7,10,8,47,26,3,6,37,21,50,54,53,0]),([w28,w45,w53,w67,w87,w90],[1,2,5,20,48,4,3,26,7,10,8,11,6,14,30,15,9,56,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s18_G5x1_ok : K true s18_T s18_t 4 s18_D4 s18_G5x1 = true := rfl
noncomputable def s18_D5 : BTree StP := (BN (BL s18_G5x0) (BL s18_G5x1))
theorem s18_I5 : LevelNT true s18_T 5 s18_D5 := (LN (LL s18_B s18_W s18_I4 s18_G5x0_ok) (LL s18_B s18_W s18_I4 s18_G5x1_ok))
noncomputable def s18_G6x0 : List StP := [([w45,w53,w67,w87,w90],[1,4,2,12,5,3,7,13,23,16,50,57,56,53,54,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s18_G6x0_ok : K true s18_T s18_t 5 s18_D5 s18_G6x0 = true := rfl
noncomputable def s18_D6 : BTree StP := (BL s18_G6x0)
theorem s18_I6 : LevelNT true s18_T 6 s18_D6 := (LL s18_B s18_W s18_I5 s18_G6x0_ok)
theorem s18_L : LowN true s18_R s18_T 7 := lowSearchT s18_B s18_I6 0 rfl
def s19_T : Nat := 0x8888b0008888b000
def s19_R : List Nat := [0,1,2,3,4]
def s19_E : List (Nat × Nat × Nat) := [(0,14,15),(1,12,14),(2,8,12),(3,4,12),(4,3,19)]
theorem s19_B : baseOK s19_T s19_R s19_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s19_slice : SliceN true s19_R s19_T (0x00000000f0f0f0f0,5,[0,1,3,4]) := mkSlice (w := 4) s19_B s8_B s8_L rfl
theorem s19_L : LowN true s19_R s19_T 6 := lowProjected (k := 5) s19_B s19_slice (by decide)
def s20_T : Nat := 0x2c2c2c2c2c2c2c2c
def s20_R : List Nat := [0,1,2]
def s20_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
theorem s20_B : baseOK s20_T s20_R s20_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s20_slice : SliceN true s20_R s20_T (0x00000000000000aa,3,[1,2]) := mkSlice (w := 1) s20_B s0_B s0_L rfl
theorem s20_L : LowN true s20_R s20_T 4 := lowProjected (k := 3) s20_B s20_slice (by decide)
def s21_T : Nat := 0x0efa0efa0efa0efa
def s21_R : List Nat := [0,1,2,3]
def s21_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
theorem s21_B : baseOK s21_T s21_R s21_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s21_slice : SliceN true s21_R s21_T (0x0000000000005555,4,[1,2,3]) := mkSlice (w := 0) s21_B s20_B s20_L rfl
theorem s21_L : LowN true s21_R s21_T 5 := lowProjected (k := 4) s21_B s21_slice (by decide)
def s22_T : Nat := 0x2cec2cec2cec2cec
def s22_R : List Nat := [0,1,2,3]
def s22_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,6,14)]
theorem s22_B : baseOK s22_T s22_R s22_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s22_slice : SliceN true s22_R s22_T (0x000000000000aaaa,4,[1,2,3]) := mkSlice (w := 1) s22_B s1_B s1_L rfl
theorem s22_L : LowN true s22_R s22_T 5 := lowProjected (k := 4) s22_B s22_slice (by decide)
def s23_T : Nat := 0x02cccecc02cccecc
def s23_R : List Nat := [0,1,2,3,4]
def s23_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,9,13),(3,1,9),(4,10,26)]
theorem s23_B : baseOK s23_T s23_R s23_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s23_slice : SliceN true s23_R s23_T (0x000000000f0f0f0f,5,[0,1,3,4]) := mkSlice (w := 0) s23_B s22_B s22_L rfl
theorem s23_L : LowN true s23_R s23_T 6 := lowProjected (k := 5) s23_B s23_slice (by decide)
def s24_T : Nat := 0x02cc02cc02cc02cc
def s24_R : List Nat := [0,1,2,3]
def s24_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,9,13),(3,1,9)]
theorem s24_B : baseOK s24_T s24_R s24_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s24_slice : SliceN true s24_R s24_T (0x0000000000000f0f,4,[0,1,3]) := mkSlice (w := 0) s24_B s20_B s20_L rfl
theorem s24_L : LowN true s24_R s24_T 5 := lowProjected (k := 4) s24_B s24_slice (by decide)
def s25_T : Nat := 0x002effaa002effaa
def s25_R : List Nat := [0,1,2,3,4]
def s25_E : List (Nat × Nat × Nat) := [(0,0,1),(1,16,18),(2,18,22),(3,0,8),(4,2,18)]
theorem s25_B : baseOK s25_T s25_R s25_E = true := rfl
def s25_Z : List SliceD := [(0x0000000055555555,5,[1,3,2,4]),(0x00000000cccccccc,5,[0,3,2,4]),(0x0000000000ff0000,3,[0,1,2]),(0x000000000f0f0f0f,5,[0,1,3,4]),(0x0000000000cc00cc,3,[0,4,2]),(0x0000000003030303,3,[0,3,4])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s25_Y : ∀ q ∈ s25_Z, SliceN true s25_R s25_T q := by
  unfold s25_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 0) s25_B s24_B s24_L rfl,mkSlice (w := 2) s25_B s5_B s5_L rfl,mkSlice (w := 16) s25_B s7_B s7_L rfl,mkSlice (w := 0) s25_B s21_B s21_L rfl,mkSlice (w := 2) s25_B s7_B s7_L rfl,mkSlice (w := 0) s25_B s7_B s7_L rfl,by simp⟩
def s25_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RL (0,[])) (RL (1,[(3,2,3)]))) (RL (1,[]))) (RN (RL (2,[])) (RL (5,[])))) (RN (RN (RL (1,[(1,0,1)])) (RL (4,[]))) (RN (RL (3,[])) (RL (1,[(1,1,2)])))))
def s25_t : Tabs := (9,28,s25_C.map (mkCut true s25_Z),(RN (RN (RN (RN (RN (RL (19,23)) (RL (5,23))) (RN (RL (7,23)) (RL (18,26)))) (RN (RN (RL (8,24)) (RL (10,2))) (RL (12,4)))) (RN (RN (RN (RL (1,0)) (RL (8,28))) (RN (RL (3,2)) (RL (21,25)))) (RN (RN (RL (18,22)) (RL (12,28))) (RL (18,2))))) (RN (RN (RN (RN (RL (21,23)) (RL (8,2))) (RN (RL (17,25)) (RL (19,26)))) (RN (RN (RL (18,16)) (RL (10,6))) (RL (17,16)))) (RN (RN (RN (RL (8,0)) (RL (9,25))) (RN (RL (8,4)) (RL (21,28)))) (RN (RN (RL (5,4)) (RL (17,24))) (RL (3,23)))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s25_W : TabsP true s25_R s25_T s25_t := ⟨cutsGoodT s25_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s25_D4 : BTree StP := BL []
theorem s25_I4 : LevelNT true s25_T 4 s25_D4 := levelEmpty
noncomputable def s25_G5x0 : List StP := [([w53,w67,w87,0xffaaffaaffaaffaa,w90],[3,6,2,5,9,7,24,8,26,11,28,1,4,15,31,30,29]),([0x00cc00cc00cc00cc,w45,w67,w87,w90],[5,3,9,7,4,6,2,1,10,8,14,13,18,34,31]),([w45,w51,w67,w87,w90],[25,6,2,8,13,10,23,7,1,20,17,35,31]),([w45,w53,w87,0xfff0fff0fff0fff0,w90],[3,6,2,5,15,7,12,1,11,27,8,22,9,4,31,36,32]),([w12,w45,w53,w87,w90],[3,4,7,2,6,10,14,19,16,1,11,21,5,31,37,32])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s25_G5x0_ok : K true s25_T s25_t 4 s25_D4 s25_G5x0 = true := rfl
noncomputable def s25_D5 : BTree StP := (BL s25_G5x0)
theorem s25_I5 : LevelNT true s25_T 5 s25_D5 := (LL s25_B s25_W s25_I4 s25_G5x0_ok)
noncomputable def s25_G6x0 : List StP := [([w45,w53,w67,w87,w90],[3,4,5,9,1,2,10,12,33,32,29,31,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s25_G6x0_ok : K true s25_T s25_t 5 s25_D5 s25_G6x0 = true := rfl
noncomputable def s25_D6 : BTree StP := (BL s25_G6x0)
theorem s25_I6 : LevelNT true s25_T 6 s25_D6 := (LL s25_B s25_W s25_I5 s25_G6x0_ok)
theorem s25_L : LowN true s25_R s25_T 7 := lowSearchT s25_B s25_I6 0 rfl
def s26_T : Nat := 0xaac0aac0aac0aac0
def s26_R : List Nat := [0,1,2,3]
def s26_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
theorem s26_B : baseOK s26_T s26_R s26_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s26_slice : SliceN true s26_R s26_T (0x000000000000cccc,3,[0,2,3]) := mkSlice (w := 2) s26_B s6_B s6_L rfl
theorem s26_L : LowN true s26_R s26_T 4 := lowProjected (k := 3) s26_B s26_slice (by decide)
def s27_T : Nat := 0x0efe0efe0efe0efe
def s27_R : List Nat := [0,1,2,3]
def s27_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
theorem s27_B : baseOK s27_T s27_R s27_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s27_slice : SliceN true s27_R s27_T (0x0000000000003333,3,[0,2,3]) := mkSlice (w := 0) s27_B s7_B s7_L rfl
theorem s27_L : LowN true s27_R s27_T 4 := lowProjected (k := 3) s27_B s27_slice (by decide)
def s28_T : Nat := 0x002eff2e002eff2e
def s28_R : List Nat := [0,1,2,3,4]
def s28_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,0,8),(4,8,24)]
theorem s28_B : baseOK s28_T s28_R s28_E = true := rfl
def s28_Z : List SliceD := [(0x00000000aaaaaaaa,4,[4,1,2,3]),(0x0000000055555555,4,[1,3,2,4]),(0x000000000f0f0f0f,4,[0,1,3,4]),(0x00000000f0f0f0f0,4,[0,3,1,4]),(0x00000000000000ff,3,[0,1,2])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s28_Y : ∀ q ∈ s28_Z, SliceN true s28_R s28_T q := by
  unfold s28_Z
  simp only [List.forall_mem_cons]
  exact ⟨phaseSlice (w := 1) (flip := true) s26_B s26_L rfl,mkSlice (w := 0) s28_B s17_B s17_L rfl,mkSlice (w := 0) s28_B s27_B s27_L rfl,mkSlice (w := 4) s28_B s17_B s17_L rfl,mkSlice (w := 0) s28_B s7_B s7_L rfl,by simp⟩
def s28_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RL (0,[])) (RL (4,[]))) (RL (2,[]))) (RN (RL (1,[])) (RL (3,[]))))
def s28_t : Tabs := (5,13,s28_C.map (mkCut true s28_Z),(RN (RN (RN (RN (RL (3,7)) (RL (15,7))) (RN (RL (8,24)) (RL (18,22)))) (RN (RN (RL (5,7)) (RL (17,25))) (RL (10,26)))) (RN (RN (RN (RL (5,4)) (RL (17,16))) (RL (9,25))) (RN (RN (RL (8,0)) (RL (18,16))) (RL (12,28))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s28_W : TabsP true s28_R s28_T s28_t := ⟨cutsGoodT s28_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s28_D4 : BTree StP := BL []
theorem s28_I4 : LevelNT true s28_T 4 s28_D4 := levelEmpty
noncomputable def s28_G5x0 : List StP := [([w45,w53,w67,w87,w90],[10,12,4,13,3,9,5,1,2,6,7,8,11,18,14,15,16,17])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s28_G5x0_ok : K true s28_T s28_t 4 s28_D4 s28_G5x0 = true := rfl
noncomputable def s28_D5 : BTree StP := (BL s28_G5x0)
theorem s28_I5 : LevelNT true s28_T 5 s28_D5 := (LL s28_B s28_W s28_I4 s28_G5x0_ok)
theorem s28_L : LowN true s28_R s28_T 6 := lowSearchT s28_B s28_I5 0 rfl
def s29_T : Nat := 0xaaeefeeeaaeefeee
def s29_R : List Nat := [0,1,2,3,4]
def s29_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,4,12),(4,10,26)]
theorem s29_B : baseOK s29_T s29_R s29_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s29_slice : SliceN true s29_R s29_T (0x0000000055555555,4,[1,2,3,4]) := mkSlice (w := 0) s29_B s11_B s11_L rfl
theorem s29_L : LowN true s29_R s29_T 5 := lowProjected (k := 4) s29_B s29_slice (by decide)
def s30_T : Nat := 0x0efafefa0efafefa
def s30_R : List Nat := [0,1,2,3,4]
def s30_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,2,10),(4,12,28)]
theorem s30_B : baseOK s30_T s30_R s30_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s30_slice : SliceN true s30_R s30_T (0x0000000055555555,5,[1,2,3,4]) := mkSlice (w := 0) s30_B s22_B s22_L rfl
theorem s30_L : LowN true s30_R s30_T 6 := lowProjected (k := 5) s30_B s30_slice (by decide)
def s31_T : Nat := 0xaefeaefeaefeaefe
def s31_R : List Nat := [0,1,2,3]
def s31_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
theorem s31_B : baseOK s31_T s31_R s31_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s31_slice : SliceN true s31_R s31_T (0x0000000000005555,3,[1,2,3]) := mkSlice (w := 0) s31_B s7_B s7_L rfl
theorem s31_L : LowN true s31_R s31_T 4 := lowProjected (k := 3) s31_B s31_slice (by decide)
def s32_T : Nat := 0x002e002e002e002e
def s32_R : List Nat := [0,1,2,3]
def s32_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,1,9)]
theorem s32_B : baseOK s32_T s32_R s32_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s32_slice : SliceN true s32_R s32_T (0x00000000000000ff,3,[0,1,2]) := mkSlice (w := 0) s32_B s7_B s7_L rfl
theorem s32_L : LowN true s32_R s32_T 4 := lowProjected (k := 3) s32_B s32_slice (by decide)
def stop_T : Nat := 0x11ddfcdc30fcfcfc
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,36,37),(1,0,2),(2,0,4),(3,18,26),(4,10,26),(5,5,37)]
theorem stop_B : baseOK stop_T stop_R stop_E = true := rfl
def stop_Z : List SliceD := [(0xffffffff00000000,8,[2,1,0,3,4]),(0x3333333333333333,6,[2,3,4,5,0]),(0xaaaaaaaaaaaaaaaa,7,[2,1,5,3,4]),(0xf0f0f0f0f0f0f0f0,6,[4,3,0,5,1]),(0x5500550055005500,5,[2,5,1,4]),(0x0f0f0f0f0f0f0f0f,6,[5,1,0,4,3]),(0x0f000f000f000f00,5,[5,1,0,4]),(0xff00ff00ff00ff00,7,[2,5,0,1,4]),(0xffff0000ffff0000,6,[2,5,0,1,3]),(0x00ff00ff00ff00ff,5,[1,2,4,5,0]),(0x5555555555555555,6,[2,5,1,4,3]),(0x0505050505050505,5,[5,1,4,3]),(0x5555555500000000,5,[2,1,4,3]),(0xa0a0a0a0a0a0a0a0,5,[4,3,5,1]),(0x0033003300330033,4,[2,4,5,0]),(0x0033000000330000,3,[2,5,0]),(0x3300330033003300,4,[2,4,5,0]),(0x00000000aaaaaaaa,4,[2,1,3,4]),(0x3333333300000000,4,[2,3,4,0]),(0x00000000aaaa0000,3,[2,1,3]),(0xa0a00000a0a00000,3,[3,5,1]),(0x0000000055555555,4,[2,1,3,4]),(0x5555000055550000,4,[2,5,1,3]),(0x0000000055550000,3,[2,1,3]),(0x3300000033000000,3,[2,5,0]),(0x0500050005000500,4,[5,1,4]),(0xf0f0f0f000000000,5,[4,3,0,1]),(0x0505000005050000,3,[5,1,3]),(0x0f0f00000f0f0000,4,[5,1,0,3]),(0xaa00aa00aa00aa00,4,[2,1,5,4]),(0x00ff000000ff0000,4,[1,2,5,0]),(0xaaaa0000aaaa0000,4,[2,1,5,3]),(0x0f0f0f0f00000000,5,[1,0,4,3]),(0x3300330000000000,3,[2,4,0]),(0xf0f00000f0f00000,4,[3,0,5,1]),(0x5500550000000000,4,[2,1,4]),(0xf0f0000000000000,3,[3,0,1]),(0xff000000ff000000,4,[2,5,0,1]),(0x0f0f000000000000,3,[3,0,1]),(0x0000000055005500,3,[2,1,4])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_Y : ∀ q ∈ stop_Z, SliceN true stop_R stop_T q := by
  unfold stop_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 32) stop_B s12_B s12_L rfl,mkSlice (w := 0) stop_B s14_B s14_L rfl,mkSlice (w := 1) stop_B s18_B s18_L rfl,phaseSlice (w := 4) (flip := true) s19_B s19_L rfl,mkSlice (w := 8) stop_B s21_B s21_L rfl,mkSlice (w := 0) stop_B s23_B s23_L rfl,mkSlice (w := 8) stop_B s24_B s24_L rfl,mkSlice (w := 8) stop_B s25_B s25_L rfl,mkSlice (w := 16) stop_B s28_B s28_L rfl,mkSlice (w := 0) stop_B s29_B s29_L rfl,mkSlice (w := 0) stop_B s30_B s30_L rfl,mkSlice (w := 0) stop_B s22_B s22_L rfl,mkSlice (w := 32) stop_B s3_B s3_L rfl,phaseSlice (w := 5) (flip := true) s8_B s8_L rfl,mkSlice (w := 0) stop_B s11_B s11_L rfl,mkSlice (w := 16) stop_B s7_B s7_L rfl,mkSlice (w := 8) stop_B s13_B s13_L rfl,mkSlice (w := 1) stop_B s15_B s15_L rfl,mkSlice (w := 32) stop_B s9_B s9_L rfl,mkSlice (w := 17) stop_B s7_B s7_L rfl,phaseSlice (w := 21) (flip := true) s6_B s6_L rfl,mkSlice (w := 0) stop_B s15_B s15_L rfl,mkSlice (w := 16) stop_B s27_B s27_L rfl,mkSlice (w := 16) stop_B s7_B s7_L rfl,mkSlice (w := 24) stop_B s7_B s7_L rfl,mkSlice (w := 8) stop_B s20_B s20_L rfl,phaseSlice (w := 36) (flip := true) s8_B s8_L rfl,mkSlice (w := 16) stop_B s7_B s7_L rfl,mkSlice (w := 16) stop_B s17_B s17_L rfl,mkSlice (w := 9) stop_B s16_B s16_L rfl,mkSlice (w := 16) stop_B s31_B s31_L rfl,mkSlice (w := 17) stop_B s17_B s17_L rfl,mkSlice (w := 32) stop_B s2_B s2_L rfl,mkSlice (w := 40) stop_B s7_B s7_L rfl,phaseSlice (w := 20) (flip := true) s26_B s26_L rfl,mkSlice (w := 40) stop_B s4_B s4_L rfl,phaseSlice (w := 52) (flip := true) s6_B s6_L rfl,mkSlice (w := 24) stop_B s32_B s32_L rfl,phaseSlice (w := 48) (flip := true) s6_B s6_L rfl,mkSlice (w := 8) stop_B s7_B s7_L rfl,by simp⟩
def stop_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RN (RN (RN (RN (RL (0,[(3,1,2)])) (RL (0,[(2,0,1),(1,5,4)]))) (RL (0,[(0,1,4),(3,5,2)]))) (RN (RN (RL (2,[(0,3,4)])) (RL (0,[(3,1,4),(1,5,3)]))) (RL (0,[(1,0,1),(3,0,4),(1,6,1)])))) (RN (RN (RN (RL (6,[(1,1,2)])) (RL (0,[(0,1,3),(0,0,3)]))) (RL (0,[(3,0,2),(3,5,1)]))) (RN (RN (RL (0,[(3,1,2),(1,0,1),(3,1,4),(3,7,3)])) (RL (26,[(0,0,1)]))) (RL (0,[(1,0,1),(0,3,4)]))))) (RN (RN (RN (RN (RL (0,[(0,1,2),(3,5,4)])) (RL (2,[(2,0,1),(0,3,4)]))) (RL (0,[(2,0,1)]))) (RN (RN (RL (2,[(2,1,4),(3,5,3)])) (RL (25,[(2,0,1)]))) (RL (2,[(3,1,2),(1,0,1)])))) (RN (RN (RN (RL (0,[(1,1,2)])) (RL (2,[(3,1,3),(0,3,4)]))) (RL (0,[(2,0,1),(0,2,4)]))) (RN (RL (10,[(2,1,2)])) (RL (0,[(2,0,4),(1,0,1)])))))) (RN (RN (RN (RN (RN (RL (5,[])) (RL (0,[(2,0,1),(0,5,4)]))) (RL (3,[(2,3,4)]))) (RN (RN (RL (2,[(2,3,4),(3,5,2)])) (RL (0,[(3,1,4),(0,3,4)]))) (RL (7,[(2,1,3),(1,0,3)])))) (RN (RN (RN (RL (16,[])) (RL (0,[(0,1,3),(2,3,4)]))) (RL (1,[(0,1,4)]))) (RN (RN (RL (2,[(1,0,1),(2,5,3)])) (RL (0,[(2,3,4),(1,5,1)]))) (RL (0,[(1,0,1),(2,3,4)]))))) (RN (RN (RN (RN (RL (0,[(3,1,2),(1,0,1)])) (RL (0,[(0,1,3)]))) (RL (2,[(0,0,2)]))) (RN (RN (RL (23,[])) (RL (0,[(2,3,4),(3,5,2)]))) (RL (0,[(1,0,1),(0,5,3)])))) (RN (RN (RN (RL (0,[(1,1,2),(0,0,3)])) (RL (0,[(1,1,4),(0,5,3)]))) (RL (0,[(0,0,1),(3,5,2)]))) (RN (RL (11,[(0,0,2)])) (RL (0,[(3,0,1),(3,5,4)]))))))) (RN (RN (RN (RN (RN (RN (RL (3,[])) (RL (0,[(2,0,1),(0,1,4)]))) (RL (7,[(1,0,3)]))) (RN (RN (RL (2,[(2,3,4)])) (RL (7,[(0,1,4),(2,5,3)]))) (RL (6,[(2,0,1)])))) (RN (RN (RN (RL (8,[(1,2,3)])) (RL (2,[(2,3,4),(0,1,3)]))) (RL (0,[(0,2,3)]))) (RN (RN (RL (0,[(3,1,2),(1,0,1),(0,6,3)])) (RL (0,[(3,0,4),(3,5,3)]))) (RL (0,[(1,0,1),(2,3,4),(3,6,2)]))))) (RN (RN (RN (RN (RL (2,[(3,1,2)])) (RL (0,[(3,0,4),(1,5,1)]))) (RL (2,[(2,0,1),(0,5,2)]))) (RN (RN (RL (0,[(3,1,2),(3,5,4)])) (RL (0,[(1,0,4),(0,5,3)]))) (RL (1,[(2,3,4)])))) (RN (RN (RN (RL (7,[(2,1,3),(1,2,3)])) (RL (2,[(0,1,4),(3,5,2)]))) (RL (0,[(2,2,4),(1,5,1),(0,6,3)]))) (RN (RL (0,[(3,1,2),(1,0,4)])) (RL (0,[(3,0,1),(3,5,2)])))))) (RN (RN (RN (RN (RN (RL (8,[])) (RL (2,[(2,0,1),(3,1,2)]))) (RL (0,[(0,0,2)]))) (RN (RN (RL (7,[(2,2,3)])) (RL (0,[(1,1,2),(3,0,1)]))) (RL (0,[(1,0,1),(3,5,4)])))) (RN (RN (RN (RL (0,[(1,1,2),(1,1,4)])) (RL (0,[(1,1,3)]))) (RL (5,[(0,3,4)]))) (RN (RN (RL (0,[(3,1,2),(0,1,4),(1,6,0)])) (RL (0,[(2,3,4)]))) (RL (7,[(2,1,3),(0,5,2)]))))) (RN (RN (RN (RN (RL (14,[])) (RL (0,[(0,3,4),(2,5,1)]))) (RL (0,[(3,1,4)]))) (RN (RN (RL (4,[(1,0,2)])) (RL (2,[(0,0,3),(0,3,4)]))) (RL (0,[(1,0,1),(0,5,4)])))) (RN (RN (RN (RL (0,[(1,1,2),(0,0,4)])) (RL (7,[(2,3,4)]))) (RL (0,[(3,1,4),(3,5,0)]))) (RN (RL (0,[(3,0,4),(1,1,2)])) (RL (2,[(3,0,1),(3,5,2)])))))))) (RN (RN (RN (RN (RN (RN (RN (RL (0,[(0,1,2),(1,5,0)])) (RL (38,[]))) (RL (0,[(1,0,1),(0,1,4),(3,6,2)]))) (RN (RN (RL (13,[(0,0,1)])) (RL (0,[(3,1,4),(3,5,3),(2,2,6)]))) (RL (0,[(2,0,1),(2,0,4),(1,6,1)])))) (RN (RN (RN (RL (0,[(3,1,2),(2,0,1)])) (RL (0,[(3,0,4)]))) (RL (29,[]))) (RN (RN (RL (24,[])) (RL (7,[(1,0,4),(0,5,1)]))) (RL (7,[(0,2,4),(1,0,3)]))))) (RN (RN (RN (RN (RL (10,[])) (RL (0,[(2,0,1),(2,3,4)]))) (RL (0,[(0,1,4),(3,5,0)]))) (RN (RN (RL (2,[(2,1,4),(3,5,2)])) (RL (0,[(3,0,3)]))) (RL (1,[(0,3,4),(0,2,3)])))) (RN (RN (RN (RL (13,[(2,2,3)])) (RL (7,[(0,3,4),(1,5,0)]))) (RL (31,[]))) (RN (RL (4,[(2,1,2)])) (RL (37,[])))))) (RN (RN (RN (RN (RN (RL (6,[])) (RL (0,[(2,0,1),(3,1,4)]))) (RL (8,[(2,1,3)]))) (RN (RN (RL (7,[(1,2,3),(0,1,4)])) (RL (0,[(2,3,4),(3,1,4)]))) (RL (0,[(1,0,1),(1,1,4)])))) (RN (RN (RN (RL (0,[(3,1,2),(1,1,4)])) (RL (0,[(3,1,3),(3,5,4)]))) (RL (5,[(0,1,4)]))) (RN (RN (RL (3,[(2,2,4)])) (RL (7,[(0,1,4),(2,5,2)]))) (RL (7,[(3,3,4)]))))) (RN (RN (RN (RN (RL (13,[])) (RL (0,[(0,1,3),(1,5,0)]))) (RL (7,[(3,0,2),(3,5,1)]))) (RN (RN (RL (2,[(1,1,2),(1,0,1)])) (RL (0,[(0,0,3),(1,5,1)]))) (RL (0,[(1,0,1),(2,5,3)])))) (RN (RN (RN (RL (2,[(0,0,4)])) (RL (0,[(2,1,4),(1,5,0)]))) (RL (0,[(0,0,4),(2,5,1)]))) (RN (RL (25,[(0,0,2)])) (RL (0,[(3,1,4),(1,5,0)]))))))) (RN (RN (RN (RN (RN (RN (RL (2,[(2,0,1)])) (RL (0,[(2,0,1),(3,1,3)]))) (RL (8,[(0,3,4)]))) (RN (RN (RL (13,[(3,0,1)])) (RL (7,[(0,0,4)]))) (RL (0,[(2,0,1),(0,0,4),(1,6,1)])))) (RN (RN (RN (RL (2,[(3,1,3)])) (RL (1,[(2,1,2)]))) (RL (0,[(1,1,2),(0,5,3)]))) (RN (RN (RL (11,[(0,1,3)])) (RL (0,[(2,3,4),(3,0,4)]))) (RL (7,[(3,3,4),(1,0,3)]))))) (RN (RN (RN (RN (RL (12,[])) (RL (0,[(3,0,4),(2,0,1)]))) (RL (2,[(1,0,1),(0,5,4)]))) (RN (RN (RL (0,[(3,1,2),(0,1,4),(1,0,1)])) (RL (0,[(0,3,4)]))) (RL (0,[(2,0,4),(1,5,1)])))) (RN (RN (RN (RL (0,[(3,1,2),(0,0,3)])) (RL (7,[(1,3,4)]))) (RL (0,[(2,2,4)]))) (RN (RL (11,[(0,2,3)])) (RL (0,[(0,0,3)])))))) (RN (RN (RN (RN (RN (RL (0,[(1,1,4)])) (RL (0,[(1,0,4),(2,5,1)]))) (RL (7,[(0,0,2)]))) (RN (RN (RL (8,[(2,2,3)])) (RL (0,[(1,1,2),(3,1,4),(1,6,0)]))) (RL (35,[(1,0,1)])))) (RN (RN (RN (RL (0,[(1,1,2),(3,1,4),(3,6,3)])) (RL (0,[(2,1,4),(3,5,3)]))) (RL (0,[(0,2,4),(1,5,1)]))) (RN (RL (0,[(3,1,2),(3,1,4)])) (RL (0,[(0,0,3),(1,0,1)]))))) (RN (RN (RN (RN (RL (5,[(1,1,2)])) (RL (2,[(0,1,3),(3,5,2)]))) (RL (0,[(3,1,4),(3,5,3)]))) (RN (RN (RL (5,[(3,1,2)])) (RL (0,[(3,3,4),(0,0,3)]))) (RL (2,[(1,0,1),(2,5,4)])))) (RN (RN (RN (RL (0,[(2,0,4),(1,1,2)])) (RL (7,[(2,3,4),(3,5,1)]))) (RL (32,[]))) (RN (RL (0,[(2,3,4),(3,1,2),(1,5,6)])) (RL (7,[(3,0,3),(3,5,1)]))))))))) (RN (RN (RN (RN (RN (RN (RN (RN (RL (1,[])) (RL (0,[(2,0,1),(1,5,4),(0,3,6)]))) (RL (0,[(2,1,4)]))) (RN (RN (RL (0,[(1,1,2),(0,3,4)])) (RL (0,[(3,1,4),(3,5,3),(1,2,6)]))) (RL (0,[(1,0,1),(1,0,4),(2,6,1)])))) (RN (RN (RN (RL (15,[])) (RL (2,[(3,0,4)]))) (RL (2,[(1,1,3)]))) (RN (RN (RL (11,[(2,1,3)])) (RL (0,[(0,3,4),(1,0,4)]))) (RL (3,[(0,0,1)]))))) (RN (RN (RN (RN (RL (2,[(3,1,4)])) (RL (0,[(2,0,1),(0,3,4)]))) (RL (0,[(0,1,4),(1,5,2)]))) (RN (RN (RL (0,[(3,1,2),(1,5,4),(0,3,6)])) (RL (0,[(0,0,1),(3,1,2)]))) (RL (0,[(3,1,2),(1,0,4),(1,6,1)])))) (RN (RN (RN (RL (17,[])) (RL (7,[(0,3,4)]))) (RL (0,[(0,2,4),(1,0,1)]))) (RN (RL (11,[(2,0,1)])) (RL (0,[(0,0,4),(1,5,1)])))))) (RN (RN (RN (RN (RN (RL (0,[(0,1,2),(3,5,0)])) (RL (0,[(2,0,1),(3,1,4),(3,6,3)]))) (RL (7,[(2,1,3)]))) (RN (RN (RL (21,[])) (RL (3,[(3,0,1)]))) (RL (33,[])))) (RN (RN (RN (RL (0,[(3,1,3),(1,1,2)])) (RL (0,[(0,3,4),(1,5,1)]))) (RL (10,[(0,2,4)]))) (RN (RN (RL (7,[(2,2,3),(2,0,3)])) (RL (7,[(0,1,4),(0,5,2),(1,6,3)]))) (RL (5,[(2,1,4)]))))) (RN (RN (RN (RN (RL (0,[(2,0,1),(1,1,2)])) (RL (2,[(0,1,3),(1,5,0)]))) (RL (5,[(2,0,2)]))) (RN (RN (RL (10,[(1,0,2)])) (RL (7,[(2,1,3),(0,2,4)]))) (RL (0,[(0,1,4),(1,0,1)])))) (RN (RN (RN (RL (0,[(3,1,2),(0,0,4)])) (RL (0,[(2,1,4),(3,5,2)]))) (RL (0,[(0,0,1)]))) (RN (RL (26,[(2,2,3)])) (RL (0,[(0,0,4)]))))))) (RN (RN (RN (RN (RN (RN (RL (4,[])) (RL (10,[(2,0,2)]))) (RL (8,[(1,0,3)]))) (RN (RN (RL (0,[(2,3,4),(1,1,2),(3,5,6)])) (RL (7,[(2,1,3),(2,5,2)]))) (RL (0,[(2,0,1),(1,0,1),(0,6,3)])))) (RN (RN (RN (RL (0,[(1,1,2),(0,1,4),(3,6,0)])) (RL (0,[(0,1,3),(2,3,4),(3,6,2)]))) (RL (0,[(0,2,3),(1,0,1)]))) (RN (RN (RL (1,[(0,0,1)])) (RL (0,[(3,0,4),(0,3,4)]))) (RL (0,[(1,0,1),(2,3,4),(1,6,1)]))))) (RN (RN (RN (RN (RL (11,[])) (RL (0,[(2,0,1),(1,0,4)]))) (RL (10,[(1,1,2)]))) (RN (RN (RL (0,[(3,1,2),(0,1,4)])) (RL (0,[(2,0,3),(3,5,4)]))) (RL (0,[(1,0,4),(1,5,1)])))) (RN (RN (RN (RL (19,[])) (RL (7,[(0,3,4),(3,5,1)]))) (RL (0,[(2,2,4),(1,5,1)]))) (RN (RL (0,[(3,1,2),(1,0,4),(0,6,3)])) (RL (0,[(3,0,1),(3,5,3)])))))) (RN (RN (RN (RN (RN (RL (0,[(3,1,2),(0,5,4)])) (RL (0,[(3,1,2),(1,0,4),(2,6,1)]))) (RL (28,[]))) (RN (RN (RL (2,[(2,1,4)])) (RL (0,[(3,1,2),(3,1,4),(1,6,0)]))) (RL (0,[(1,0,1),(3,1,4),(3,6,3)])))) (RN (RN (RN (RL (2,[(3,1,4),(3,5,3)])) (RL (10,[(0,3,4)]))) (RL (0,[(0,2,3),(0,3,4)]))) (RN (RL (0,[(3,1,3),(3,1,2)])) (RL (0,[(0,1,4),(1,5,0)]))))) (RN (RN (RN (RN (RL (7,[(1,2,3),(1,0,3)])) (RL (0,[(0,1,3),(3,5,4)]))) (RL (7,[(3,0,2)]))) (RN (RN (RL (0,[(3,1,3),(3,1,2),(1,0,1)])) (RL (0,[(0,0,3),(0,3,4)]))) (RL (0,[(1,0,1),(2,5,4)])))) (RN (RN (RN (RL (2,[(2,0,4)])) (RL (28,[(2,0,2)]))) (RL (0,[(0,0,1),(3,5,4)]))) (RN (RL (0,[(3,0,4),(3,1,2)])) (RL (26,[])))))))) (RN (RN (RN (RN (RN (RN (RN (RL (2,[(1,0,1)])) (RL (0,[(2,0,1),(3,5,4)]))) (RL (0,[]))) (RN (RN (RL (7,[(0,2,4),(1,5,3)])) (RL (35,[]))) (RL (7,[(2,0,3),(1,0,3)])))) (RN (RN (RN (RL (7,[(1,2,3)])) (RL (1,[(2,1,2),(3,5,4)]))) (RL (30,[]))) (RN (RN (RL (2,[(1,0,1),(0,5,3)])) (RL (0,[(2,0,4),(1,5,1),(0,6,3)]))) (RL (2,[(2,3,4),(1,0,1)]))))) (RN (RN (RN (RN (RL (0,[(0,1,2)])) (RL (2,[(2,3,4),(2,0,1)]))) (RL (5,[(1,1,2),(3,5,0)]))) (RN (RN (RL (2,[(0,1,4)])) (RL (0,[(1,0,4),(0,5,2)]))) (RL (0,[(1,1,2),(1,0,1),(0,6,3)])))) (RN (RN (RN (RL (18,[])) (RL (0,[(0,1,4),(3,5,3)]))) (RL (7,[(0,2,4)]))) (RN (RL (0,[(3,1,2),(1,0,4),(3,5,6)])) (RL (2,[(3,0,1)])))))) (RN (RN (RN (RN (RN (RL (7,[])) (RL (7,[(2,0,3),(2,1,3)]))) (RL (0,[(3,0,2)]))) (RN (RN (RL (0,[(1,1,2),(2,3,4)])) (RL (0,[(1,1,2),(3,1,2)]))) (RL (34,[])))) (RN (RN (RN (RL (2,[(1,1,4)])) (RL (0,[(3,1,3)]))) (RL (0,[(0,2,3),(0,1,3)]))) (RN (RN (RL (25,[])) (RL (7,[(0,1,4)]))) (RL (3,[(2,2,4),(0,5,3)]))))) (RN (RN (RN (RN (RL (0,[(1,1,2),(1,0,1)])) (RL (0,[(0,1,3),(3,5,0)]))) (RL (0,[(0,1,4)]))) (RN (RN (RL (7,[(2,2,3),(1,0,3)])) (RL (0,[(0,0,3),(3,5,4)]))) (RL (7,[(2,0,3)])))) (RN (RN (RN (RL (20,[])) (RL (0,[(2,1,4),(3,5,0)]))) (RL (0,[(1,0,4)]))) (RN (RL (27,[])) (RL (0,[(2,0,4)]))))))) (RN (RN (RN (RN (RN (RN (RL (0,[(1,0,1)])) (RL (0,[(2,0,1),(1,1,4)]))) (RL (5,[(2,0,1)]))) (RN (RN (RL (0,[(3,1,2),(2,3,4)])) (RL (7,[(3,0,4)]))) (RL (0,[(3,1,3),(1,0,1)])))) (RN (RN (RN (RL (3,[(1,2,4)])) (RL (1,[(2,1,2),(3,5,3)]))) (RL (2,[(0,1,3)]))) (RN (RN (RL (0,[(3,1,2),(1,0,1),(2,6,3)])) (RL (0,[(2,3,4),(3,5,2),(1,6,1)]))) (RL (36,[]))))) (RN (RN (RN (RN (RL (2,[])) (RL (0,[(0,1,3),(3,5,2)]))) (RL (0,[(3,0,2),(3,5,4)]))) (RN (RN (RL (22,[])) (RL (2,[(3,1,2),(0,3,4)]))) (RL (1,[(0,2,3)])))) (RN (RN (RN (RL (2,[(0,0,3)])) (RL (0,[(0,3,4),(1,1,4)]))) (RL (0,[(2,2,4),(1,0,1)]))) (RN (RL (2,[(1,0,4),(0,5,2)])) (RL (7,[(3,0,3)])))))) (RN (RN (RN (RN (RN (RL (9,[])) (RL (0,[(1,1,4),(3,5,0)]))) (RL (0,[(3,0,2),(1,5,1)]))) (RN (RN (RL (0,[(3,1,2),(1,5,4)])) (RL (39,[]))) (RL (0,[(3,1,4),(1,0,1)])))) (RN (RN (RN (RL (0,[(3,1,4),(1,1,2)])) (RL (0,[(3,1,3),(0,3,4)]))) (RL (0,[(0,2,4)]))) (RN (RL (0,[(3,1,2),(3,1,4),(3,6,3)])) (RL (0,[(0,0,4),(1,0,1)]))))) (RN (RN (RN (RN (RL (7,[(2,0,3),(1,2,3)])) (RL (6,[(1,1,2),(3,4,0)]))) (RL (2,[(3,1,2),(3,5,0)]))) (RN (RN (RL (0,[(3,1,2),(3,1,4),(1,0,1)])) (RL (7,[(1,0,4)]))) (RL (2,[(1,0,1),(0,3,4)])))) (RN (RN (RN (RL (0,[(3,1,2),(0,3,4)])) (RL (2,[(3,1,4),(1,5,3)]))) (RL (0,[(2,0,1),(1,0,1)]))) (RN (RL (4,[(0,1,3)])) (RL (0,[(3,0,1)]))))))))))
def stop_t : Tabs := (365,162,stop_C.map (mkCut true stop_Z),(RN (RN (RN (RN (RN (RN (RN (RN (RL (18,26)) (RL (3,33))) (RL (48,33))) (RN (RN (RL (10,0)) (RL (60,30))) (RL (56,40)))) (RN (RN (RN (RL (29,61)) (RL (34,0))) (RL (22,26))) (RN (RL (4,1)) (RL (10,9))))) (RN (RN (RN (RN (RL (48,32)) (RL (20,24))) (RL (19,26))) (RN (RL (34,32)) (RL (45,8)))) (RN (RN (RN (RL (35,37)) (RL (43,41))) (RL (29,27))) (RN (RL (28,61)) (RL (36,33)))))) (RN (RN (RN (RN (RN (RL (5,37)) (RL (14,31))) (RL (56,58))) (RN (RL (19,27)) (RL (13,26)))) (RN (RN (RN (RL (3,1)) (RL (36,8))) (RL (6,30))) (RN (RL (10,27)) (RL (20,37))))) (RN (RN (RN (RN (RL (28,30)) (RL (28,31))) (RL (34,33))) (RN (RL (60,61)) (RL (3,9)))) (RN (RN (RN (RL (22,30)) (RL (45,9))) (RL (21,37))) (RN (RL (29,26)) (RL (51,58))))))) (RN (RN (RN (RN (RN (RN (RL (36,37)) (RL (10,1))) (RL (48,57))) (RN (RL (21,53)) (RL (12,37)))) (RN (RN (RN (RL (12,8)) (RL (35,49))) (RL (50,58))) (RN (RL (21,17)) (RL (13,61))))) (RN (RN (RN (RN (RL (48,49)) (RL (23,53))) (RL (60,26))) (RN (RL (18,0)) (RL (55,53)))) (RN (RN (RN (RL (11,27)) (RL (44,40))) (RL (51,49))) (RN (RL (3,37)) (RL (45,57)))))) (RN (RN (RN (RN (RN (RL (2,0)) (RL (18,37))) (RL (2,8))) (RN (RL (28,24)) (RL (18,30)))) (RN (RN (RN (RL (28,26)) (RL (38,62))) (RL (19,49))) (RN (RL (36,53)) (RL (28,27))))) (RN (RN (RN (RN (RL (5,1)) (RL (29,37))) (RL (11,9))) (RN (RL (20,0)) (RL (5,53)))) (RN (RN (RN (RL (5,0)) (RL (56,25))) (RL (48,0))) (RN (RL (4,8)) (RL (60,58)))))))) (RN (RN (RN (RN (RN (RN (RN (RL (45,37)) (RL (4,30))) (RL (3,0))) (RN (RN (RL (12,0)) (RL (60,62))) (RL (6,37)))) (RN (RN (RN (RL (2,1)) (RL (35,26))) (RL (48,40))) (RN (RL (4,32)) (RL (13,27))))) (RN (RN (RN (RN (RL (45,61)) (RL (21,1))) (RL (29,31))) (RN (RL (52,53)) (RL (51,53)))) (RN (RN (RN (RL (4,16)) (RL (44,26))) (RL (50,26))) (RN (RL (34,37)) (RL (45,40)))))) (RN (RN (RN (RN (RN (RL (10,26)) (RL (15,27))) (RL (12,26))) (RN (RL (10,8)) (RL (13,37)))) (RN (RN (RN (RL (18,16)) (RL (38,30))) (RL (7,37))) (RN (RL (29,30)) (RL (21,61))))) (RN (RN (RN (RN (RL (56,57)) (RL (28,57))) (RL (45,53))) (RN (RL (2,16)) (RL (3,17)))) (RN (RN (RN (RL (4,37)) (RL (48,17))) (RL (38,37))) (RN (RL (36,0)) (RL (55,61))))))) (RN (RN (RN (RN (RN (RN (RL (48,16)) (RL (13,30))) (RL (56,24))) (RN (RL (10,30)) (RL (13,1)))) (RN (RN (RN (RL (14,30)) (RL (35,53))) (RL (6,0))) (RN (RL (2,26)) (RL (20,30))))) (RN (RN (RN (RN (RL (20,16)) (RL (28,16))) (RL (13,9))) (RN (RL (45,41)) (RL (56,26)))) (RN (RN (RN (RL (39,37)) (RL (44,61))) (RL (20,26))) (RN (RL (14,26)) (RL (48,58)))))) (RN (RN (RN (RN (RN (RL (4,0)) (RL (18,58))) (RL (2,37))) (RN (RL (11,26)) (RL (44,37)))) (RN (RN (RN (RL (36,32)) (RL (43,27))) (RL (20,53))) (RN (RL (18,17)) (RL (35,33))))) (RN (RN (RN (RN (RL (2,32)) (RL (29,57))) (RL (15,31))) (RN (RL (2,33)) (RL (7,30)))) (RN (RN (RN (RL (12,30)) (RL (56,49))) (RL (48,24))) (RN (RL (19,17)) (RL (2,17))))))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_W : TabsP true stop_R stop_T stop_t := ⟨cutsGoodT stop_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def stop_D3 : BTree StP := BL []
theorem stop_I3 : LevelNT true stop_T 3 stop_D3 := levelEmpty
noncomputable def stop_G4x0 : List StP := [([w16,w50,w61,w82,w98],[1,7,4,2,5,58,101,31,33,46,43]),([w15,w31,w50,w82,w90],[1,7,6,2,3,72,122,65,16,62,154,95,33,43]),([w13,w31,w50,w82,w90],[1,7,6,24,2,3,4,55,72,135,33,43,369]),([w15,w31,w62,w82,w90],[1,7,2,44,6,10,72,43]),([w34,w53,0xeeaaffaacc00ff00,w67,w90],[7,99,1,3,8,6,16,62,146,25,32,26]),([w34,w53,0xdd55ff55cc00ff00,w67,w90],[7,30,1,3,8,6,48,149,117,25,32,26])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G4x0_ok : K true stop_T stop_t 3 stop_D3 stop_G4x0 = true := rfl
noncomputable def stop_D4 : BTree StP := (BL stop_G4x0)
theorem stop_I4 : LevelNT true stop_T 4 stop_D4 := (LL stop_B stop_W stop_I3 stop_G4x0_ok)
noncomputable def stop_G5x0 : List StP := [([w16,w28,w61,w82,w87,w98],[23,7,1,4,5,2,10,12,101,18,31,33,0]),([w22,w45,w50,w53,w58,w98],[1,2,4,5,7,6,8,49,31,25,26,18,66,40,53,43,16]),([w45,w50,w53,w58,w67,w98],[1,2,7,6,8,4,5,18,66,40,53,49,31,32,25,16,26]),([w45,w50,w53,0xcf0f0000cf0f0000,w67,w98],[1,2,7,6,8,4,5,18,66,40,53,49,31,32,25,16,26]),([w15,w53,w71,w87,w90],[8,123,7,1,2,6,13,30,12,48,44,142,498,398,497,432])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G5x0_ok : K true stop_T stop_t 4 stop_D4 stop_G5x0 = true := rfl
noncomputable def stop_G5x1 : List StP := [([w15,w31,w53,w75,w82,w90],[6,1,2,10,8,30,3,11,75,50,62,7,34,47,374]),([w15,w31,w53,w67,w75,w90],[8,1,2,6,10,30,121,11,16,50,62,23,7,374]),([w15,w31,w53,w62,w67,w90],[1,2,8,6,10,44,30,16,7,329,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G5x1_ok : K true stop_T stop_t 4 stop_D4 stop_G5x1 = true := rfl
noncomputable def stop_G5x2 : List StP := [([w16,0x2323232300000000,w53,w82,w87,w90],[1,6,2,8,10,4,5,61,49,31,7,34,47,253]),([w15,w31,w63,w82,w87,w90],[8,1,6,44,9,2,10,23,72,3,75,4,0]),([w42,w48,w53,w67,w90,w91],[8,9,1,7,3,6,11,125,77,30,33,81,90,136,25,16,145,26,50,62]),([w45,w53,w67,0xfc30ff00fc30ff00,w90,w98],[7,8,1,2,6,4,5,18,66,49,31,40,53,92,32,16,26]),([w15,w31,w62,w63,w67,w90],[8,6,44,1,2,10,7,48,3,16,4,33,43]),([w53,0xd1d1d1d1f0f0f0f0,w67,w87,w90],[7,13,30,50,2,10,9,1,105,57,6,4,29,398,310])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G5x2_ok : K true stop_T stop_t 4 stop_D4 stop_G5x2 = true := rfl
noncomputable def stop_G5x3 : List StP := [([w16,w50,w53,w61,w67,w98],[1,2,8,4,5,7,6,3,18,65,31,32,16,26,0]),([w45,w50,w53,w61,w67,w98],[1,2,7,6,8,4,5,18,66,40,53,49,31,32,25,16,26]),([w15,w27,w53,w82,w87,w90],[1,30,11,8,2,6,4,72,75,96,10,7,70,34,47,372,373]),([w15,w22,w27,w53,w87,w90],[1,2,8,30,11,6,4,48,23,26,108,96,10,7,43,432]),([w45,w50,w53,w60,w67,w98],[1,2,7,6,8,4,5,18,66,40,53,49,31,32,25,16,26])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G5x3_ok : K true stop_T stop_t 4 stop_D4 stop_G5x3 = true := rfl
noncomputable def stop_G5x4 : List StP := [([w36,w48,w53,w67,w90,w91],[8,6,9,1,7,83,41,24,4,33,81,25,26]),([w15,w53,w67,w69,w87,w90],[8,1,2,30,13,7,88,29,48,105,12,26,6,20,496])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G5x4_ok : K true stop_T stop_t 4 stop_D4 stop_G5x4 = true := rfl
noncomputable def stop_G5x5 : List StP := [([w16,w50,w82,w90,w98],[38,58,5,1,2,4,11,6,15,9,41,196,259,260,0]),([w16,w45,w50,w82,w90,w98],[1,7,6,4,5,2,15,58,25,114,40,53,33,43]),([w31,w45,w58,w82,w87,w90],[4,1,59,7,2,3,22,23,61,66,10,55,6,33]),([w22,w45,w50,w82,w90,w98],[11,1,6,4,5,2,7,25,58,8,70,18,53,33,43]),([w31,w45,w50,w67,w82,w90],[4,1,5,11,3,2,6,7,33,8,70,36,43]),([w15,w31,w50,w53,w67,w90],[1,2,8,6,3,4,7,30,122,65,16,50,95,32,26,209,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G5x5_ok : K true stop_T stop_t 4 stop_D4 stop_G5x5 = true := rfl
noncomputable def stop_G5x6 : List StP := [([w28,w31,w45,w78,w82,w87],[59,23,1,9,2,7,6,4,35,119,61,40,53,18,66,43,33]),([w18,w50,w53,w60,w67,w98],[7,8,4,5,1,9,6,104,18,66,65,49,31,33,63,90,25,16,26]),([0x1155005500000000,w34,w50,w53,w67,w90],[7,8,6,9,41,24,4,99,71,33,63,34,25,26,0]),([w13,w31,w50,w53,w67,w90],[1,8,6,2,24,3,7,4,55,30,48,117,32,26,486,274,0]),([w53,0xddddccddcccccccc,w67,w87,w90,w91],[8,1,6,30,41,3,9,24,7,127,124,160,65,4,63,26,99,236])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G5x6_ok : K true stop_T stop_t 4 stop_D4 stop_G5x6 = true := rfl
noncomputable def stop_G5x7 : List StP := [([w16,w28,w78,w82,w87,w98],[23,58,1,4,9,35,2,7,65,6,101,31,43,33]),([w16,w50,w67,w82,w90,w98],[1,3,4,6,5,11,2,7,33,8,70,36,43]),([w45,w50,w53,w67,w74,w90],[1,2,7,8,4,5,6,28,49,31,40,53,32,26]),([w31,w45,w50,w82,w90],[4,3,1,7,6,59,2,9,11,38,24,21,27,22,191,359,0]),([w15,w28,w31,w82,w87,w90],[1,7,23,2,6,11,3,4,12,72,33,214,0]),([w13,w28,w31,w82,w87,w90],[1,7,23,11,88,3,72,12,2,4,67,10,24,33,0]),([0x22aa00aa00000000,w34,w50,w53,w67,w90],[7,8,6,9,11,3,4,30,77,90,16,50,71,33,63,34,25,26,0]),([w53,0xeeeecceecccccccc,w67,w87,w90,w91],[8,1,6,9,4,77,11,7,58,121,30,26,50,524,236])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G5x7_ok : K true stop_T stop_t 4 stop_D4 stop_G5x7 = true := rfl
noncomputable def stop_D5 : BTree StP := (BN (BN (BN (BN (BL stop_G5x0) (BN (BL stop_G5x1) (BL stop_G5x2))) (BL [])) (BL stop_G5x3)) (BN (BN (BL stop_G5x4) (BN (BL stop_G5x5) (BL stop_G5x6))) (BL stop_G5x7)))
theorem stop_I5 : LevelNT true stop_T 5 stop_D5 := (LN (LN (LN (LN (LL stop_B stop_W stop_I4 stop_G5x0_ok) (LN (LL stop_B stop_W stop_I4 stop_G5x1_ok) (LL stop_B stop_W stop_I4 stop_G5x2_ok))) levelEmpty) (LL stop_B stop_W stop_I4 stop_G5x3_ok)) (LN (LN (LL stop_B stop_W stop_I4 stop_G5x4_ok) (LN (LL stop_B stop_W stop_I4 stop_G5x5_ok) (LL stop_B stop_W stop_I4 stop_G5x6_ok))) (LL stop_B stop_W stop_I4 stop_G5x7_ok)))
noncomputable def stop_G6x0 : List StP := [([w13,w31,w53,w82,w87,w90],[8,6,1,9,11,3,2,4,72,30,57,7,23,12,364,213,187,0]),([w31,w45,w53,w67,w78,w87,w90],[1,2,8,3,4,7,13,5,42,35,16,18,31,12,26,9,6,400]),([w8,w22,w31,w45,w53,w87,w90],[3,1,6,9,11,8,5,7,63,26,102,18,73,33,354,430,191,276]),([0x1155115500000000,w35,w53,w67,w87,w90],[7,8,1,6,9,2,3,30,14,13,41,24,57,20,19,12,4,375,449,450,442]),([w15,w31,w53,w67,w83,w87,w90],[8,9,2,3,14,4,7,13,39,68,30,16,50,1,6,78,228,498]),([w13,w31,w53,w65,w67,w87,w90],[6,8,1,9,3,30,7,13,45,57,20,24,4,48,19,29,63,217])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x0_ok : K true stop_T stop_t 5 stop_D5 stop_G6x0 = true := rfl
noncomputable def stop_G6x1 : List StP := [([w16,w53,w78,w82,w87,w90,w98],[1,4,2,3,23,35,42,8,9,61,31,7,75,12,6,34,26,5,249,257,0]),([w20,w45,w50,w53,w67,w90,w98],[3,5,1,2,7,8,42,35,4,6,107,12,18,31,25,32,16,26,0]),([w23,w45,w50,w53,w67,w90,w98],[11,7,6,4,28,5,3,1,19,9,29,8,73,33,34,90,60,397,0]),([0x3333303000000000,w45,w53,w67,w87,w90],[1,6,2,4,10,3,8,7,86,11,196,213,236])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x1_ok : K true stop_T stop_t 5 stop_D5 stop_G6x1 = true := rfl
noncomputable def stop_G6x2 : List StP := [([w16,w53,w67,w78,w87,w90,w98],[8,1,2,4,3,7,13,42,35,9,18,31,16,12,26,6,5,271]),([w22,w45,w53,w78,w87,w90,w98],[3,1,2,4,8,7,9,35,42,31,23,12,26,18,22,46,16,6,5,164,361]),([w31,w45,w53,w78,w82,w87,w90],[1,3,2,4,5,23,42,8,35,9,59,61,31,7,12,6,34,26,380,298,0]),([w13,w22,w31,w53,w87,w90],[1,6,9,8,2,11,24,30,3,57,7,14,10,19,12,38,22,23,188,431,197,213]),([w13,w22,w31,w53,w67,w87,w90],[1,6,2,10,11,3,30,4,67,13,8,7,84,188,197,310,213]),([w18,w50,w53,w67,w90,w98],[6,19,3,7,4,5,11,28,1,20,15,12,73,38,29,22,191,485,326,208,0]),([w31,w45,w53,w59,w67,w87,w90],[1,2,3,8,6,10,4,5,11,22,87,56,7,12,299,307])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x2_ok : K true stop_T stop_t 5 stop_D5 stop_G6x2 = true := rfl
noncomputable def stop_G6x3 : List StP := [([w28,w45,w53,w61,w67,w87,w98],[3,6,8,1,5,2,10,7,4,12,55,110,18,40,31,32,25,16,294,0]),([w15,w31,w53,w82,w87,w90],[8,6,1,2,11,3,9,44,10,4,12,30,75,7,23,364,371,190,187,276,0]),([w15,w31,w53,w63,w67,w87,w90],[8,1,6,2,10,44,9,494,276,399,0]),([w15,w53,w67,w72,w87,w90],[1,2,6,10,50,7,13,11,4,44,30,57,9,98,8,68,398,276,495,0]),([w31,w45,w53,w71,w87,w90],[24,123,21,3,1,2,6,13,5,12,16,144,15,498,213,413,433,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x3_ok : K true stop_T stop_t 5 stop_D5 stop_G6x3 = true := rfl
noncomputable def stop_G6x4 : List StP := [([w24,w45,w53,w57,w67,w87,w90],[1,2,3,8,6,10,4,7,311,312,275,299]),([w21,w31,w45,w53,w82,w87,w90],[11,1,6,2,10,3,8,4,61,23,34,47,354,213]),([w31,w45,w53,w75,w82,w90],[9,1,2,4,6,3,8,59,24,23,11,7,34,196,213,379,0]),([w43,w53,w82,w87,w90,w98],[6,14,19,17,23,25,3,4,9,1,5,12,24,83,191,184,389,391]),([w26,w31,w45,w67,w82,w87,w90],[5,6,11,13,1,4,3,7,10,17,9,141,23,2,73,8,92,103,33,298]),([w31,w45,w53,w67,w75,w90],[1,6,2,9,4,7,3,8,13,5,17,11,16,24,45,12,213,264,379,363,0]),([0x22aa22aa00000000,w35,w53,w67,w87,w90],[120,44,2,10,1,13,6,3,4,12,14,9,30,236,214]),([w43,w48,w53,w67,w90,w98],[6,3,8,4,5,1,7,11,28,20,37,15,29,12,33,22,454,456,297,455]),([w31,w45,w53,w67,0xfc00fc00ff00ff00,w90],[1,6,2,9,4,7,3,8,13,5,16,11,12,213,236,191])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x4_ok : K true stop_T stop_t 5 stop_D5 stop_G6x4 = true := rfl
noncomputable def stop_G6x5 : List StP := [([w16,w53,0xdcdcdcdcdcdcdcdc,w82,w87,w90,w98],[2,6,4,1,10,15,5,11,75,23,8,100,138,166,169,187,0]),([w16,w26,w82,w87,w90,w98],[5,15,10,9,58,17,14,22,23,4,2,255,256,191,203]),([w16,w53,w75,w82,w90,w98],[3,8,1,2,5,4,6,10,11,15,61,23,7,34,9,196,263,262,265,266]),([w6,w16,w53,w82,w90,w98],[3,5,6,34,4,1,2,10,11,100,23,8,61,33,9,261,266,269,267]),([w16,w53,w67,w75,w90,w98],[8,1,2,6,4,10,11,7,5,13,3,15,45,12,9,18,17,263,264,262,254]),([w22,w45,w53,w75,w90,w98],[11,1,2,6,4,10,8,7,5,3,21,15,12,45,22,9,17,360,264,333]),([w15,w31,w45,w53,w82,w87,w90],[1,6,2,8,10,44,23,3,4,75,7,47,371,190]),([w15,w31,w53,w67,w82,w87,w90],[1,6,2,10,11,3,4,9,30,161,23,13,7,8,398,190,276,399,0]),([w7,w45,w53,w67,w88,w90,w98],[3,5,4,11,7,8,6,2,124,12,82,18,92,71,32,16,34,60,52,0]),([w15,w31,w63,w67,w87,w90],[44,2,6,8,7,10,13,4,1,9,251,494,277,276,0]),([w13,w31,w53,w67,w83,w87,w90],[8,9,2,3,14,30,7,13,57,39,4,24,48,1,6,78,226])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x5_ok : K true stop_T stop_t 5 stop_D5 stop_G6x5 = true := rfl
noncomputable def stop_G6x6 : List StP := [([w31,w45,w53,w57,w67,w87,w90],[1,2,3,8,6,10,4,5,21,129,31,15,275,211,299,307]),([w24,w45,w53,w67,w87,w90],[3,8,1,2,6,10,4,7,5,13,17,19,12,9,24,311,185,299]),([0x3b3b3b3b0a0a0a0a,w45,w53,w67,w87,w90],[2,10,1,5,21,8,6,3,13,17,157,159,9,12,276,322,323,299]),([w31,w41,w45,w53,w82,w87,w90],[1,5,8,23,51,2,4,89,35,37,6,59,11,27,40,3,7,9,34]),([w22,w31,w45,w82,w87,w90],[9,4,3,23,5,11,1,2,6,7,8,10,22,359,213,276,0]),([w26,w31,w45,w82,w87,w90],[7,3,6,59,14,17,9,4,10,21,22,2,364,191]),([w6,w31,w45,w53,w82,w90],[6,3,34,1,2,11,17,23,4,9,10,89,100,140,5,8,59,33,364,299,261]),([w15,w22,w31,w53,w87,w90],[1,2,6,10,8,44,11,4,3,7,14,12,9,30,23,16,68,38,22,214,276,188,0]),([w8,w15,w53,w67,w87,w90],[2,6,1,8,30,7,11,13,9,4,68,19,16,50,98,57,10,251,398,197,190,276]),([w13,w21,w53,w67,w87,w90],[1,6,2,4,10,3,7,30,57,13,8,68,9,16,98,24,213,310,197,190]),([w13,w47,w53,w67,w87,w90],[1,6,7,9,3,13,30,57,2,68,16,8,213,310,500,0]),([w31,0xa2a2a2a2a0a0a0a0,w53,w67,w87,w90],[2,10,1,5,74,3,6,8,17,7,44,14,9,16,12,276,211,407,299]),([0x2a2a2a2a0a0a0a0a,w31,w53,w67,w87,w90],[1,6,8,2,3,14,7,4,10,44,13,21,12,9,30,16,214,236]),([0x22aa22aa00aa00aa,w31,w53,w67,w87,w90],[6,14,68,19,5,10,7,3,1,2,13,21,15,24,12,16,191,163,211,442]),([w31,w43,w53,w67,w87,w90],[6,17,21,14,13,19,3,4,20,5,1,12,16,29,236,191,508]),([w45,w53,w59,w67,w83,w87,w98],[3,8,4,17,46,14,9,69,6,10,2,128,7,26,82,34,52,388]),([w42,w53,w67,w87,w90,w91],[1,7,11,9,20,3,77,8,125,30,4,50,285,394,236,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x6_ok : K true stop_T stop_t 5 stop_D5 stop_G6x6 = true := rfl
noncomputable def stop_G6x7 : List StP := [([w45,w51,w53,w67,w73,w87,w98],[3,8,10,37,4,2,27,7,5,1,53,18,31,55,22,134,152,25,46,16,47,313]),([w31,0xaaaa2222aaaa0000,w53,w67,w87,w90],[1,6,8,2,3,14,7,4,10,17,51,13,64,19,9,16,214,301]),([0x2222aaaa0000aaaa,w31,w53,w67,w87,w90],[1,6,8,2,3,14,7,4,10,5,13,21,15,19,12,9,16,68,214])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x7_ok : K true stop_T stop_t 5 stop_D5 stop_G6x7 = true := rfl
noncomputable def stop_G6x8 : List StP := [([w53,0xeeee00eeeeee00ee,w67,w87,w90,w98],[14,19,97,17,38,3,54,4,1,12,5,15,18,191,232,233,231,199]),([0x2222aaaa00000000,w32,w53,w67,w87,w90],[120,44,2,10,1,13,6,3,4,12,14,9,30,236,214]),([0xaaaa222200000000,w53,w67,w87,w90,w93],[91,44,2,10,1,6,13,12,3,14,9,7,30,236,214]),([w14,w45,w50,w53,w67,w90,w98],[8,5,1,2,51,7,4,6,35,11,64,18,66,40,53,25,32,16,482,0]),([w18,w45,w50,w53,w67,w90,w98],[7,8,6,4,5,1,21,15,9,3,33,63,90,25,16,26,208,397,0]),([w31,w45,w53,w67,0xff003300ff000000,w90],[1,8,2,3,14,10,7,9,4,5,13,39,21,15,16,17,214]),([0x3333ff330000ff00,w45,w53,w67,w87,w90],[1,8,102,3,7,14,4,115,9,5,13,19,21,15,12,16,17,214])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x8_ok : K true stop_T stop_t 5 stop_D5 stop_G6x8 = true := rfl
noncomputable def stop_G6x9 : List StP := [([w22,w28,w45,w53,w58,w87,w98],[3,1,5,2,10,4,6,7,8,47,31,25,12,55,22,18,40,43,16,307,0]),([w22,w27,w31,w45,w53,w87,w90],[3,1,2,8,6,11,5,7,62,23,26,35,10,16,93,18,43,433,434,426,430,191,0]),([w45,w50,w53,w66,w67,w90,w98],[1,7,3,4,107,2,35,42,8,29,6,31,12,20,26,5]),([w34,w45,w53,w67,w87,w90],[27,17,41,15,37,4,13,20,5,3,11,29,12,18,236,191,487]),([w31,w45,0xc0c0f0f0f0f0f0f0,w53,w87,w90],[2,27,1,9,8,5,3,21,13,68,14,12,16,19,276,212,351,377]),([w31,w45,0xcc00ff00ff00ff00,w53,w67,w90],[27,2,4,5,1,15,21,13,20,3,11,12,16,236,191]),([0x3333003300000000,w45,w53,w67,w87,w90],[27,17,21,15,37,4,13,20,5,3,11,29,12,16,236,191,487])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x9_ok : K true stop_T stop_t 5 stop_D5 stop_G6x9 = true := rfl
noncomputable def stop_G6x10 : List StP := [([w45,w53,0xcece0a0acece0a0a,w67,w87,w90,w98],[7,3,8,1,2,4,10,27,21,28,11,31,55,30,15,50,308,309,236]),([w32,w45,w53,w66,w67,w87,w90],[4,7,1,3,13,2,5,42,35,8,29,16,18,31,12,20,26,6]),([w15,w27,w53,w67,w87,w90],[8,1,7,30,14,13,6,2,4,20,12,48,108,96,10,498,373,210,205,398,248,0]),([w15,w52,w53,w67,w87,w90],[44,2,7,1,95,13,10,8,11,88,48,30,14,6,251,214]),([w27,w45,w47,w53,w67,w87,w90],[3,1,62,7,6,13,4,29,20,2,158,35,87,96,10,30,18,105,40,8,299,236])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x10_ok : K true stop_T stop_t 5 stop_D5 stop_G6x10 = true := rfl
noncomputable def stop_G6x11 : List StP := [([w16,w28,w53,w61,w67,w87,w98],[8,1,4,2,10,5,6,7,3,12,55,18,11,31,22,32,16,163,0]),([w27,w31,w45,w53,w82,w87,w90],[3,1,8,2,11,6,5,23,35,10,59,62,93,61,7,34,47,365,376,377,363,191,378,0]),([w28,w45,w53,w58,w67,w87,w98],[3,6,8,1,5,2,10,7,4,55,22,47,18,40,31,32,25,16,60,294,0]),([w12,w32,w45,w53,w67,w87,w90],[5,3,7,29,4,11,13,1,2,22,12,6,16,18,8,20,36]),([w12,w45,w50,w53,w67,w90,w98],[3,29,7,5,4,11,2,1,22,8,12,6,18,25,16,20,36]),([w45,w53,w67,w87,w90,0xffffccffcccccccc],[6,19,86,17,108,4,3,1,37,15,27,5,7,26,421,191])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x11_ok : K true stop_T stop_t 5 stop_D5 stop_G6x11 = true := rfl
noncomputable def stop_G6x12 : List StP := [([w53,0xddddd0d0ddddd0d0,w67,w87,w90,w98],[5,41,31,2,4,1,3,23,10,20,251,270,186,269,278]),([w16,w53,w67,w87,w90,w96],[5,8,7,1,2,10,69,11,6,18,3,285,284,282,236]),([w22,w45,w53,w87,w90,w96],[2,10,1,8,21,11,91,5,49,23,196,283,416]),([0x5555111100000000,w53,w67,w87,w90,w93],[69,24,83,9,2,20,7,3,30,14,13,19,12,57,4,236,375,480]),([w36,w53,w67,w87,w90,w91],[41,83,6,8,9,13,30,24,1,3,57,14,4,26,222,421,525,236,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x12_ok : K true stop_T stop_t 5 stop_D5 stop_G6x12 = true := rfl
noncomputable def stop_G6x13 : List StP := [([w16,w53,w67,w86,w90,w98],[5,2,10,13,41,8,17,11,1,20,3,39,18,24,281,191,280]),([w22,w45,w53,w86,w90,w98],[5,2,10,21,69,11,17,8,1,60,39,24,281,189,191]),([w12,w26,w45,w53,w67,w83,w98],[3,1,10,5,2,7,14,4,9,8,82,46,26,71,34,17,18,25,16]),([0x1111555500000000,w32,w53,w67,w87,w90],[41,24,9,2,1,13,20,3,14,30,19,12,4,236,214]),([w12,w31,w45,w53,w67,w83,w87],[3,5,7,14,9,8,13,17,4,2,20,46,26,82,16,18,36,34,85,504])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x13_ok : K true stop_T stop_t 5 stop_D5 stop_G6x13 = true := rfl
noncomputable def stop_G6x14 : List StP := [([w12,w16,w31,w53,w67,w87,w90],[29,3,5,4,7,11,13,1,2,22,12,6,18,16,8,20,36]),([w12,w22,w31,w45,w53,w87,w90],[3,1,2,5,4,11,7,22,8,12,6,13,10,36,16,18]),([w12,w35,w45,w53,w67,w87,w90],[5,3,7,29,4,11,13,1,2,22,12,6,16,18,8,20,36]),([w31,w45,w53,w67,w69,w87,w90],[8,1,3,2,5,7,11,13,35,29,16,62,18,12,26,6,20,413,0]),([w45,0xccccc0c0fffff0f0,w53,w67,w87,w90],[1,95,7,4,20,2,3,12,13,14,5,62,17,39,213,214]),([w31,w44,w53,w67,w87,w90],[1,6,2,9,4,7,3,8,13,14,5,17,16,213,276,502])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x14_ok : K true stop_T stop_t 5 stop_D5 stop_G6x14 = true := rfl
noncomputable def stop_G6x15 : List StP := [([w22,w45,w53,w87,w90,0xffff303000000000],[2,10,1,8,21,11,91,5,49,23,196,283,421]),([w12,w15,w31,w53,w67,w87,w90],[29,8,2,20,10,3,11,4,7,1,22,12,6,30,16,50,13,36,398,287]),([w45,w53,w67,w83,w87,w96],[28,5,3,8,13,14,10,2,6,39,52,285,515,326,229,498])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x15_ok : K true stop_T stop_t 5 stop_D5 stop_G6x15 = true := rfl
noncomputable def stop_G6x16 : List StP := [([w22,w45,w50,w53,w90,w98],[19,3,1,2,5,4,7,6,11,15,21,25,27,9,196,428,0]),([w31,w45,w50,w53,w67,w90],[6,19,4,5,3,1,2,11,7,20,24,9,21,15,27,12,16,22,191,321,0]),([w15,w28,w31,w53,w67,w87,w90],[1,8,2,6,3,11,4,12,7,30,22,16,214,210,273,399,0]),([w31,w45,w55,w67,w87,w90],[2,5,3,7,13,11,32,251,196,276])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x16_ok : K true stop_T stop_t 5 stop_D5 stop_G6x16 = true := rfl
noncomputable def stop_G6x17 : List StP := [([w16,w28,w67,w82,w87,w90,w98],[11,1,4,5,3,2,13,7,6,23,10,8,70,36,33,43,257,0]),([w16,w28,w45,w82,w87,w90,w98],[7,1,4,5,2,23,6,15,25,12,58,114,119,10,40,53,33,166,0]),([w45,w51,w53,w67,w74,w87,w90],[3,8,4,1,2,7,10,28,5,31,55,22,6,46,47,185,315,167,316,236]),([w22,w28,w45,w82,w87,w90,w98],[11,1,4,5,3,2,7,25,6,23,8,70,22,10,33,43,356,357,358,0]),([w28,w31,w45,w82,w87,w90],[38,59,3,1,4,2,23,11,6,24,21,89,10,27,196,214,298,261,0]),([w31,w45,w53,w58,w67,w87,w90],[1,2,3,8,4,5,7,11,22,16,18,12,6,10,47,309,0]),([w31,0x3f3f00000f0f0000,w45,w53,w67,w87,w90],[1,2,3,8,5,4,7,11,22,16,12,6,18,13,20,36,351])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x17_ok : K true stop_T stop_t 5 stop_D5 stop_G6x17 = true := rfl
noncomputable def stop_G6x18 : List StP := [([w45,w49,w53,w67,w90,w98],[6,76,3,7,4,5,1,2,11,28,12,27,9,20,24,22,191,343]),([w53,0xeeeecceeeeeeccee,w67,w87,w90,w98],[6,14,19,17,18,9,4,54,3,1,20,15,12,7,5,29,191,522,230,181])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x18_ok : K true stop_T stop_t 5 stop_D5 stop_G6x18 = true := rfl
noncomputable def stop_G6x19 : List StP := [([w53,w58,w64,w67,w87,w90,w98],[8,5,2,1,3,18,4,11,56,7,58,48,12,6,67,10,47,200]),([w50,w53,w64,w67,w90,w98],[6,19,3,5,4,2,18,11,1,9,94,20,15,12,24,7,56,191,208,168,209]),([w16,w53,w67,0xff002200ff002200,w90,w98],[14,10,76,17,7,3,4,13,9,1,2,12,5,18,191,244,243]),([w16,w53,w61,w82,w87,w90,w98],[1,4,2,8,5,23,12,3,10,58,11,31,55,7,75,6,34,249,166,0]),([w45,w53,w61,w82,w87,w90,w98],[3,1,4,2,8,23,25,5,12,11,31,10,55,7,6,34,293]),([w45,w50,w53,w67,w82,w90,w98],[1,3,4,6,2,5,11,28,9,25,7,8,60,36,333,396,0]),([w45,w50,w53,w67,w77,w90,w98],[7,11,4,6,28,5,29,3,2,9,19,63,1,8,60]),([w13,w28,w31,w53,w67,w87,w90],[1,8,6,2,3,11,30,88,12,7,4,67,22,10,48,24,32,273,488,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x19_ok : K true stop_T stop_t 5 stop_D5 stop_G6x19 = true := rfl
noncomputable def stop_G6x20 : List StP := [([w31,w53,w64,w66,w67,w87,w90],[1,4,3,18,54,5,2,42,35,8,29,48,7,31,67,12,20,26,6]),([w16,w53,w67,w87,w90,0xffff222200000000],[2,10,44,69,11,1,6,4,5,13,18,42,196,236]),([w31,w45,w53,w66,w82,w87,w90],[1,3,4,9,6,35,13,42,2,8,59,54,31,23,7,12,81,103,36,34,298]),([w5,w12,w45,w48,w53,w67,w98],[3,5,20,85,7,8,2,9,4,1,6,34,65,46,26,112,18,31,130,150,25,16]),([w34,w45,w50,w53,w67,w90],[6,19,4,5,7,3,11,28,1,20,24,9,37,15,27,12,102,38,29,22,191,321,326,0]),([w13,w31,w53,w66,w67,w87,w90],[1,8,6,2,3,30,7,13,42,88,24,29,4,67,48,12,20,26,220]),([w31,w45,w53,w67,w86,w90],[2,24,21,3,4,5,11,1,13,16,20,9,251,191]),([w5,w12,w31,w45,w53,w67,w87],[3,5,7,8,1,20,4,9,38,19,6,115,133,2,65,46,26,52,16,143,18,31,112,13])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x20_ok : K true stop_T stop_t 5 stop_D5 stop_G6x20 = true := rfl
noncomputable def stop_G6x21 : List StP := [([w53,w64,w67,w87,w90,w91],[6,14,19,17,18,9,4,54,3,1,20,5,77,15,12,24,191,236,237]),([w16,w53,w67,w87,w90,w91],[15,5,7,9,14,13,3,4,20,41,12,24,18,290,191,236]),([w45,w53,0xcece0000cece0000,w67,w87,w90,w98],[7,3,8,1,2,4,64,5,10,11,31,55,25,16,51,6,47,308,309,236]),([w45,w53,w82,w87,w90,w91],[6,19,23,17,25,14,4,27,9,15,1,37,7,394,191]),([w22,w31,w45,w53,w58,w87,w90],[1,2,3,4,5,11,7,22,8,12,10,47,16,18,6,0]),([w22,w45,w53,w87,w90,w91],[21,3,5,19,14,23,26,285,421,191]),([w45,w48,w53,w67,w90,w91],[6,3,8,4,5,1,7,11,28,20,37,15,27,29,9,83,12,24,33,22,458,297,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x21_ok : K true stop_T stop_t 5 stop_D5 stop_G6x21 = true := rfl
noncomputable def stop_G6x22 : List StP := [([w16,w28,w82,w87,w90,w98],[38,58,5,1,2,4,23,11,6,15,41,10,196,258,166,257,261,0]),([w28,w45,w53,w78,w82,w87,w98],[3,1,5,9,6,2,8,4,25,65,23,26,82,35,40,31,70,7,12,34,170,0]),([w28,w45,w53,w67,w78,w87,w98],[3,8,6,1,5,2,9,7,4,65,46,26,82,35,18,31,40,25,32,16,60,294]),([w7,w45,w50,w53,w67,w90,w98],[3,5,1,2,4,11,7,8,6,22,12,9,18,25,32,16,60,173]),([w50,w53,0xeeaaffaaeeaaffaa,w67,w90,w98],[6,19,5,4,7,3,28,11,104,73,12,9,20,24,1,22,191,208,484]),([w31,w45,w53,w67,w80,w87,w90],[1,2,8,3,9,6,4,35,42,13,139,54,26,298,170])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x22_ok : K true stop_T stop_t 5 stop_D5 stop_G6x22 = true := rfl
noncomputable def stop_G6x23 : List StP := [([0x3131000031310000,w45,w53,w67,w87,w90,w98],[3,8,1,5,2,4,7,42,12,22,10,18,31,25,110,32,16,174,178]),([w22,w45,w53,0xff003000ff003000,w90,w98],[39,10,14,17,7,3,4,69,15,1,2,9,5,24,21,23,191,420,335])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x23_ok : K true stop_T stop_t 5 stop_D5 stop_G6x23 = true := rfl
noncomputable def stop_G6x24 : List StP := [([w22,w53,w58,w64,w87,w90,w98],[5,2,1,3,4,11,18,56,58,12,8,10,47,7,48,6,67]),([w16,w50,w53,w67,w90,w98],[19,1,3,2,5,4,7,6,11,15,18,9,20,196,274,208,0]),([w16,w45,w50,w53,w67,w90,w98],[1,2,8,6,4,5,15,7,3,32,16,26,208,297,0]),([w39,w45,w50,w53,w67,w90,w98],[1,2,7,6,28,4,5,80,3,15,49,8,11,32]),([w9,w45,w50,w53,w67,w90,w98],[1,7,6,5,2,4,28,27,37,21,8,11,15,3,31,32,26,321,0]),([w41,w45,w50,w53,w67,w90,w98],[1,7,8,5,2,64,51,4,37,35,11,27,40,6,3,25,16]),([w45,w53,w58,w82,w87,w90,w98],[3,1,4,2,8,25,5,11,10,23,7,148,12,6,34,47,184,355,164,0]),([w45,w50,w53,w82,w90,w98],[6,19,3,4,5,1,2,11,25,9,15,27,12,24,7,106,191,368,173,0]),([w45,w56,w82,w87,w90,w98],[6,38,14,17,23,25,3,4,9,1,15,27,5,12,24,191,393,392,171]),([w22,w45,w50,w53,w67,w90,w98],[11,1,2,6,4,5,3,7,28,8,18,84,43,16,60,36,297,0]),([w45,0xcc00fc00cc00fc00,w53,w67,w90,w98],[6,3,8,1,4,5,2,7,11,28,20,15,27,22,12,191,518])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x24_ok : K true stop_T stop_t 5 stop_D5 stop_G6x24 = true := rfl
noncomputable def stop_G6x25 : List StP := [([0x2222ff222222ff22,w53,w67,w87,w90,w98],[14,156,19,17,7,3,4,13,9,1,104,12,5,38,191,289]),([w28,w45,w53,w67,w74,w87,w90],[3,8,5,1,2,4,42,12,7,28,22,10,31,6,32,317,0]),([w28,w31,w45,w67,w82,w87,w90],[5,1,4,11,3,2,13,7,6,23,10,8,70,36,33,43,298,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x25_ok : K true stop_T stop_t 5 stop_D5 stop_G6x25 = true := rfl
noncomputable def stop_D6 : BTree StP := (BN (BN (BN (BN (BN (BN (BL stop_G6x0) (BL stop_G6x1)) (BL stop_G6x2)) (BN (BN (BL stop_G6x3) (BL stop_G6x4)) (BN (BL stop_G6x5) (BL stop_G6x6)))) (BL stop_G6x7)) (BN (BN (BL stop_G6x8) (BL stop_G6x9)) (BN (BL stop_G6x10) (BL stop_G6x11)))) (BN (BN (BN (BN (BL stop_G6x12) (BL stop_G6x13)) (BN (BL stop_G6x14) (BL stop_G6x15))) (BN (BN (BL stop_G6x16) (BL stop_G6x17)) (BN (BL stop_G6x18) (BL stop_G6x19)))) (BN (BL stop_G6x20) (BN (BN (BL stop_G6x21) (BL stop_G6x22)) (BN (BN (BL stop_G6x23) (BL stop_G6x24)) (BL stop_G6x25))))))
theorem stop_I6 : LevelNT true stop_T 6 stop_D6 := (LN (LN (LN (LN (LN (LN (LL stop_B stop_W stop_I5 stop_G6x0_ok) (LL stop_B stop_W stop_I5 stop_G6x1_ok)) (LL stop_B stop_W stop_I5 stop_G6x2_ok)) (LN (LN (LL stop_B stop_W stop_I5 stop_G6x3_ok) (LL stop_B stop_W stop_I5 stop_G6x4_ok)) (LN (LL stop_B stop_W stop_I5 stop_G6x5_ok) (LL stop_B stop_W stop_I5 stop_G6x6_ok)))) (LL stop_B stop_W stop_I5 stop_G6x7_ok)) (LN (LN (LL stop_B stop_W stop_I5 stop_G6x8_ok) (LL stop_B stop_W stop_I5 stop_G6x9_ok)) (LN (LL stop_B stop_W stop_I5 stop_G6x10_ok) (LL stop_B stop_W stop_I5 stop_G6x11_ok)))) (LN (LN (LN (LN (LL stop_B stop_W stop_I5 stop_G6x12_ok) (LL stop_B stop_W stop_I5 stop_G6x13_ok)) (LN (LL stop_B stop_W stop_I5 stop_G6x14_ok) (LL stop_B stop_W stop_I5 stop_G6x15_ok))) (LN (LN (LL stop_B stop_W stop_I5 stop_G6x16_ok) (LL stop_B stop_W stop_I5 stop_G6x17_ok)) (LN (LL stop_B stop_W stop_I5 stop_G6x18_ok) (LL stop_B stop_W stop_I5 stop_G6x19_ok)))) (LN (LL stop_B stop_W stop_I5 stop_G6x20_ok) (LN (LN (LL stop_B stop_W stop_I5 stop_G6x21_ok) (LL stop_B stop_W stop_I5 stop_G6x22_ok)) (LN (LN (LL stop_B stop_W stop_I5 stop_G6x23_ok) (LL stop_B stop_W stop_I5 stop_G6x24_ok)) (LL stop_B stop_W stop_I5 stop_G6x25_ok))))))
noncomputable def stop_G7x0 : List StP := [([w5,w53,w64,w67,w87,w90,w98],[19,14,17,18,9,3,54,4,1,12,113,5,2,6,7,52,191,238,231,233,199,193,0]),([w5,w16,w53,w67,w87,w90,w98],[19,7,5,14,3,13,38,4,12,2,18,270,191,234,0]),([w40,w45,w53,w67,w83,w90,w98],[17,79,76,13,39,2,5,3,11,14,78,73,52,281,191,336,175,174]),([w5,w45,w53,w82,w87,w90,w98],[19,23,25,5,1,9,15,37,4,3,2,6,7,26,52,191,366,395,166,252,164,390,0]),([w5,w22,w45,w53,w87,w90,w98],[19,14,17,7,9,3,38,5,12,4,21,22,2,23,191,173,437,438,184,169,0]),([w5,w45,w48,w53,w67,w90,w98],[19,3,5,7,1,4,28,2,11,9,37,15,29,71,6,38,52,297,457,459,332,321,333,455,0]),([w26,w45,w53,w67,w83,w90,w98],[14,17,39,7,9,2,3,4,28,1,15,5,22,71,78,37,116,29,52,191,466,326,464,335,465,467,0]),([w13,w31,w53,w67,w87,w90],[8,1,6,9,2,11,30,7,13,57,3,20,24,67,48,364,183,251,163,213,211,0]),([w31,w45,w53,w67,w72,w87,w90],[1,6,2,3,14,7,24,5,13,10,44,17,21,9,86,50,4,214,251,276,183,191,300,0]),([w45,w53,w65,w67,w83,w90,w98],[45,17,7,8,9,13,2,4,1,3,11,12,21,15,5,37,34,78,137,52,191,512,335,511,175,464,513])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x0_ok : K true stop_T stop_t 6 stop_D6 stop_G7x0 = true := rfl
noncomputable def stop_G7x1 : List StP := [([w45,w53,w78,w82,w87,w90,w98],[3,4,25,2,23,1,8,9,17,14,19,5,7,12,97,366,189,383,191,171,295,0]),([w4,w45,w53,w82,w87,w90,w98],[3,1,5,2,23,25,4,39,9,51,8,22,196,167,384,385,252]),([w31,w45,w53,w67,w83,w87,w90],[17,14,7,39,9,13,4,3,2,24,21,15,5,16,1,196,300,498,506,505,214,299,298,0]),([w30,w45,w53,w67,w87,w90,w98],[1,2,3,6,10,12,5,7,4,21,51,196,167,433,181,186,307,0]),([w45,w53,w59,w67,w87,w90,w98],[5,2,3,8,6,64,10,1,69,14,17,286,189,439,307,178,174,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x1_ok : K true stop_T stop_t 6 stop_D6 stop_G7x1 = true := rfl
noncomputable def stop_G7x2 : List StP := [([w53,w64,w67,w83,w87,w90,w98],[14,39,17,18,9,54,15,4,2,3,5,7,1,191,228,227,198,229,193]),([w16,w53,w67,w83,w87,w90,w98],[17,14,7,39,13,5,15,3,18,1,270,191,226]),([w45,w53,w82,w83,w87,w90,w98],[3,8,5,23,25,4,11,9,15,24,2,7,1,6,78,261,191,387,386,173,388]),([w45,w53,w67,w78,w87,w90,w98],[7,3,4,2,1,8,9,14,13,5,12,19,97,17,366,189,383,318,349,178,174,0]),([w45,w53,w67,w82,w83,w87,w90,w98],[11,4,13,17,28,9,2,3,14,5,1,173,388,191,295,405]),([w22,w45,w53,w83,w87,w90,w98],[39,14,17,7,9,69,3,15,4,5,21,23,1,191,173,436,435,424]),([w8,w31,w45,w53,w67,w87,w90],[2,3,6,21,15,1,9,14,13,5,19,4,24,86,62,17,251,213,307,300,191,170,0]),([w5,w31,w45,w53,w67,w87,w90],[38,17,19,14,3,4,21,5,13,2,6,16,1,9,29,52,251,191,183,299,298,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x2_ok : K true stop_T stop_t 6 stop_D6 stop_G7x2 = true := rfl
noncomputable def stop_G7x3 : List StP := [([0x7777777700000000,w45,w53,w67,w87,w90],[5,2,10,21,15,6,1,13,4,3,11,12,184,168,185,164]),([w45,w53,w67,w74,w87,w90],[5,2,10,21,15,6,1,13,3,45,184,168,185,250,315,167,0]),([0x55ff000055ff0000,w45,w53,w67,w87,w90,w98],[22,8,3,5,2,1,4,41,27,13,10,24,11,6,196,325,181]),([0x3f3f3f3f00000000,w45,w53,w67,w87,w90],[5,2,10,21,13,3,4,1,8,11,12,184,173,353,164]),([w35,w45,w53,w67,w87,w90],[4,3,7,8,1,2,6,10,5,15,41,24,21,13,19,9,164,359,326,236,449,214,0]),([w15,w31,w53,w67,w87,w90],[8,1,2,6,10,44,11,7,3,4,13,9,16,499,251,364,211,163,183,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x3_ok : K true stop_T stop_t 6 stop_D6 stop_G7x3 = true := rfl
noncomputable def stop_G7x4 : List StP := [([w31,w53,w64,w67,w87,w90],[8,1,6,9,2,4,5,3,18,14,10,54,24,48,7,183,164,216,215,191,213,211,163,214,0]),([w16,w31,w45,w53,w67,w87,w90],[2,15,6,10,4,1,17,7,13,19,16,9,251,183,164,277,298,299]),([w9,w31,w45,w53,w67,w87,w90],[21,2,6,37,5,24,3,13,10,27,11,4,16,251,277,183,164,302,299,276,0]),([w0,w31,w45,w53,w67,w87,w90],[2,21,5,15,1,4,13,3,27,11,16,6,42,53,20,196,236,299,298]),([w31,w45,w53,w82,w87,w90],[3,1,6,9,2,8,5,23,4,14,19,24,17,15,59,61,7,196,213,164,214,363,170,0]),([w22,w31,w45,w53,w67,w87,w90],[3,10,5,1,2,6,4,7,11,13,16,18,22,359,164,276,307,196,170,214,0]),([w26,w31,w45,w53,w67,w87,w90],[8,6,3,5,14,1,7,10,17,4,21,15,12,38,2,16,33,22,364,191,0]),([w28,w45,w50,w53,w67,w90,w98],[19,3,5,1,2,7,4,28,6,11,15,22,9,27,32,20,196,321,208,483,0]),([w31,0x88888888aaaaaaaa,w45,w53,w67,w87,w90],[37,27,15,21,2,13,12,5,30,16,276,214,277,212,163]),([w21,w31,w45,w53,w67,w87,w90],[3,2,10,6,1,8,5,24,4,16,50,18,23,251,359,170,307,212,0]),([0x3300330000000000,w31,w45,w53,w67,w87,w90],[14,155,10,21,6,13,3,4,5,2,16,251,191,300,463,298,299]),([w11,w31,w45,w53,w67,w87,w90],[10,5,3,21,14,20,29,2,68,13,19,1,16,8,34,499,213,501]),([w43,w53,w67,w87,w90,w98],[5,21,8,3,9,11,1,6,23,184,342,175,507,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x4_ok : K true stop_T stop_t 6 stop_D6 stop_G7x4 = true := rfl
noncomputable def stop_G7x5 : List StP := [([w45,w53,0xf8f8f8f8f8f8f8f8,w87,w90,w98],[15,5,7,27,9,89,3,14,1,4,2,12,168,165,164,167]),([0x7070707070707070,w45,w53,w87,w90,w98],[3,5,7,20,9,1,2,13,4,8,11,12,173,169,172,164]),([w53,w64,w82,w87,w90,w98],[9,4,6,1,8,11,61,58,2,3,14,19,23,18,5,12,17,189,190,164,191,192]),([w22,w53,w64,w87,w90,w98],[1,6,8,9,2,18,3,10,14,4,5,56,7,188,169,196,194,189,164,193,0]),([w22,w53,w64,w67,w87,w90,w98],[5,10,3,1,2,6,18,4,77,11,56,8,7,195,189,188,164,199,0]),([w26,w53,w64,w67,w87,w90,w98],[14,19,6,17,10,3,18,4,94,5,15,9,12,24,113,2,7,1,131,56,191,203,201,204]),([w53,w64,w65,w67,w87,w90,w98],[10,45,17,18,9,54,4,8,1,11,15,7,6,19,29,63,196,219,218,193]),([w16,w53,w82,w87,w90,w98],[1,6,8,2,9,3,14,23,5,15,10,4,61,7,19,187,196,255,164,166,184,269,0]),([w16,w53,w67,w82,w87,w90,w98],[5,10,1,2,6,11,13,4,162,9,54,3,270,269,164,187,241,0]),([w16,w22,w53,w87,w90,w98],[2,10,5,1,7,8,11,17,3,22,9,18,23,12,184,197,164,268,191]),([w16,w26,w53,w67,w87,w90,w98],[10,17,14,19,6,7,3,18,5,2,22,12,270,191,272,203,0]),([w16,w45,w53,w82,w87,w90,w98],[5,10,15,1,2,6,23,4,127,12,7,24,255,189,164,187,296,0]),([w45,w53,w57,w67,w87,w90,w98],[3,8,1,2,6,4,10,21,45,79,64,9,5,19,12,17,169,306,167,181,178,174,175,0]),([w45,w53,0xeecceecceecceecc,w67,w87,w90,w98],[6,8,4,5,79,10,1,3,74,11,153,12,24,73,109,2,191,325,181,324]),([w40,w45,w53,w82,w87,w90,w98],[9,23,27,76,1,89,8,14,17,4,7,25,196,189,328]),([w40,w45,w48,w53,w67,w90,w98],[76,7,5,3,1,28,2,6,4,10,24,11,29,83,67,109,17,33,326,331,330,334,333]),([w41,w45,w53,w82,w87,w90,w98],[4,23,1,8,6,25,2,51,3,9,19,17,11,27,40,7,24,222,252,339,340,0]),([w0,w45,w53,w82,w87,w90,w98],[23,25,1,15,2,5,24,3,6,4,7,19,196,189,346]),([0x2a2a2a2a2a2a2a2a,w53,w67,w87,w90,w98],[3,5,7,10,6,1,2,13,18,8,11,4,12,173,164,181,347]),([w22,w45,w82,w87,w90,w98],[2,10,5,21,3,9,4,23,11,1,25,22,184,173,354,167]),([w22,w45,w53,w82,w87,w90,w98],[11,1,6,4,2,10,5,3,9,189,173,354,164,304,296,184,0]),([w26,w45,w53,w82,w87,w90,w98],[14,19,6,17,10,25,4,3,9,5,15,12,24,23,2,1,7,92,106,191,203,362,255,173,0]),([w45,w53,w75,w82,w90,w98],[4,9,23,1,6,25,2,3,8,45,11,5,7,34,17,189,379,196,295,0]),([w45,w53,w75,w82,w87,w90,w98],[9,23,6,45,25,17,8,11,4,7,19,196,189,379,295]),([w6,w45,w53,w82,w90,w98],[4,9,1,23,2,25,3,6,5,11,8,34,33,189,261,381,295,382,0]),([w26,w45,w53,w67,w82,w87,w90,w98],[3,6,5,14,10,1,28,9,17,4,2,8,81,103,270,167,178,0]),([w45,w53,w65,w82,w87,w90,w98],[9,13,25,45,6,17,8,10,11,4,7,19,196,189,401,295]),([w45,w53,w67,w75,w90,w98],[7,1,6,4,13,2,9,3,8,11,45,5,17,189,379,196,295,0]),([w45,w53,w67,w75,w87,w90,w98],[6,7,45,17,13,8,11,4,19,191,189,379,326,295]),([0xa2a2a2a2a2a2a2a2,w53,w67,w87,w90,w98],[15,5,7,80,9,3,74,14,1,4,2,12,168,407,164,167]),([w45,w53,w67,0xf300f300f300f300,w87,w90,w98],[19,14,13,17,6,10,21,4,1,3,15,9,326,164,408,410,181,186]),([w22,w26,w45,w53,w87,w90,w98],[19,6,14,17,10,7,3,4,21,15,25,12,5,2,22,191,173,425,203]),([w19,w53,w67,w87,w90,w98],[2,10,5,21,8,6,1,13,3,11,4,12,184,239,442,164]),([w45,w53,w76,w87,w90,w98],[3,4,9,27,7,8,11,5,21,81,2,15,23,12,295,445,164,167,255,444]),([0x30f030f030f030f0,w45,w53,w87,w90,w98],[28,2,10,5,11,6,3,1,22,8,12,4,184,382,446,164]),([w45,w48,w53,w65,w67,w90,w98],[3,7,8,5,1,2,28,6,4,10,11,37,15,45,33,81,126,34,17,326,264,451,333,332,379]),([w14,w28,w45,w53,w67,w87,w90,w98],[8,1,5,51,2,4,3,7,35,6,22,9,18,25,32,16,196,341,397,168,0]),([w15,w31,w45,w53,w67,w87,w90],[44,2,6,10,21,1,13,3,16,251,277,183,276,211,163,0]),([w45,w53,w67,0xfcccfcccfcccfccc,w87,w90,w98],[45,6,17,13,1,8,4,10,9,74,15,37,126,63,2,196,171,509,379,186,181])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x5_ok : K true stop_T stop_t 6 stop_D6 stop_G7x5 = true := rfl
noncomputable def stop_G7x6 : List StP := [([w16,w31,w53,w67,w87,w90],[8,1,2,6,10,4,3,5,14,7,15,24,13,9,18,16,251,164,277,276,191,163,183,214,0]),([w31,w39,w45,w53,w67,w87,w90],[1,6,4,7,2,9,11,74,5,17,16,3,15,49,213,298,275,303]),([w31,w40,w45,w53,w67,w87,w90],[17,10,79,76,4,6,1,13,3,16,14,7,37,11,73,29,251,191,299,298]),([w31,w41,w45,w53,w67,w87,w90],[24,2,35,7,13,6,9,1,3,16,17,11,27,40,19,216,276,338,0]),([w31,w45,w53,w67,w82,w87,w90],[9,1,4,2,3,6,14,13,5,17,86,7,213,164,196,170,363,214,307,300,0]),([w45,w53,w67,0xf3f3f3f300000000,w87,w90],[7,1,6,11,2,4,5,3,8,9,18,13,12,416,164,417,415,276,191]),([w22,w31,w45,w53,w87,w90],[11,1,2,6,10,19,5,7,3,4,24,9,23,16,18,22,196,359,164,431,276,307,214,0]),([w31,w45,w47,w53,w67,w87,w90],[29,20,3,14,13,2,21,4,5,16,24,62,8,276,214,359,251,183,0]),([w31,w45,0xcc00cc00ff00ff00,w53,w67,w87,w90],[21,15,3,14,9,13,10,4,2,12,5,17,16,118,1,498,214,191,183,0]),([w31,w45,w53,w65,w67,w87,w90],[10,17,45,13,21,8,1,6,16,24,11,19,29,63,9,196,276,409,214,236,300,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x6_ok : K true stop_T stop_t 6 stop_D6 stop_G7x6 = true := rfl
noncomputable def stop_G7x7 : List StP := [([w28,w45,w53,w66,w67,w87,w90,w98],[3,1,5,8,7,2,4,11,9,18,6,16,12,20,60,366,171,489,0]),([w12,w28,w45,w53,w67,w87,w90,w98],[3,29,5,4,11,7,8,2,12,6,10,18,25,20,16,36,304,167,490,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x7_ok : K true stop_T stop_t 6 stop_D6 stop_G7x7 = true := rfl
noncomputable def stop_G7x8 : List StP := [([0x3030f0f03030f0f0,w45,w53,w87,w90,w98],[28,2,10,5,3,6,1,22,8,11,12,4,184,173,309,164]),([w12,w45,w51,w53,w67,w87,w90,w98],[3,29,5,2,7,8,12,9,4,18,20,25,10,16,47,304,167,452,184,453,0]),([w45,w53,0xf0f03030f0f03030,w87,w90,w98],[5,2,10,21,1,8,3,14,13,19,9,17,184,478,175,164]),([w20,w28,w45,w53,w67,w87,w90,w98],[3,1,5,8,2,42,35,7,4,6,22,9,18,31,25,32,16,196,366,397,173,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x8_ok : K true stop_T stop_t 6 stop_D6 stop_G7x8 = true := rfl
noncomputable def stop_G7x9 : List StP := [([0x3f3f00003f3f0000,w45,w53,w67,w87,w90,w98],[3,5,28,22,4,8,11,29,20,2,12,1,80,15,173,164,352,181,186]),([w45,w51,w53,w66,w67,w87,w90,w98],[3,1,4,2,7,8,5,18,31,6,9,16,12,10,26,366,184,221,412,0]),([w27,w31,w45,w53,w67,w87,w90],[3,24,1,21,2,27,13,11,5,20,12,35,10,16,93,498,177,378,301,299,298,300,318,319,212,0]),([w31,w45,w53,w67,w87,w90,0xffff3333ffff0000],[8,1,2,3,7,14,10,9,13,4,17,21,15,19,12,87,93,5,6,214,301,183,300,275,298,299,191,0]),([0x0000333300000000,w31,w45,w53,w67,w87,w90],[2,3,24,1,21,13,11,4,35,5,10,87,6,111,20,196,236,319,299,298]),([w31,w45,w52,w53,w67,w87,w90],[2,24,21,3,14,1,13,5,10,9,19,35,16,111,6,251,214,183,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x9_ok : K true stop_T stop_t 6 stop_D6 stop_G7x9 = true := rfl
noncomputable def stop_G7x10 : List StP := [([w53,w64,w66,w67,w87,w90,w98],[18,4,2,3,1,9,8,6,77,54,42,14,17,7,12,20,26,222,193,223,220,0]),([w45,w53,w66,w82,w87,w90,w98],[3,4,25,2,13,1,8,6,9,17,14,19,12,36,24,366,184,189,402,0]),([w45,w53,w67,w87,w90,w93],[7,3,8,5,2,1,4,14,10,91,13,15,24,9,175,164,236,481,191,245,214,0]),([w31,w45,w53,w67,w87,w90,w97],[21,2,5,3,4,1,16,11,26,8,6,251,196,213,183,300,0]),([w45,w53,w67,w86,w90,w98],[7,1,4,9,20,3,8,13,14,2,39,17,189,503,175,191,0]),([w45,w53,w67,w87,w90,w96],[7,1,6,4,11,2,8,10,189,416,175,517,326,0]),([w12,w45,w53,w67,w83,w87,w98],[5,21,20,10,9,3,14,41,2,13,17,46,26,4,8,19,85,270,229,520,175,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x10_ok : K true stop_T stop_t 6 stop_D6 stop_G7x10 = true := rfl
noncomputable def stop_G7x11 : List StP := [([w3,w53,w64,w67,w87,w90,w98],[3,1,5,2,18,4,94,12,9,14,6,8,20,7,36,196,224,225,193]),([w12,w16,w53,w67,w87,w90,w98],[5,2,7,3,14,29,8,20,41,10,12,18,286,269,270,288,287,0]),([w3,w45,w53,w82,w87,w90,w98],[3,1,5,2,23,28,4,39,6,11,9,51,8,27,7,196,403,167,166,252]),([w12,w22,w45,w53,w87,w90,w98],[3,5,2,7,29,36,10,41,12,4,304,189,173,441,184,0]),([w3,w31,w45,w53,w67,w87,w90],[2,5,3,21,13,8,20,4,16,36,196,251,298,164,0]),([w12,w31,w45,w53,w67,w87,w90],[1,4,22,20,2,3,8,10,14,5,7,17,13,12,6,16,24,19,36,213,214,453,236,300,191,412,301,0]),([0x0fff00000fff0000,w45,w53,w67,w87,w90,w98],[19,7,3,2,1,5,4,22,21,15,20,80,13,196,171,510,181,186]),([w45,w53,0xf000ff00f000ff00,w67,w87,w90,w98],[20,7,19,17,45,13,12,3,11,4,5,191,189,519,490])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x11_ok : K true stop_T stop_t 6 stop_D6 stop_G7x11 = true := rfl
noncomputable def stop_G7x12 : List StP := [([w53,w64,w67,w87,w90,w95,w98],[8,2,5,3,1,56,6,14,4,54,19,22,18,20,17,199,207,206,164,191,193,202,198]),([w16,w53,w67,w87,w90,w95,w98],[15,2,5,1,22,11,6,13,3,19,56,14,4,7,20,17,250,205,164,191,257,269,239]),([w45,w53,w82,w87,w90,w95,w98],[3,5,2,8,1,23,106,6,4,14,12,19,15,27,22,25,17,366,164,365,191,252,166,295]),([w22,w45,w53,w58,w87,w90,w98],[3,2,5,7,1,10,25,12,18,304,184,422,173,423,167,0]),([w22,w45,w53,w87,w90,w95,w98],[3,2,5,1,22,8,6,69,12,4,64,14,15,23,19,27,7,17,304,164,426,191,424,169,382]),([w45,w53,w67,w85,w87,w90,w98],[6,14,39,17,7,13,3,4,15,2,21,27,20,5,1,191,475,473,186,181,167,171]),([w45,w53,w67,w80,w87,w90,w98],[4,6,1,2,3,8,9,13,107,11,17,42,26,222,184,404,170,178,174,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x12_ok : K true stop_T stop_t 6 stop_D6 stop_G7x12 = true := rfl
noncomputable def stop_G7x13 : List StP := [([0x7777000077770000,w45,w53,w67,w87,w90,w98],[5,21,15,27,4,13,37,3,12,14,2,1,80,168,179,164,171,167]),([w16,w28,w53,w67,w87,w90,w98],[19,3,1,5,2,4,7,6,11,15,18,22,10,32,20,196,273,180,176,257,269,239,0]),([w39,w45,w51,w53,w67,w87,w90,w98],[1,2,4,7,9,28,5,10,11,8,3,15,49,22,6,46,189,236,171,303]),([w9,w45,w51,w53,w67,w87,w90,w98],[1,5,2,7,10,3,8,21,4,37,28,11,15,31,55,22,6,46,47,236,164,175,318,186,167,171,302,0]),([w41,w45,w51,w53,w67,w87,w90,w98],[8,1,5,2,7,3,4,11,10,65,9,6,25,16,341,184,189,338,236]),([w22,w28,w45,w53,w87,w90,w98],[19,3,1,5,2,4,7,6,11,15,21,25,22,10,27,43,196,429,427,167,424,169,382,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x13_ok : K true stop_T stop_t 6 stop_D6 stop_G7x13 = true := rfl
noncomputable def stop_G7x14 : List StP := [([w28,w39,w45,w53,w67,w87,w90,w98],[1,5,2,4,7,28,6,80,11,8,12,22,10,3,15,49,32,189,181,305,0]),([w28,w41,w45,w53,w67,w87,w90,w98],[8,1,5,7,4,2,3,12,9,11,27,40,6,25,16,341,181,342,0]),([w28,w45,w53,w67,w82,w87,w90,w98],[3,1,5,4,11,2,6,28,13,10,7,32,36,196,171,167,295,397,0]),([w22,w45,w53,w87,w90,0xffff3030ffff3030,w98],[2,21,10,5,1,22,12,51,23,8,196,184,419,169,382,0]),([w45,w53,w67,w83,w87,w95,w98],[14,39,17,46,9,3,2,4,15,13,147,6,27,5,7,20,10,191,474,175,473,227,388]),([w5,w28,w45,w53,w67,w87,w98],[19,14,17,7,9,6,3,52,4,28,12,27,38,5,15,10,20,2,46,191,493,397,231,492,203,175])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x14_ok : K true stop_T stop_t 6 stop_D6 stop_G7x14 = true := rfl
noncomputable def stop_G7x15 : List StP := [([w16,w53,w61,w67,w87,w90,w98],[2,15,41,4,5,1,13,10,18,11,251,168,184,246,247,248,0]),([w45,w53,w61,w67,w87,w90,w98],[2,21,15,4,3,5,1,13,10,16,251,168,246,184,247,0]),([w45,w53,0xeeeecccceeeecccc,w67,w87,w90,w98],[4,6,1,2,3,8,9,64,51,91,74,17,40,222,184,337,206,216,178,174]),([w45,w53,w54,w67,w87,w90,w98],[15,1,5,2,21,6,4,24,11,28,9,20,196,181,180,344,167,171,174,0]),([w45,w53,w67,w84,w87,w90,w98],[14,10,13,19,17,21,3,4,9,15,5,12,178,465,164,479,181,186,167,171]),([w45,w50,w53,w67,w87,w90,w98],[6,19,14,7,17,3,4,28,20,15,27,12,5,1,22,191,397,321,181,186,167,171,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x15_ok : K true stop_T stop_t 6 stop_D6 stop_G7x15 = true := rfl
noncomputable def stop_G7x16 : List StP := [([w45,w53,w67,w70,w87,w90,w98],[7,3,8,1,4,2,6,5,14,13,12,29,21,27,15,19,17,164,411,167,191,181,186,174]),([w45,w53,w81,w87,w90,w98],[7,4,9,1,60,8,3,14,23,2,19,5,12,17,189,400,164,191,469]),([w45,w53,w68,w87,w90,w98],[22,1,4,9,36,3,14,8,13,19,17,189,477,164,175]),([w45,w53,w67,w86,w87,w90,w98],[20,7,39,17,14,13,15,3,4,5,191,189,503,514])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x16_ok : K true stop_T stop_t 6 stop_D6 stop_G7x16 = true := rfl
noncomputable def stop_G7x17 : List StP := [([w16,w53,w67,w87,w90,w97,w98],[2,13,41,5,3,1,11,18,20,8,196,184,279,239,0]),([w45,w53,w67,w73,w87,w90,w98],[2,21,15,4,3,5,1,45,13,27,16,251,167,168,221,184,164,314,0]),([w22,w45,w53,w87,w90,w97,w98],[2,21,10,5,1,22,12,51,23,8,196,184,440,169,382,0]),([w32,w45,w53,w67,w87,w90],[4,3,7,8,1,2,6,10,5,14,13,41,12,9,18,164,236,472,471,214,191,301,0]),([w12,w45,w53,w67,w83,w87,w90,w98],[3,7,5,14,13,4,2,8,17,22,9,18,16,34,20,175,174,178,167,171])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x17_ok : K true stop_T stop_t 6 stop_D6 stop_G7x17 = true := rfl
noncomputable def stop_G7x18 : List StP := [([w12,w45,w48,w53,w67,w87,w90,w98],[3,5,7,2,4,11,8,10,22,20,12,6,18,67,38,1,25,71,16,34,36,118,304,167,174,178,452,184,453,0]),([w12,w26,w45,w53,w67,w87,w90,w98],[3,5,14,7,29,4,8,20,22,1,17,19,10,12,6,38,2,18,25,33,16,36,167,304,0]),([w31,w45,w53,w66,w67,w87,w90],[2,29,35,27,3,9,13,8,21,42,5,16,24,12,20,26,276,359,412,214,236,453,301,0]),([w44,w53,w67,w87,w90,w98],[7,4,9,51,1,6,2,189,168,175,502,184,0]),([w45,w53,w67,w83,w87,w97,w98],[21,14,39,9,13,17,3,8,85,196,270,516,227,0]),([w5,w12,w45,w53,w67,w87,w98],[5,21,20,3,10,85,41,2,26,151,270,304,233,521,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x18_ok : K true stop_T stop_t 6 stop_D6 stop_G7x18 = true := rfl
noncomputable def stop_G7x19 : List StP := [([w16,w53,w67,w87,w90,w92,w98],[2,13,41,8,5,1,15,56,10,3,196,184,242,239,0]),([w31,w45,w53,w67,w87,w90,w95],[2,24,3,4,1,14,5,64,13,6,19,87,17,7,20,251,164,191,298,299,300]),([w7,w28,w45,w53,w67,w87,w90,w98],[3,1,5,4,11,2,8,7,6,13,10,18,25,32,16,196,304,397,0]),([w45,w53,w67,w87,w89,w90,w98],[6,3,8,5,13,4,69,11,1,2,74,15,24,27,7,9,20,191,405,460]),([w45,w53,w67,w87,w90,w91],[7,3,8,5,9,27,4,29,13,20,12,24,18,11,16,526,421,235,236,175,366,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x19_ok : K true stop_T stop_t 6 stop_D6 stop_G7x19 = true := rfl
noncomputable def stop_G7x20 : List StP := [([w25,w45,w53,w67,w87,w90,w98],[14,39,17,6,7,3,4,28,15,1,2,27,20,13,10,5,22,191,447,181,186,167,171,321,461]),([w17,w53,w67,w87,w90,w98],[2,10,5,21,15,6,1,13,3,11,4,12,184,168,291,164]),([0xaaaa2222aaaa2222,w53,w67,w87,w90,w98],[10,5,2,64,1,8,3,14,13,7,19,9,17,184,476,175,164]),([w28,w45,w53,w67,w88,w90,w98],[3,8,5,7,1,4,28,2,6,11,15,116,78,27,32,20,196,483,168,482,173,321,0]),([w28,w45,w53,w67,w83,w87,w98],[14,39,17,7,9,3,6,2,4,28,15,5,46,27,32,20,52,191,397,491,227,388,175])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x20_ok : K true stop_T stop_t 6 stop_D6 stop_G7x20 = true := rfl
noncomputable def stop_G7x21 : List StP := [([w45,w53,w58,w67,w87,w90,w98],[3,5,28,2,1,8,38,10,12,304,184,422,173,318,367,0]),([w45,w53,0xccff0000ccff0000,w67,w87,w90,w98],[11,4,12,7,5,1,97,2,3,28,15,10,22,6,203,461,186,181,167,171,447]),([w45,w53,w67,w84,w90,w98],[7,8,1,2,3,14,9,10,4,5,13,19,18,17,465,164,250,243,304,203,178]),([w45,w50,w53,w67,w90,w98],[1,8,22,2,3,6,28,11,4,5,20,38,19,321,191,208,326,0]),([w45,w53,w55,w67,w87,w90,w98],[2,27,5,28,9,3,1,11,20,196,184,377,170,174,0]),([w45,w53,w56,w67,w87,w90,w98],[6,19,14,17,38,1,3,4,20,79,15,27,12,5,71,191,523,366,397,186,181,171,321,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x21_ok : K true stop_T stop_t 6 stop_D6 stop_G7x21 = true := rfl
noncomputable def stop_G7x22 : List StP := [([w28,w53,w64,w67,w87,w90,w98],[19,3,1,5,2,4,18,94,6,14,24,56,10,7,132,20,196,180,210,193,202,198,0]),([w16,w28,w45,w53,w67,w87,w90,w98],[8,1,4,2,5,6,15,7,12,3,22,10,32,16,180,181,175,239,0]),([w9,w28,w45,w53,w67,w87,w90,w98],[1,5,7,6,3,8,4,2,21,27,12,37,42,28,11,15,22,10,31,32,181,196,319,320,0]),([w28,w45,w53,w82,w87,w90,w98],[19,3,1,5,2,4,25,6,11,15,23,10,27,7,70,196,370,252,166,171,367,295,261,0]),([w22,w28,w45,w53,w67,w87,w90,w98],[11,1,4,2,5,3,6,7,28,8,22,10,18,84,43,16,60,36,167,171,175,382,0]),([w33,w45,w53,w67,w87,w90,w98],[38,19,3,5,2,28,4,6,14,15,27,20,52,326,164,448,397,181,186,171,167,321]),([0x3300ff003300ff00,w45,w53,w67,w87,w90,w98],[14,38,19,10,17,28,3,4,9,1,5,15,22,12,178,164,470,468,181,186,171,167]),([w28,w31,w45,w53,w67,w87,w90],[19,5,1,3,2,4,7,6,11,24,21,15,22,10,27,32,20,196,319,275,183,298,299,300,214,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x22_ok : K true stop_T stop_t 6 stop_D6 stop_G7x22 = true := rfl
noncomputable def stop_D7 : BTree StP := (BN (BN (BN (BN (BN (BN (BL stop_G7x0) (BL stop_G7x1)) (BL stop_G7x2)) (BN (BN (BL stop_G7x3) (BL stop_G7x4)) (BN (BL stop_G7x5) (BL stop_G7x6)))) (BL stop_G7x7)) (BN (BL stop_G7x8) (BL stop_G7x9))) (BN (BN (BN (BL stop_G7x10) (BL stop_G7x11)) (BN (BN (BL stop_G7x12) (BL stop_G7x13)) (BN (BL stop_G7x14) (BL stop_G7x15)))) (BN (BN (BN (BL stop_G7x16) (BL stop_G7x17)) (BL stop_G7x18)) (BN (BN (BL stop_G7x19) (BL stop_G7x20)) (BN (BL stop_G7x21) (BL stop_G7x22))))))
theorem stop_I7 : LevelNT true stop_T 7 stop_D7 := (LN (LN (LN (LN (LN (LN (LL stop_B stop_W stop_I6 stop_G7x0_ok) (LL stop_B stop_W stop_I6 stop_G7x1_ok)) (LL stop_B stop_W stop_I6 stop_G7x2_ok)) (LN (LN (LL stop_B stop_W stop_I6 stop_G7x3_ok) (LL stop_B stop_W stop_I6 stop_G7x4_ok)) (LN (LL stop_B stop_W stop_I6 stop_G7x5_ok) (LL stop_B stop_W stop_I6 stop_G7x6_ok)))) (LL stop_B stop_W stop_I6 stop_G7x7_ok)) (LN (LL stop_B stop_W stop_I6 stop_G7x8_ok) (LL stop_B stop_W stop_I6 stop_G7x9_ok))) (LN (LN (LN (LL stop_B stop_W stop_I6 stop_G7x10_ok) (LL stop_B stop_W stop_I6 stop_G7x11_ok)) (LN (LN (LL stop_B stop_W stop_I6 stop_G7x12_ok) (LL stop_B stop_W stop_I6 stop_G7x13_ok)) (LN (LL stop_B stop_W stop_I6 stop_G7x14_ok) (LL stop_B stop_W stop_I6 stop_G7x15_ok)))) (LN (LN (LN (LL stop_B stop_W stop_I6 stop_G7x16_ok) (LL stop_B stop_W stop_I6 stop_G7x17_ok)) (LL stop_B stop_W stop_I6 stop_G7x18_ok)) (LN (LN (LL stop_B stop_W stop_I6 stop_G7x19_ok) (LL stop_B stop_W stop_I6 stop_G7x20_ok)) (LN (LL stop_B stop_W stop_I6 stop_G7x21_ok) (LL stop_B stop_W stop_I6 stop_G7x22_ok))))))
noncomputable def stop_G8x0 : List StP := [([w45,w53,w67,w83,w87,w90,w98],[7,8,3,14,13,4,9,5,39,2,17,18,1,505,174,196,227,168,173,164,175,167,405,0]),([w5,w45,w53,w67,w87,w90,w98],[38,19,3,5,21,15,9,1,4,13,11,2,29,175,527,174,231,168,173,366,186,164,167,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x0_ok : K true stop_T stop_t 7 stop_D7 stop_G8x0 = true := rfl
noncomputable def stop_G8x1 : List StP := [([w31,w45,w53,w67,w87,w90],[3,8,1,2,6,10,4,7,5,14,13,24,12,9,18,183,300,164,294,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x1_ok : K true stop_T stop_t 7 stop_D7 stop_G8x1 = true := rfl
noncomputable def stop_G8x2 : List StP := [([w37,w45,w53,w67,w87,w90,w98],[27,5,15,37,13,2,12,21,18,7,3,11,4,168,164,182,184,163,175,0]),([w53,w64,w67,w87,w90,w98],[8,1,6,18,54,2,9,4,11,10,5,3,12,7,14,211,186,198,164,189,163,0]),([w16,w53,w67,w87,w90,w98],[8,1,6,2,10,11,5,7,3,13,15,14,4,19,12,9,163,270,186,164,0]),([w16,w45,w53,w67,w87,w90,w98],[15,5,10,2,6,1,13,7,3,168,184,163,186,250,164,175,0]),([w39,w45,w53,w67,w87,w90,w98],[7,4,9,1,6,74,11,2,3,15,5,49,8,189,173,303,181,304,0]),([w9,w45,w53,w67,w87,w90,w98],[21,37,27,5,2,13,10,3,8,11,184,302,168,186,250,164,175,167,0]),([w40,w45,w53,w67,w87,w90,w98],[17,10,79,29,8,76,6,3,13,7,37,5,9,184,327,174,196,164,175,186,0]),([w41,w45,w53,w67,w87,w90,w98],[64,51,35,37,20,9,3,7,2,11,8,5,23,168,184,338,186,175,164,0]),([w0,w45,w53,w67,w87,w90,w98],[21,15,5,2,3,1,6,23,9,168,175,184,345,186,164,0]),([w45,0xc0c0c0c0c0c0c0c0,w53,w67,w87,w90,w98],[5,29,20,3,21,11,2,8,4,13,23,22,12,184,164,348,173,186,307,175,0]),([w45,w53,w82,w87,w90,w98],[3,1,6,23,8,14,25,9,4,2,19,15,5,12,7,170,189,295,164,307,0]),([w45,w53,w67,w82,w87,w90,w98],[4,9,1,13,3,6,14,28,2,5,23,7,189,170,295,164,366,307,174,175,0]),([w10,w45,w53,w67,w87,w90,w98],[1,6,11,2,13,4,28,3,5,8,9,84,12,164,418,167,410,406,184,191,186,170,175,0]),([w22,w45,w53,w87,w90,w98],[11,1,2,6,4,10,8,7,3,5,19,12,22,9,23,18,307,173,169,184,164,170,0]),([w22,w45,w53,w67,w87,w90,w98],[3,5,10,2,21,6,1,22,11,13,4,84,173,184,307,164,170,175,304,0]),([w45,w48,w53,w67,w87,w90,w98],[6,8,3,7,11,4,10,2,5,28,12,1,22,9,164,443,174,330,168,173,186,167,175,326,0]),([w26,w45,w53,w67,w87,w90,w98],[3,8,6,10,7,14,5,28,19,1,4,17,22,2,29,9,462,174,196,201,168,173,167,164,175,203,0]),([w45,w53,w65,w67,w87,w90,w98],[10,17,13,37,3,21,8,45,6,11,5,29,9,184,409,174,196,164,175,0]),([w11,w45,w53,w67,w87,w90,w98],[5,21,10,3,14,13,29,20,8,2,19,1,34,270,501,189,196,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x2_ok : K true stop_T stop_t 7 stop_D7 stop_G8x2 = true := rfl
noncomputable def stop_G8x3 : List StP := [([w45,w51,w53,w67,w87,w90,w98],[1,8,2,3,14,7,9,10,4,5,28,6,46,164,318,468,175,246,191,186,181,167,171,319,0]),([w45,w53,w67,w87,w90,w95,w98],[3,8,5,2,1,22,14,6,13,4,56,46,7,20,175,177,206,473,164,250,326,181,366,304,319,171,167,0]),([w1,w45,w53,w67,w87,w90,w98],[1,8,2,3,22,5,14,9,4,13,7,6,56,10,32,164,292,175,479,240,250,191,186,181,167,171,174,0]),([w28,w45,w53,w67,w87,w90,w98],[3,8,1,2,7,6,14,5,28,4,12,20,32,319,196,180,397,175,164,181,171,167,174,0]),([w45,w53,w66,w67,w87,w90,w98],[35,13,2,29,3,21,42,8,6,9,5,20,26,184,412,173,175,164,453,0]),([w45,w53,w67,w87,w90,w97,w98],[7,1,4,3,2,12,20,11,10,26,8,6,189,175,350,514,326,186,164,174,0]),([w3,w45,w53,w67,w87,w90,w98],[3,28,5,2,7,8,1,20,12,6,9,36,173,175,184,414,164,0]),([w12,w45,w53,w67,w87,w90,w98],[22,1,4,20,3,14,2,8,7,10,6,5,36,189,453,490,175,164,412,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x3_ok : K true stop_T stop_t 7 stop_D7 stop_G8x3 = true := rfl
noncomputable def stop_D8 : BTree StP := (BN (BN (BN (BN (BL stop_G8x0) (BN (BL stop_G8x1) (BN (BL stop_G8x2) (BL [])))) (BL [])) (BL [])) (BL stop_G8x3))
theorem stop_I8 : LevelNT true stop_T 8 stop_D8 := (LN (LN (LN (LN (LL stop_B stop_W stop_I7 stop_G8x0_ok) (LN (LL stop_B stop_W stop_I7 stop_G8x1_ok) (LN (LL stop_B stop_W stop_I7 stop_G8x2_ok) levelEmpty))) levelEmpty) levelEmpty) (LL stop_B stop_W stop_I7 stop_G8x3_ok))
noncomputable def stop_G9x0 : List StP := [([w45,w53,w67,w87,w90,w98],[7,8,1,6,2,3,10,14,13,4,5,12,9,18,294,186,174,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G9x0_ok : K true stop_T stop_t 8 stop_D8 stop_G9x0 = true := rfl
noncomputable def stop_D9 : BTree StP := (BL stop_G9x0)
theorem stop_I9 : LevelNT true stop_T 9 stop_D9 := (LL stop_B stop_W stop_I8 stop_G9x0_ok)
theorem stop_L : LowN true stop_R stop_T 10 := lowSearchT stop_B stop_I9 24 rfl

def target (x : Fin 6 → Bool) : Bool :=
  (17159280982566830851 : Nat).testBit (PEqualNP.MetaComplexity.tableIndex x)

def inputWords : List Sig := rootsW [0,1,2,3,4,5]
def raw : Sig := W 0xee220323cf030303
def sample (r : Row) (i : Fin 6) : Bool := bit r (inputWords.getD i.val zero)

theorem sampled (r : Row) : List.ofFn (sample r) = inputWords.map (bit r) := by
  have h : List.ofFn (fun i : Fin 6 => inputWords.getD i.val zero) = inputWords := rfl
  rw [← h, List.map_ofFn]
  rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem sampleOK : ∀ r : Row, bit r raw = target (sample r) := by
  unfold target
  decide +kernel

theorem executeGoal (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (correct : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = target x) :
    (execute C.gates inputWords).getD C.output zero = raw := by
  apply bit_ext
  intro r
  have h : bit r ((execute C.gates inputWords).getD C.output zero) =
      (C.wires (List.ofFn (sample r))).getD C.output false := by
    rw [← b_read, execute_bits _ _ _ (fun g hg => (legal g hg).1), sampled]
    rfl
  exact h.trans ((correct (sample r)).trans (sampleOK r).symm)

theorem gatePartition (gs : List Gate) :
    gs.countP isNot + gs.countP (fun g => !isNot g) = gs.length := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    rw [List.countP_cons, List.countP_cons, List.length_cons]
    cases isNot g <;> simp <;> omega

set_option maxHeartbeats 0 in
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 target t) : 12 ≤ t := by
  obtain ⟨C, legal, length, correct⟩ := h
  change C.gates.length ≤ t at length
  have goal := executeGoal C legal correct
  have nots : 2 ≤ C.gates.countP isNot := by
    let r0 : Row := ⟨0, by decide⟩
    let r1 : Row := ⟨4, by decide⟩
    let r2 : Row := ⟨37, by decide⟩
    let r3 : Row := ⟨39, by decide⟩
    have h0 : wiresLe r0 r1 inputWords := wiresLe_of_all (by decide +kernel)
    have h1 : wiresLe r1 r2 inputWords := wiresLe_of_all (by decide +kernel)
    have h2 : wiresLe r2 r3 inputWords := wiresLe_of_all (by decide +kernel)
    have b0 : bit r0 raw = true := by decide +kernel
    have b1 : bit r1 raw = false := by decide +kernel
    have b2 : bit r2 raw = true := by decide +kernel
    have b3 : bit r3 raw = false := by decide +kernel
    exact two_drops_implies_two_nots (fun g hg => (legal g hg).1) h0 h1 h2 b0 b1 b2 b3 goal
  have bp := baseOK_ok stop_B
  have normalized : nrm true raw = W stop_T := by decide +kernel
  have represented := get_rep (u := true) (execute C.gates inputWords) C.output
  rw [goal] at represented
  unfold Repr at represented
  rw [normalized] at represented
  obtain ⟨b, S, hb, live, subset⟩ := extract (u := true) C.gates inputWords legal (by simp) bp.prop
    (represented.resolve_right (fun hc => hc bp.prop))
  have plain : inputWords.all plainWord = true := bp.plainR
  rw [nrm_map plain] at subset
  have eq : S = inputWords.toFinset := by
    ext a
    constructor
    · exact fun ha => List.mem_toFinset.mpr (subset a ha)
    · intro ha
      obtain ⟨r, s, diff, only⟩ := bp.ess a (List.mem_toFinset.mp ha)
      exact raw_required live inputWords a subset r s diff only
  have steps := list_run (eq ▸ live) inputWords bp.nodup rfl
  obtain ⟨p, bank, run, hit, cost⟩ := contraction (observe_proper bp.prop) steps
    (inputWords.map observe) Reach.start (fun _ hw => Or.inl hw)
  have bound := stop_L p bank run hit
  have part := gatePartition C.gates
  omega

def witness : Circuit := ⟨[⟨.and, [3,4]⟩,⟨.and, [0,5]⟩,⟨.and, [4,5]⟩,⟨.and, [2,3]⟩,⟨.or, [7,1]⟩,⟨.or, [2,8]⟩,⟨.not, [11]⟩,⟨.or, [10,12]⟩,⟨.or, [1,9]⟩,⟨.not, [14]⟩,⟨.or, [15,6]⟩,⟨.and, [16,13]⟩], 17⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 target 12 := by
  refine ⟨witness, by simp [PEqualNP.MetaComplexity.FanInTwo, witness], by decide, ?_⟩
  decide +kernel

end LB
end PEqualNP.Outside.V_meta_129831__k12

theorem PEqualNP.Outside.V_meta_129831__k12 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17159280982566830851 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17159280982566830851 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_129831__k12.LB.upper, PEqualNP.Outside.V_meta_129831__k12.LB.lower⟩
