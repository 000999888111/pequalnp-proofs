import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_99279__k11_aux

open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds

def mask256 : Nat := 2 ^ 256 - 1

def negD (d w : Nat) : Nat := (w ^^^ mask256) &&& d
def andD (d a b : Nat) : Nat := (a &&& b) &&& d
def orD (d a b : Nat) : Nat := (a ||| b) &&& d
def binD (d : Nat) (isOr : Bool) (a b : Nat) : Nat := if isOr then orD d a b else andD d a b

def kept {α : Type} (b : Bool) (x : α) (xs : List α) : List α :=
  if b then x :: xs else xs

def RunD (d y : Nat) (t : ℕ) (ws : List Nat) : Prop :=
  ∀ P : ℕ → List Nat → Prop, P 0 [y] →
    (∀ {s xs zs}, List.Perm xs zs → P s xs → P s zs) →
    (∀ {s a r} (save : Bool),
      negD d a ≠ 0 → negD d a ≠ d → negD d a ∉ (a :: r) →
      P s (negD d a :: kept save a r) → P (s + 1) (a :: r)) →
    (∀ {s a b r} (c ka kb : Bool),
      (if c then andD d a b else orD d a b) ≠ 0 →
      (if c then andD d a b else orD d a b) ≠ d →
      (if c then andD d a b else orD d a b) ∉ (a :: b :: r) →
      P s ((if c then andD d a b else orD d a b) :: kept ka a (kept kb b r)) →
      P (s + 1) (a :: b :: r)) → P t ws

section
variable {d y : Nat}

theorem Run.done : RunD d y 0 [y] := fun _ dn _ _ _ => dn
theorem Run.perm {s xs zs} (p : List.Perm xs zs) (h : RunD d y s xs) :
    RunD d y s zs := fun P dn q u b => q p (h P dn q u b)
theorem Run.one {s a r} (save : Bool)
    (h0 : negD d a ≠ 0) (hd : negD d a ≠ d) (hm : negD d a ∉ (a :: r))
    (h : RunD d y s (negD d a :: kept save a r)) :
    RunD d y (s + 1) (a :: r) := fun P dn q u b => u save h0 hd hm (h P dn q u b)
theorem Run.two {s a b r} (c ka kb : Bool)
    (h0 : (if c then andD d a b else orD d a b) ≠ 0)
    (hd : (if c then andD d a b else orD d a b) ≠ d)
    (hm : (if c then andD d a b else orD d a b) ∉ (a :: b :: r))
    (h : RunD d y s ((if c then andD d a b else orD d a b) :: kept ka a (kept kb b r))) :
    RunD d y (s + 1) (a :: b :: r) := fun P dn q u v => v c ka kb h0 hd hm (h P dn q u v)

theorem Run.fold {P : ∀ t ws, RunD d y t ws → Prop}
    (done : P 0 [y] Run.done)
    (perm : ∀ {s xs zs} (hp : List.Perm xs zs) (h : RunD d y s xs),
      P s xs h → P s zs (Run.perm hp h))
    (one : ∀ {s a r} (save : Bool)
      (h0 : negD d a ≠ 0) (hd : negD d a ≠ d) (hm : negD d a ∉ (a :: r))
      (h : RunD d y s (negD d a :: kept save a r)),
      P _ _ h → P _ _ (Run.one save h0 hd hm h))
    (two : ∀ {s a b r} (c ka kb : Bool)
      (h0 : (if c then andD d a b else orD d a b) ≠ 0)
      (hd : (if c then andD d a b else orD d a b) ≠ d)
      (hm : (if c then andD d a b else orD d a b) ∉ (a :: b :: r))
      (h : RunD d y s ((if c then andD d a b else orD d a b) :: kept ka a (kept kb b r))),
      P _ _ h → P _ _ (Run.two c ka kb h0 hd hm h))
    {t ws} (h : RunD d y t ws) : P t ws h := by
  have hex := h (fun s xs => ∃ h' : RunD d y s xs, P s xs h')
    ⟨Run.done, done⟩
    (fun hp ⟨h', ih⟩ => ⟨Run.perm hp h', perm hp h' ih⟩)
    (fun k h0 hd hm ⟨h', ih⟩ => ⟨Run.one k h0 hd hm h', one k h0 hd hm h' ih⟩)
    (fun c a b h0 hd hm ⟨h', ih⟩ => ⟨Run.two c a b h0 hd hm h', two c a b h0 hd hm h' ih⟩)
  exact hex.elim fun _ hp => hp
end

theorem kept_map {α β : Type} (e : α → β) (b : Bool) (x : α) (xs : List α) :
    (kept b x xs).map e = kept b (e x) (xs.map e) := by cases b <;> simp [kept]

theorem mem_kept {α : Type} (b : Bool) (x a : α) (xs : List α) :
    a ∈ kept b x xs ↔ (b = true ∧ a = x) ∨ a ∈ xs := by cases b <;> simp [kept]

theorem nodup_kept {α : Type} (b : Bool) (x : α) (xs : List α) (h : xs.Nodup) (hx : x ∉ xs) :
    (kept b x xs).Nodup := by
  cases b
  · simpa [kept] using h
  · simpa [kept] using And.intro hx h

theorem keep_perm {α : Type} {xs ys : List α} (p : xs.Perm ys) (b : Bool) (a : α) :
    (kept b a xs).Perm (kept b a ys) := by cases b <;> simpa [kept] using p

theorem run_len {d y s xs} (h : RunD d y s xs) :
    xs.length ≤ s + 1 := by
  induction h using Run.fold with
  | done => simp
  | perm hp _ ih => rwa [← hp.length_eq]
  | one save _ _ _ _ ih => cases save <;> simp_all [kept] <;> omega
  | two conj ka kb _ _ _ _ ih => cases ka <;> cases kb <;> simp_all [kept] <;> omega

theorem zero_done {d y t ws} (h : RunD d y t ws) :
    t = 0 → ws = [y] := by
  induction h using Run.fold with
  | done => simp
  | perm p _ ih => intro ht; rw [ih ht] at p; exact List.perm_singleton.1 p.symm
  | one => simp
  | two => simp

def IsConst (d w : Nat) : Prop := (w &&& d) = 0 ∨ (w &&& d) = d
def isConstB (d w : Nat) : Bool := (w &&& d == 0) || (w &&& d == d)

theorem isConstB_iff (d w : Nat) : isConstB d w = true ↔ IsConst d w := by
  simp [isConstB, IsConst]

def Avail (d : Nat) (bank : List Nat) (w : Nat) : Prop :=
  IsConst d w ∨ ∃ v ∈ bank, (v &&& d) = (w &&& d)

def availB (d : Nat) (bank : List Nat) (w : Nat) : Bool :=
  let m := w &&& d
  m == 0 || m == d || bank.any (fun v => (v &&& d) == m)

theorem availB_iff (d : Nat) (bank : List Nat) (w : Nat) :
    availB d bank w = true ↔ Avail d bank w := by
  simp [availB, Avail, IsConst, or_assoc]

def NatReach (d : Nat) (roots : List Nat) : Nat → List Nat → Prop
  | 0, bank => bank = roots
  | p + 1, bank =>
    (∃ b a, bank = negD d a :: b ∧ NatReach d roots p b ∧ Avail d b a) ∨
    (∃ b a c op, bank = binD d op a c :: b ∧ NatReach d roots p b ∧ Avail d b a ∧ Avail d b c)

def Lower (d : Nat) (roots : List Nat) (T : Nat) (L : Nat) : Prop :=
  ∀ p bank, NatReach d roots p bank → Avail d bank T → L ≤ p

theorem mask256_bit (i : Nat) : mask256.testBit i = decide (i < 256) := by
  rw [mask256, Nat.testBit_two_pow_sub_one]

theorem negD_and_sub {d d1 : Nat} (hd : d &&& mask256 = d) (hsub : d &&& d1 = d) (a : Nat) :
    negD d1 a &&& d = negD d a := by
  apply Nat.eq_of_testBit_eq; intro i
  have h1 := congrArg (fun v => v.testBit i) hd
  have h2 := congrArg (fun v => v.testBit i) hsub
  simp only [negD, Nat.testBit_and, Nat.testBit_xor] at *
  cases hi : d.testBit i <;> simp_all

theorem andD_and_sub {d d1 : Nat} (hsub : d &&& d1 = d) (a b : Nat) :
    andD d1 a b &&& d = andD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  have h2 := congrArg (fun v => v.testBit i) hsub
  simp only [andD, Nat.testBit_and] at *
  cases hi : d.testBit i <;> simp_all

theorem orD_and_sub {d d1 : Nat} (hsub : d &&& d1 = d) (a b : Nat) :
    orD d1 a b &&& d = orD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  have h2 := congrArg (fun v => v.testBit i) hsub
  simp only [orD, Nat.testBit_and, Nat.testBit_or] at *
  cases hi : d.testBit i <;> simp_all

theorem negD_const {d : Nat} (hd : d &&& mask256 = d) {a : Nat} (hc : IsConst d a) :
    IsConst d (negD d a) := by
  rcases hc with h0 | h1
  · right; apply Nat.eq_of_testBit_eq; intro i
    have h0i := congrArg (fun v => v.testBit i) h0
    have hdi := congrArg (fun v => v.testBit i) hd
    simp only [negD, Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit] at *
    cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
  · left; apply Nat.eq_of_testBit_eq; intro i
    have h1i := congrArg (fun v => v.testBit i) h1
    have hdi := congrArg (fun v => v.testBit i) hd
    simp only [negD, Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit] at *
    cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all

theorem binD_const_left {d : Nat} {a b : Nat} (op : Bool) (hc : IsConst d a) :
    (binD d op a b &&& d = 0) ∨ (binD d op a b &&& d = d) ∨ (binD d op a b &&& d = b &&& d) := by
  rcases hc with h0 | h1
  · cases op
    · left; apply Nat.eq_of_testBit_eq; intro i
      have h0i := congrArg (fun v => v.testBit i) h0
      simp only [binD, andD, Nat.testBit_and, Nat.zero_testBit, ite_false] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
    · right; right; apply Nat.eq_of_testBit_eq; intro i
      have h0i := congrArg (fun v => v.testBit i) h0
      simp only [binD, orD, Nat.testBit_and, Nat.testBit_or, Nat.zero_testBit, ite_true] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
  · cases op
    · right; right; apply Nat.eq_of_testBit_eq; intro i
      have h1i := congrArg (fun v => v.testBit i) h1
      simp only [binD, andD, Nat.testBit_and, ite_false] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
    · right; left; apply Nat.eq_of_testBit_eq; intro i
      have h1i := congrArg (fun v => v.testBit i) h1
      simp only [binD, orD, Nat.testBit_and, Nat.testBit_or, ite_true] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all

theorem binD_comm (d : Nat) (op : Bool) (a b : Nat) : binD d op a b = binD d op b a := by
  cases op <;> simp [binD, andD, orD, Nat.and_comm, Nat.or_comm]

theorem avail_cons {d : Nat} {bank : List Nat} (z w : Nat) (h : Avail d bank w) :
    Avail d (z :: bank) w := by
  rcases h with hc | ⟨v, hv, he⟩
  · exact Or.inl hc
  · exact Or.inr ⟨v, List.mem_cons_of_mem _ hv, he⟩

theorem avail_of_eq {d : Nat} {bank : List Nat} {v w : Nat}
    (he : v &&& d = w &&& d) (h : Avail d bank v) : Avail d bank w := by
  rcases h with (h0 | h1) | ⟨u, hu, hue⟩
  · exact Or.inl (Or.inl (he.symm.trans h0))
  · exact Or.inl (Or.inr (he.symm.trans h1))
  · exact Or.inr ⟨u, hu, hue.trans he⟩

theorem countP_kept_ge {α : Type} (p : α → Bool) (b : Bool) (a : α) (xs : List α) :
    xs.countP p ≤ (kept b a xs).countP p := by
  cases b <;> simp [kept, List.countP_cons] <;> split <;> omega

theorem contraction {d d1 T : Nat} (hd : d &&& mask256 = d) (hsub : d &&& d1 = d)
    (hnc : ¬ IsConst d T) {s ws} (h : RunD d1 T s ws) {roots p bank}
    (hp : NatReach d roots p bank) (hs : ∀ w ∈ ws, Avail d bank w) :
    ∃ q next, NatReach d roots q next ∧ Avail d next T ∧
      q + ws.countP (isConstB d) ≤ p + s := by
  induction h using Run.fold generalizing p bank with
  | done =>
    have hfalse : isConstB d T = false := by
      cases hc : isConstB d T with
      | false => rfl
      | true => exact absurd ((isConstB_iff d T).1 hc) hnc
    exact ⟨p, bank, hp, hs T (by simp), by simp [hfalse]⟩
  | perm eq _ ih =>
    obtain ⟨q, next, hq, ht, hle⟩ := ih hp (fun w hw => hs w (eq.mem_iff.1 hw))
    rw [eq.countP_eq] at hle
    exact ⟨q, next, hq, ht, hle⟩
  | @one s a r save _ _ _ _ ih =>
    have ha := hs a List.mem_cons_self
    by_cases hca : IsConst d a
    · have hc_neg : IsConst d (negD d1 a) := by
        have e := negD_and_sub hd hsub a
        rcases negD_const hd hca with h0 | h1
        · exact Or.inl (e.trans (by simpa [negD, Nat.and_assoc, Nat.and_self] using h0))
        · exact Or.inr (e.trans (by simpa [negD, Nat.and_assoc, Nat.and_self] using h1))
      have hs' : ∀ w ∈ negD d1 a :: kept save a r, Avail d bank w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact Or.inl hc_neg
        · exact hs w (by rw [mem_kept] at hw; rcases hw with ⟨_, rfl⟩ | hw <;> simp [hw])
      obtain ⟨q, next, hq, ht, hle⟩ := ih hp hs'
      have h1 : isConstB d (negD d1 a) = true := (isConstB_iff _ _).2 hc_neg
      have h2 : isConstB d a = true := (isConstB_iff _ _).2 hca
      have hk := countP_kept_ge (isConstB d) save a r
      simp only [List.countP_cons, h1, h2, ite_true] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩
    · have hreach' : NatReach d roots (p + 1) (negD d a :: bank) := Or.inl ⟨bank, a, rfl, hp, ha⟩
      have hneg_av : Avail d (negD d a :: bank) (negD d1 a) :=
        Or.inr ⟨negD d a, List.mem_cons_self, by rw [negD_and_sub hd hsub a]; simp [negD, Nat.and_assoc, Nat.and_self]⟩
      have hs' : ∀ w ∈ negD d1 a :: kept save a r, Avail d (negD d a :: bank) w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact hneg_av
        · exact avail_cons _ _ (hs w (by rw [mem_kept] at hw; rcases hw with ⟨_, rfl⟩ | hw <;> simp [hw]))
      obtain ⟨q, next, hq, ht, hle⟩ := ih hreach' hs'
      have h2 : isConstB d a = false := by
        cases h : isConstB d a with | false => rfl | true => exact absurd ((isConstB_iff _ _).1 h) hca
      have hk := countP_kept_ge (isConstB d) save a r
      simp only [List.countP_cons, h2, Bool.false_eq_true, ite_false] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩
  | @two s a b r conj ka kb _ _ _ _ ih =>
    have ha := hs a List.mem_cons_self
    have hb := hs b (List.mem_cons_of_mem _ List.mem_cons_self)
    set z1 := if conj then andD d1 a b else orD d1 a b
    set z0 := binD d (!conj) a b
    have hz_eq : z1 &&& d = z0 &&& d := by
      cases conj
      · simp only [z1, z0, Bool.false_eq_true, ite_false, Bool.not_false, binD, ite_true]
        rw [orD_and_sub hsub]; simp [orD, Nat.and_assoc, Nat.and_self]
      · simp only [z1, z0, ite_true, Bool.not_true, Bool.false_eq_true, binD, ite_false]
        rw [andD_and_sub hsub]; simp [andD, Nat.and_assoc, Nat.and_self]
    by_cases hcab : IsConst d a ∨ IsConst d b
    · have hz_av : Avail d bank z1 := by
        apply avail_of_eq hz_eq.symm
        rcases hcab with hca | hcb
        · rcases binD_const_left (!conj) hca with h0 | h1 | he
          · exact Or.inl (Or.inl h0)
          · exact Or.inl (Or.inr h1)
          · exact avail_of_eq he.symm hb
        · dsimp only [z0]; rw [binD_comm]
          rcases binD_const_left (!conj) hcb with h0 | h1 | he
          · exact Or.inl (Or.inl h0)
          · exact Or.inl (Or.inr h1)
          · exact avail_of_eq he.symm ha
      have hs' : ∀ w ∈ z1 :: kept ka a (kept kb b r), Avail d bank w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact hz_av
        · rw [mem_kept, mem_kept] at hw
          rcases hw with ⟨_, rfl⟩ | ⟨_, rfl⟩ | hw
          · exact ha
          · exact hb
          · exact hs w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw))
      obtain ⟨q, next, hq, ht, hle⟩ := ih hp hs'
      have hkr : r.countP (isConstB d) ≤ (kept ka a (kept kb b r)).countP (isConstB d) :=
        le_trans (countP_kept_ge _ kb b r) (countP_kept_ge _ ka a _)
      have hcost : (if isConstB d a = true then 1 else 0) + (if isConstB d b = true then 1 else 0)
          ≤ 1 + (if isConstB d z1 = true then 1 else 0) := by
        rcases hcab with hca | hcb
        · have ha1 : isConstB d a = true := (isConstB_iff _ _).2 hca
          rcases binD_const_left (!conj) hca with h0 | h1 | he
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inl (hz_eq.trans h0))
            simp [ha1, hz1]; split <;> omega
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inr (hz_eq.trans h1))
            simp [ha1, hz1]; split <;> omega
          · have hzb : isConstB d z1 = isConstB d b := by
              simp only [isConstB, hz_eq.trans he]
            simp [ha1, hzb]
        · have hb1 : isConstB d b = true := (isConstB_iff _ _).2 hcb
          have hz_eq' : z1 &&& d = binD d (!conj) b a &&& d := by rw [hz_eq, binD_comm]
          rcases binD_const_left (!conj) hcb with h0 | h1 | he
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inl (hz_eq'.trans h0))
            simp [hb1, hz1]; split <;> omega
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inr (hz_eq'.trans h1))
            simp [hb1, hz1]; split <;> omega
          · have hza : isConstB d z1 = isConstB d a := by
              simp only [isConstB, hz_eq'.trans he]
            simp [hb1, hza]
      simp only [List.countP_cons] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩
    · have hna : isConstB d a = false := by
        cases h : isConstB d a with | false => rfl | true => exact absurd (Or.inl ((isConstB_iff _ _).1 h)) hcab
      have hnb : isConstB d b = false := by
        cases h : isConstB d b with | false => rfl | true => exact absurd (Or.inr ((isConstB_iff _ _).1 h)) hcab
      have hreach' : NatReach d roots (p + 1) (z0 :: bank) := Or.inr ⟨bank, a, b, !conj, rfl, hp, ha, hb⟩
      have hz_av : Avail d (z0 :: bank) z1 := Or.inr ⟨z0, List.mem_cons_self, hz_eq.symm⟩
      have hs' : ∀ w ∈ z1 :: kept ka a (kept kb b r), Avail d (z0 :: bank) w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact hz_av
        · rw [mem_kept, mem_kept] at hw
          rcases hw with ⟨_, rfl⟩ | ⟨_, rfl⟩ | hw
          · exact avail_cons _ _ ha
          · exact avail_cons _ _ hb
          · exact avail_cons _ _ (hs w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw)))
      obtain ⟨q, next, hq, ht, hle⟩ := ih hreach' hs'
      have hkr : r.countP (isConstB d) ≤ (kept ka a (kept kb b r)).countP (isConstB d) :=
        le_trans (countP_kept_ge _ kb b r) (countP_kept_ge _ ka a _)
      simp only [List.countP_cons, hna, hnb, Bool.false_eq_true, ite_false] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩

-- Backward extraction: NatReach d roots p bank + Avail d bank T -> RunD d (T &&& d) s ws!
theorem mask_idemp (d w : Nat) : (w &&& d) &&& d = w &&& d := by
  simp [Nat.and_assoc, Nat.and_self]

theorem negD_mask (d a : Nat) : negD d (a &&& d) = negD d a := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [negD, Nat.testBit_and, Nat.testBit_xor]
  cases d.testBit i <;> simp

theorem andD_mask (d a b : Nat) : andD d (a &&& d) (b &&& d) = andD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [andD, Nat.testBit_and]
  cases d.testBit i <;> simp

theorem orD_mask (d a b : Nat) : orD d (a &&& d) (b &&& d) = orD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [orD, Nat.testBit_and, Nat.testBit_or]
  cases d.testBit i <;> simp

theorem pull_one {d Y k ws} (hd : d &&& mask256 = d) (hnd : ws.Nodup)
    (hprop : ∀ w ∈ ws, w ≠ 0 ∧ w ≠ d) (h : RunD d Y k ws)
    {b : List Nat} {a : Nat} (ha : Avail d b a) (hsub : ∀ w ∈ ws, w ∈ negD d a :: b.map (· &&& d)) :
    ∃ k' ws', k' ≤ k + 1 ∧ ws'.Nodup ∧ (∀ w ∈ ws', w ≠ 0 ∧ w ≠ d) ∧
      (∀ w ∈ ws', w ∈ b.map (· &&& d)) ∧ RunD d Y k' ws' := by
  set z := negD d a
  by_cases hzm : z ∈ ws
  · by_cases hzb : z ∈ b.map (· &&& d)
    · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
        rcases List.mem_cons.1 (hsub w hw) with rfl | hm
        · exact hzb
        · exact hm, h⟩
    · have hzp := hprop z hzm
      have ha_nc : ¬ IsConst d a := by
        intro hc
        rcases negD_const hd hc with h0 | h1
        · exact hzp.1 (by simpa [z, negD, Nat.and_assoc, Nat.and_self] using h0)
        · exact hzp.2 (by simpa [z, negD, Nat.and_assoc, Nat.and_self] using h1)
      obtain ⟨v, hv, hve⟩ := ha.resolve_left ha_nc
      set a' := a &&& d
      have ha'_mem : a' ∈ b.map (· &&& d) := List.mem_map.2 ⟨v, hv, hve⟩
      have ha'_prop : a' ≠ 0 ∧ a' ≠ d := ⟨fun e => ha_nc (Or.inl e), fun e => ha_nc (Or.inr e)⟩
      set rest := ws.erase z
      have hrest_nd : rest.Nodup := hnd.erase z
      have hrest_sub : ∀ w ∈ rest, w ∈ b.map (· &&& d) := by
        intro w hw
        have ⟨hne, hm⟩ := hnd.mem_erase_iff.1 hw
        rcases List.mem_cons.1 (hsub w hm) with rfl | hmb
        · exact absurd rfl hne
        · exact hmb
      have hrest_prop : ∀ w ∈ rest, w ≠ 0 ∧ w ≠ d := fun w hw => hprop w (List.mem_of_mem_erase hw)
      have hp1 : ws.Perm (z :: rest) := List.perm_cons_erase hzm
      have ez : negD d a' = z := negD_mask d a
      have h1 : RunD d Y k (negD d a' :: rest) := by
        rw [ez]; exact Run.perm hp1 h
      have hne0 : negD d a' ≠ 0 := ez.symm ▸ hzp.1
      have hned : negD d a' ≠ d := ez.symm ▸ hzp.2
      by_cases ham : a' ∈ rest
      · have hp2 : rest.Perm (a' :: rest.erase a') := List.perm_cons_erase ham
        have h2 : RunD d Y k (negD d a' :: kept true a' (rest.erase a')) :=
          Run.perm (hp2.cons _) h1
        have hnm : negD d a' ∉ (a' :: rest.erase a') := by
          rw [ez, List.mem_cons]; rintro (e | hm)
          · exact hzb (e ▸ ha'_mem)
          · exact hnd.not_mem_erase (List.mem_of_mem_erase hm)
        refine ⟨k + 1, rest, le_rfl, hrest_nd, hrest_prop, hrest_sub, ?_⟩
        exact Run.perm hp2.symm (Run.one true hne0 hned hnm h2)
      · have h2 : RunD d Y k (negD d a' :: kept false a' rest) := h1
        have hnm : negD d a' ∉ (a' :: rest) := by
          rw [ez, List.mem_cons]; rintro (e | hm)
          · exact hzb (e ▸ ha'_mem)
          · exact hnd.not_mem_erase hm
        refine ⟨k + 1, a' :: rest, le_rfl, List.nodup_cons.2 ⟨ham, hrest_nd⟩, ?_, ?_, Run.one false hne0 hned hnm h2⟩
        · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
          · exact ha'_prop
          · exact hrest_prop w hw
        · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
          · exact ha'_mem
          · exact hrest_sub w hw
  · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
      rcases List.mem_cons.1 (hsub w hw) with rfl | hm
      · exact absurd hw hzm
      · exact hm, h⟩

theorem pull_two {d Y k ws} (hnd : ws.Nodup)
    (hprop : ∀ w ∈ ws, w ≠ 0 ∧ w ≠ d) (h : RunD d Y k ws)
    {b : List Nat} {a c : Nat} (op : Bool) (ha : Avail d b a) (hc : Avail d b c)
    (hsub : ∀ w ∈ ws, w ∈ binD d op a c :: b.map (· &&& d)) :
    ∃ k' ws', k' ≤ k + 1 ∧ ws'.Nodup ∧ (∀ w ∈ ws', w ≠ 0 ∧ w ≠ d) ∧
      (∀ w ∈ ws', w ∈ b.map (· &&& d)) ∧ RunD d Y k' ws' := by
  set z := binD d op a c
  have hz_mask : z &&& d = z := by cases op <;> simp [z, binD, andD, orD, Nat.and_assoc, Nat.and_self]
  by_cases hzm : z ∈ ws
  · by_cases hzb : z ∈ b.map (· &&& d)
    · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
        rcases List.mem_cons.1 (hsub w hw) with rfl | hm
        · exact hzb
        · exact hm, h⟩
    · have hzp := hprop z hzm
      have ha_nc : ¬ IsConst d a := by
        intro hca
        rcases binD_const_left op hca with h0 | h1 | he
        · exact hzp.1 (hz_mask.symm.trans h0)
        · exact hzp.2 (hz_mask.symm.trans h1)
        · rcases hc with hcc | ⟨v, hv, hve⟩
          · rcases hcc with h0 | h1
            · exact hzp.1 (hz_mask.symm.trans (he.trans h0))
            · exact hzp.2 (hz_mask.symm.trans (he.trans h1))
          · exact hzb (List.mem_map.2 ⟨v, hv, hve.trans (he.symm.trans hz_mask)⟩)
      have hc_nc : ¬ IsConst d c := by
        intro hcc
        have hz' : z = binD d op c a := binD_comm d op a c
        rcases binD_const_left op hcc with h0 | h1 | he
        · exact hzp.1 (hz_mask.symm.trans (by rw [hz']; exact h0))
        · exact hzp.2 (hz_mask.symm.trans (by rw [hz']; exact h1))
        · rcases ha with hca | ⟨v, hv, hve⟩
          · exact absurd hca ha_nc
          · have he' : z &&& d = a &&& d := hz'.symm ▸ he
            exact hzb (List.mem_map.2 ⟨v, hv, hve.trans (he'.symm.trans hz_mask)⟩)
      obtain ⟨va, hva, hvae⟩ := ha.resolve_left ha_nc
      obtain ⟨vc, hvc, hvce⟩ := hc.resolve_left hc_nc
      set a' := a &&& d
      set c' := c &&& d
      have ha'_mem : a' ∈ b.map (· &&& d) := List.mem_map.2 ⟨va, hva, hvae⟩
      have hc'_mem : c' ∈ b.map (· &&& d) := List.mem_map.2 ⟨vc, hvc, hvce⟩
      have ha'_prop : a' ≠ 0 ∧ a' ≠ d := ⟨fun e => ha_nc (Or.inl e), fun e => ha_nc (Or.inr e)⟩
      have hc'_prop : c' ≠ 0 ∧ c' ≠ d := ⟨fun e => hc_nc (Or.inl e), fun e => hc_nc (Or.inr e)⟩
      have hne_ac : a' ≠ c' := by
        intro heq
        dsimp only [a', c'] at heq
        have hz_eq : z = a' := by
          cases op
          · simp only [z, binD, Bool.false_eq_true, ite_false]; rw [← andD_mask, ← heq]; simp [andD, a', Nat.and_assoc, Nat.and_self]
          · simp only [z, binD, ite_true]; rw [← orD_mask, ← heq]; simp [orD, a', Nat.and_assoc, Nat.and_self]
        exact hzb (hz_eq ▸ ha'_mem)
      set rest := ws.erase z
      have hrest_nd : rest.Nodup := hnd.erase z
      have hrest_sub : ∀ w ∈ rest, w ∈ b.map (· &&& d) := by
        intro w hw
        have ⟨hne, hm⟩ := hnd.mem_erase_iff.1 hw
        rcases List.mem_cons.1 (hsub w hm) with rfl | hmb
        · exact absurd rfl hne
        · exact hmb
      have hrest_prop : ∀ w ∈ rest, w ≠ 0 ∧ w ≠ d := fun w hw => hprop w (List.mem_of_mem_erase hw)
      have hp1 : ws.Perm (z :: rest) := List.perm_cons_erase hzm
      have ez : (if !op then andD d a' c' else orD d a' c') = z := by
        cases op
        · simp [z, binD, a', c', andD_mask]
        · simp [z, binD, a', c', orD_mask]
      have h1 : RunD d Y k ((if !op then andD d a' c' else orD d a' c') :: rest) := by
        rw [ez]; exact Run.perm hp1 h
      set ka := decide (a' ∈ rest)
      set kb := decide (c' ∈ rest)
      set tail := (rest.erase a').erase c'
      have htail_nd : tail.Nodup := (hrest_nd.erase a').erase c'
      have hna_tail : a' ∉ tail := by
        intro hm; exact hrest_nd.not_mem_erase (List.mem_of_mem_erase hm)
      have hnc_tail : c' ∉ tail := (hrest_nd.erase a').not_mem_erase
      have hna_mid : a' ∉ kept kb c' tail := by
        rw [mem_kept]; rintro (⟨_, h⟩ | h)
        · exact hne_ac h
        · exact hna_tail h
      have hrest_perm : rest.Perm (kept ka a' (kept kb c' tail)) := by
        refine (List.perm_ext_iff_of_nodup hrest_nd (nodup_kept ka a' _ (nodup_kept kb c' _ htail_nd hnc_tail) hna_mid)).2 ?_
        intro x
        rw [mem_kept, mem_kept, (hrest_nd.erase a').mem_erase_iff, hrest_nd.mem_erase_iff]
        by_cases hxa : x = a' <;> by_cases hxc : x = c' <;> by_cases hxr : x ∈ rest <;>
          simp_all [ka, kb]
      have h2 := Run.perm (hrest_perm.cons _) h1
      have hne0 : (if !op then andD d a' c' else orD d a' c') ≠ 0 := ez.symm ▸ hzp.1
      have hned : (if !op then andD d a' c' else orD d a' c') ≠ d := ez.symm ▸ hzp.2
      have hnm : (if !op then andD d a' c' else orD d a' c') ∉ (a' :: c' :: tail) := by
        rw [ez, List.mem_cons, List.mem_cons]; rintro (e | e | hm)
        · exact hzb (e ▸ ha'_mem)
        · exact hzb (e ▸ hc'_mem)
        · exact hnd.not_mem_erase (List.mem_of_mem_erase (List.mem_of_mem_erase hm))
      have h3 : RunD d Y (k + 1) (a' :: c' :: tail) := Run.two (!op) ka kb hne0 hned hnm h2
      have hnd3 : (a' :: c' :: tail).Nodup :=
        List.nodup_cons.2 ⟨by simp [hne_ac, hna_tail], List.nodup_cons.2 ⟨hnc_tail, htail_nd⟩⟩
      refine ⟨k + 1, a' :: c' :: tail, le_rfl, hnd3, ?_, ?_, h3⟩
      · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact ha'_prop
        · rcases List.mem_cons.1 hw with rfl | hw
          · exact hc'_prop
          · exact hrest_prop w (List.mem_of_mem_erase (List.mem_of_mem_erase hw))
      · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact ha'_mem
        · rcases List.mem_cons.1 hw with rfl | hw
          · exact hc'_mem
          · exact hrest_sub w (List.mem_of_mem_erase (List.mem_of_mem_erase hw))
  · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
      rcases List.mem_cons.1 (hsub w hw) with rfl | hm
      · exact absurd hw hzm
      · exact hm, h⟩

theorem reach_to_run_aux {d : Nat} {roots : List Nat} {p bank} (hd : d &&& mask256 = d)
    (hr : NatReach d roots p bank) :
    ∀ {Y k ws}, ws.Nodup → (∀ w ∈ ws, w ≠ 0 ∧ w ≠ d) →
      (∀ w ∈ ws, w ∈ bank.map (· &&& d)) → RunD d Y k ws →
      ∃ k' ws', k' ≤ p + k ∧ ws'.Nodup ∧ (∀ w ∈ ws', w ≠ 0 ∧ w ≠ d) ∧
        (∀ w ∈ ws', w ∈ roots.map (· &&& d)) ∧ RunD d Y k' ws' := by
  induction p generalizing bank with
  | zero =>
    intro Y k ws hnd hprop hsub hrun
    subst hr
    exact ⟨k, ws, by omega, hnd, hprop, hsub, hrun⟩
  | succ p ih =>
    intro Y k ws hnd hprop hsub hrun
    rcases hr with ⟨b, a, rfl, hrb, ha⟩ | ⟨b, a, c, op, rfl, hrb, ha, hc⟩
    · have hsub' : ∀ w ∈ ws, w ∈ negD d a :: b.map (· &&& d) := by
        intro w hw; have := hsub w hw; simp only [List.map_cons, negD, Nat.and_assoc, Nat.and_self] at this; exact this
      obtain ⟨k1, ws1, hk1, hnd1, hprop1, hsub1, hrun1⟩ := pull_one hd hnd hprop hrun ha hsub'
      obtain ⟨k2, ws2, hk2, hnd2, hprop2, hsub2, hrun2⟩ := ih hrb hnd1 hprop1 hsub1 hrun1
      exact ⟨k2, ws2, by omega, hnd2, hprop2, hsub2, hrun2⟩
    · have hsub' : ∀ w ∈ ws, w ∈ binD d op a c :: b.map (· &&& d) := by
        intro w hw; have := hsub w hw
        have ez : binD d op a c &&& d = binD d op a c := by cases op <;> simp [binD, andD, orD, Nat.and_assoc, Nat.and_self]
        simpa [List.map_cons, ez] using this
      obtain ⟨k1, ws1, hk1, hnd1, hprop1, hsub1, hrun1⟩ := pull_two hnd hprop hrun op ha hc hsub'
      obtain ⟨k2, ws2, hk2, hnd2, hprop2, hsub2, hrun2⟩ := ih hrb hnd1 hprop1 hsub1 hrun1
      exact ⟨k2, ws2, by omega, hnd2, hprop2, hsub2, hrun2⟩

theorem reach_to_run {d : Nat} {roots : List Nat} {T : Nat} {p bank} (hd : d &&& mask256 = d)
    (hnc : ¬ IsConst d T) (hr : NatReach d roots p bank) (ha : Avail d bank T) :
    ∃ s ws, s ≤ p ∧ ws.Nodup ∧ (∀ w ∈ ws, w ∈ roots.map (· &&& d)) ∧ RunD d (T &&& d) s ws := by
  obtain ⟨v, hv, hve⟩ := ha.resolve_left hnc
  have hprop : ∀ w ∈ [T &&& d], w ≠ 0 ∧ w ≠ d := by
    intro w hw; rw [List.mem_singleton.1 hw]
    exact ⟨fun e => hnc (Or.inl e), fun e => hnc (Or.inr e)⟩
  have hsub : ∀ w ∈ [T &&& d], w ∈ bank.map (· &&& d) := by
    intro w hw; rw [List.mem_singleton.1 hw]; exact List.mem_map.2 ⟨v, hv, hve⟩
  obtain ⟨s, ws, hs, hnd, _, hsub', hrun⟩ := reach_to_run_aux hd hr (List.nodup_singleton _) hprop hsub Run.done
  exact ⟨s, ws, by omega, hnd, hsub', hrun⟩

-- Essential variable lemma + lower_slice + lower_base + lower_iso!
theorem runD_bits {d y s ws} (hd : d &&& mask256 = d) (h : RunD d y s ws) (i j : Nat)
    (hi : d.testBit i = true) (hj : d.testBit j = true)
    (hw : ∀ w ∈ ws, w.testBit i = w.testBit j) : y.testBit i = y.testBit j := by
  have hmi : mask256.testBit i = true := by
    have := congrArg (fun v => v.testBit i) hd; simp [Nat.testBit_and, hi] at this; exact this
  have hmj : mask256.testBit j = true := by
    have := congrArg (fun v => v.testBit j) hd; simp [Nat.testBit_and, hj] at this; exact this
  induction h using Run.fold with
  | done => exact hw _ (by simp)
  | perm hp _ ih => exact ih (fun w h => hw w (hp.mem_iff.1 h))
  | one save _ _ _ _ ih =>
    apply ih; have ha := hw _ List.mem_cons_self
    intro w hm; cases save <;> simp only [kept, Bool.false_eq_true, ite_false, ite_true, List.mem_cons] at hm
    · rcases hm with rfl | hr
      · simp [negD, ha, hi, hj, hmi, hmj]
      · exact hw _ (by simp [hr])
    · rcases hm with rfl | rfl | hr
      · simp [negD, ha, hi, hj, hmi, hmj]
      · exact ha
      · exact hw _ (by simp [hr])
  | two conj ka kb _ _ _ _ ih =>
    apply ih; have ha := hw _ List.mem_cons_self; have hb := hw _ (List.mem_cons_of_mem _ List.mem_cons_self)
    intro w hm; cases conj <;> cases ka <;> cases kb <;>
      simp only [kept, Bool.false_eq_true, ite_false, ite_true, List.mem_cons] at hm <;>
      rcases hm with rfl | hr <;>
      first | simp [andD, orD, ha, hb, hi, hj] | exact hw _ (by simp only [List.mem_cons]; tauto)

theorem runD_bits_le {d y s ws} (h : RunD d y s ws) (hl : ws.length = s + 1) (i j : Nat)
    (hi : d.testBit i = true) (hj : d.testBit j = true)
    (hw : ∀ w ∈ ws, w.testBit i ≤ w.testBit j) : y.testBit i ≤ y.testBit j := by
  induction h using Run.fold with
  | done => exact hw _ (by simp)
  | perm hp _ ih => exact ih (hp.length_eq.trans hl) (fun w h => hw w (hp.mem_iff.1 h))
  | one save _ _ _ h _ => have hh := run_len h; cases save <;> simp [kept] at hh hl <;> omega
  | two conj ka kb _ _ _ h ih =>
    have hh := run_len h
    cases ka <;> cases kb <;> simp [kept] at hh hl <;> try omega
    apply ih (by simp [kept]; omega)
    have ha := hw _ List.mem_cons_self; have hb := hw _ (List.mem_cons_of_mem _ List.mem_cons_self)
    intro w hm; simp only [kept, Bool.false_eq_true, ite_false, List.mem_cons] at hm
    rcases hm with rfl | hr
    · cases conj <;> simp only [andD, orD, ite_true, Bool.false_eq_true, ite_false, Nat.testBit_and, Nat.testBit_or, hi, hj, Bool.and_true] <;> grind
    · exact hw _ (by simp [hr])

theorem lower_base {d : Nat} {roots : List Nat} {T : Nat} (h : availB d roots T = false) :
    Lower d roots T 1 := by
  intro p bank hr ha
  cases p with
  | zero =>
    dsimp only [NatReach] at hr; rw [hr] at ha
    have ht := (availB_iff d roots T).2 ha
    rw [h] at ht; contradiction
  | succ p => omega

-- moveBits & lower_iso!
def moveBits (tag d w : Nat) : Nat :=
  ((w &&& tag) <<< d) ||| ((w >>> d) &&& tag) |||
    (w ^^^ ((w &&& tag) ||| (w &&& (tag <<< d))))

theorem moved (tag d i w : Nat) (h : (tag &&& (tag <<< d)) = 0) :
    (moveBits tag d w).testBit i =
      (if tag.testBit i then w.testBit (d + i)
       else if (tag <<< d).testBit i then w.testBit (i - d) else w.testBit i) := by
  have ht := congrArg (fun v : Nat => v.testBit i) h
  simp only [Nat.testBit_and, Nat.zero_testBit] at ht
  simp only [moveBits, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_and,
    Nat.testBit_shiftRight, Nat.testBit_xor] at *
  by_cases hi : d ≤ i <;> simp [hi] at * <;> grind

theorem move_hom (tag d : Nat) (h : (tag &&& (tag <<< d)) = 0) (a b : Nat) :
    moveBits tag d (a &&& b) = (moveBits tag d a &&& moveBits tag d b) ∧
    moveBits tag d (a ||| b) = (moveBits tag d a ||| moveBits tag d b) ∧
    moveBits tag d (a ^^^ b) = (moveBits tag d a ^^^ moveBits tag d b) := by
  refine ⟨?_, ?_, ?_⟩ <;> apply Nat.eq_of_testBit_eq <;> intro i <;>
    simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor, moved tag d i _ h] <;>
    split_ifs <;> simp

theorem move_zero (tag d : Nat) (h : (tag &&& (tag <<< d)) = 0) : moveBits tag d 0 = 0 := by
  apply Nat.eq_of_testBit_eq; intro i; rw [moved tag d i 0 h]; split_ifs <;> simp

def applyMoves (ms : List (Nat × Nat)) (w : Nat) : Nat :=
  ms.foldl (fun acc p => moveBits p.1 p.2 acc) w

def moveOK256 (p : Nat × Nat) : Bool :=
  (p.1 &&& (p.1 <<< p.2) == 0) && (moveBits p.1 p.2 mask256 == mask256)

theorem applyMoves_hom (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true) :
    (∀ a b, applyMoves ms (a &&& b) = applyMoves ms a &&& applyMoves ms b) ∧
    (∀ a b, applyMoves ms (a ||| b) = applyMoves ms a ||| applyMoves ms b) ∧
    (∀ a b, applyMoves ms (a ^^^ b) = applyMoves ms a ^^^ applyMoves ms b) ∧
    applyMoves ms 0 = 0 ∧ applyMoves ms mask256 = mask256 := by
  induction ms with
  | nil => exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, rfl, rfl⟩
  | cons p ps ih =>
    simp only [List.all_cons, Bool.and_eq_true, moveOK256, beq_iff_eq] at hok
    obtain ⟨⟨hz, hm⟩, hps⟩ := hok
    obtain ⟨hand, hor, hxor, h0, h256⟩ := ih hps
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro a b; simp only [applyMoves, List.foldl_cons, (move_hom p.1 p.2 hz a b).1]; exact hand _ _
    · intro a b; simp only [applyMoves, List.foldl_cons, (move_hom p.1 p.2 hz a b).2.1]; exact hor _ _
    · intro a b; simp only [applyMoves, List.foldl_cons, (move_hom p.1 p.2 hz a b).2.2]; exact hxor _ _
    · simp only [applyMoves, List.foldl_cons, move_zero p.1 p.2 hz]; exact h0
    · simp only [applyMoves, List.foldl_cons, hm]; exact h256

theorem move_invol (tag d w : Nat) (h : (tag &&& (tag <<< d)) = 0) :
    moveBits tag d (moveBits tag d w) = w := by
  apply Nat.eq_of_testBit_eq; intro i
  have ht := congrArg (fun v : Nat => v.testBit i) h
  simp only [Nat.testBit_and, Nat.zero_testBit] at ht
  rw [moved tag d i _ h]
  by_cases h1 : tag.testBit i = true
  · simp only [h1, ite_true, moved tag d (d + i) w h]
    have h2 : tag.testBit (d + i) = false := by
      have htd := congrArg (fun v : Nat => v.testBit (d + i)) h
      simp only [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.zero_testBit] at htd
      have hge : d ≤ d + i := Nat.le_add_right d i
      have hsub : d + i - d = i := Nat.add_sub_cancel_left d i
      simp [hge, hsub, h1] at htd; exact htd
    have h3 : (tag <<< d).testBit (d + i) = true := by
      simp [Nat.testBit_shiftLeft, Nat.le_add_right, Nat.add_sub_cancel_left, h1]
    simp [h2, h3, Nat.add_sub_cancel_left]
  · simp only [h1, ite_false]
    by_cases h2 : (tag <<< d).testBit i = true
    · simp only [h2, ite_true, moved tag d (i - d) w h]
      rw [Nat.testBit_shiftLeft] at h2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
      simp [h2.2, Nat.add_sub_of_le h2.1]
    · simp [h1, h2, moved tag d i w h]

theorem applyMoves_inj (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true) :
    Function.Injective (applyMoves ms) := by
  induction ms with
  | nil => intro a b h; exact h
  | cons p ps ih =>
    simp only [List.all_cons, Bool.and_eq_true, moveOK256, beq_iff_eq] at hok
    intro a b h
    simp only [applyMoves, List.foldl_cons] at h
    have h1 := ih hok.2 h
    have := congrArg (moveBits p.1 p.2) h1
    rwa [move_invol p.1 p.2 a hok.1.1, move_invol p.1 p.2 b hok.1.1] at this

theorem applyMoves_runD {d Y s} (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true)
    (hd : applyMoves ms d = d) (hY : applyMoves ms Y = Y) {ws} (h : RunD d Y s ws) :
    RunD d Y s (ws.map (applyMoves ms)) := by
  obtain ⟨hand, hor, hxor, h0, h256⟩ := applyMoves_hom ms hok
  have hinj := applyMoves_inj ms hok
  have hneg : ∀ a, applyMoves ms (negD d a) = negD d (applyMoves ms a) := fun a => by
    simp only [negD, hand, hxor, h256, hd]
  have hand' : ∀ a b, applyMoves ms (andD d a b) = andD d (applyMoves ms a) (applyMoves ms b) := fun a b => by
    simp only [andD, hand, hd]
  have hor' : ∀ a b, applyMoves ms (orD d a b) = orD d (applyMoves ms a) (applyMoves ms b) := fun a b => by
    simp only [orD, hand, hor, hd]
  rw [← hY]
  induction h using Run.fold with
  | done => exact Run.done
  | perm hp _ ih => exact Run.perm (hp.map _) ih
  | @one s a r save hne0 hned hnm _ ih =>
    have e1 : (negD d a :: kept save a r).map (applyMoves ms) =
        negD d (applyMoves ms a) :: kept save (applyMoves ms a) (r.map (applyMoves ms)) := by
      simp [kept_map, hneg]
    rw [e1] at ih
    refine Run.one save ?_ ?_ ?_ ih
    · intro e; rw [← hneg] at e; exact hne0 (hinj (e.trans h0.symm))
    · intro e; rw [← hneg] at e; exact hned (hinj (e.trans hd.symm))
    · rw [← hneg, ← List.map_cons, List.mem_map]; rintro ⟨x, hx, he⟩; exact hnm (hinj he ▸ hx)
  | @two s a b r conj ka kb hne0 hned hnm _ ih =>
    have eop : applyMoves ms (if conj then andD d a b else orD d a b) =
        (if conj then andD d (applyMoves ms a) (applyMoves ms b) else orD d (applyMoves ms a) (applyMoves ms b)) := by
      cases conj <;> simp [hand', hor']
    have e1 : ((if conj then andD d a b else orD d a b) :: kept ka a (kept kb b r)).map (applyMoves ms) =
        (if conj then andD d (applyMoves ms a) (applyMoves ms b) else orD d (applyMoves ms a) (applyMoves ms b)) ::
          kept ka (applyMoves ms a) (kept kb (applyMoves ms b) (r.map (applyMoves ms))) := by
      simp [kept_map, eop]
    rw [e1] at ih
    refine Run.two conj ka kb ?_ ?_ ?_ ih
    · intro e; rw [← eop] at e; exact hne0 (hinj (e.trans h0.symm))
    · intro e; rw [← eop] at e; exact hned (hinj (e.trans hd.symm))
    · rw [← eop, ← List.map_cons, ← List.map_cons, List.mem_map]; rintro ⟨x, hx, he⟩; exact hnm (hinj he ▸ hx)

theorem reach_map_moves (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true)
    {d1 d2 : Nat} (hd : applyMoves ms d2 = d1)
    {roots1 roots2 : List Nat} (hroots : ∀ r ∈ roots2, Avail d1 roots1 (applyMoves ms r)) :
    ∀ {p bank}, NatReach d2 roots2 p bank →
      ∃ bank', NatReach d1 roots1 p bank' ∧ ∀ v ∈ bank, Avail d1 bank' (applyMoves ms v) := by
  obtain ⟨hand, hor, hxor, h0, h256⟩ := applyMoves_hom ms hok
  have hav : ∀ {b b' w}, (∀ v ∈ b, Avail d1 b' (applyMoves ms v)) →
      Avail d2 b w → Avail d1 b' (applyMoves ms w) := by
    intro b b' w hbb hw
    rcases hw with (hz | h1) | ⟨v, hv, he⟩
    · exact Or.inl (Or.inl (by rw [← hd, ← hand, hz, h0]))
    · exact Or.inl (Or.inr (by rw [← hd, ← hand, h1]))
    · have hve : applyMoves ms v &&& d1 = applyMoves ms w &&& d1 := by rw [← hd, ← hand, ← hand, he]
      exact avail_of_eq hve (hbb v hv)
  intro p
  induction p with
  | zero =>
    intro bank hr; subst hr
    exact ⟨roots1, rfl, hroots⟩
  | succ p ih =>
    intro bank hr
    rcases hr with ⟨b, a, rfl, hrb, ha⟩ | ⟨b, a, c, op, rfl, hrb, ha, hc⟩
    · obtain ⟨b', hrb', hbb⟩ := ih hrb
      have ha' := hav hbb ha
      refine ⟨negD d1 (applyMoves ms a) :: b', Or.inl ⟨b', applyMoves ms a, rfl, hrb', ha'⟩, ?_⟩
      intro v hv; rcases List.mem_cons.1 hv with rfl | hv
      · exact Or.inr ⟨negD d1 (applyMoves ms a), List.mem_cons_self, by simp only [negD, hand, hxor, h256, hd]⟩
      · exact avail_cons _ _ (hbb v hv)
    · obtain ⟨b', hrb', hbb⟩ := ih hrb
      have ha' := hav hbb ha; have hc' := hav hbb hc
      refine ⟨binD d1 op (applyMoves ms a) (applyMoves ms c) :: b',
        Or.inr ⟨b', applyMoves ms a, applyMoves ms c, op, rfl, hrb', ha', hc'⟩, ?_⟩
      intro v hv; rcases List.mem_cons.1 hv with rfl | hv
      · exact Or.inr ⟨binD d1 op (applyMoves ms a) (applyMoves ms c), List.mem_cons_self, by
          cases op <;> simp only [binD, andD, orD, hand, hor, hd, ite_true, ite_false, Bool.false_eq_true]⟩
      · exact avail_cons _ _ (hbb v hv)

theorem lower_iso {d1 d2 T1 T2 L : Nat} {roots1 roots2 : List Nat}
    (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true)
    (hd : applyMoves ms d2 = d1) (hT : applyMoves ms T2 = T1)
    (hroots : roots2.all (fun r => availB d1 roots1 (applyMoves ms r)) = true)
    (h1 : Lower d1 roots1 T1 L) : Lower d2 roots2 T2 L := by
  obtain ⟨hand, _, _, h0, _⟩ := applyMoves_hom ms hok
  have hr : ∀ r ∈ roots2, Avail d1 roots1 (applyMoves ms r) := fun r hr =>
    (availB_iff _ _ _).1 (List.all_eq_true.1 hroots r hr)
  intro p bank hreach ha
  obtain ⟨bank', hrb', hbb⟩ := reach_map_moves ms hok hd hr hreach
  apply h1 p bank' hrb'
  rcases ha with (hz | ho) | ⟨v, hv, he⟩
  · exact Or.inl (Or.inl (by rw [← hT, ← hd, ← hand, hz, h0]))
  · exact Or.inl (Or.inr (by rw [← hT, ← hd, ← hand, ho]))
  · have hve : applyMoves ms v &&& d1 = T1 &&& d1 := by rw [← hT, ← hd, ← hand, ← hand, he]
    exact avail_of_eq hve (hbb v hv)

-- lower_slice!
def pairOK (d T : Nat) (p : Nat × Nat) : Bool :=
  d.testBit p.1 && d.testBit p.2 && (T.testBit p.1 != T.testBit p.2)

def essOK (d T : Nat) (roots : List Nat) (a : Nat) (p : Nat × Nat) : Bool :=
  pairOK d T p && roots.all (fun v => (v == a) || (v.testBit p.1 == v.testBit p.2))

theorem countP_ge_sublist (p : Nat → Bool) {xs ys : List Nat}
    (hnd : xs.Nodup) (hsub : ∀ a ∈ xs, a ∈ ys) (hall : ∀ a ∈ xs, p a = true) :
    xs.length ≤ ys.countP p := by
  induction xs generalizing ys with
  | nil => simp
  | cons a xs ih =>
    have ⟨hna, hnd'⟩ := List.nodup_cons.1 hnd
    have ham : a ∈ ys := hsub a List.mem_cons_self
    have hperm : ys.Perm (a :: ys.erase a) := List.perm_cons_erase ham
    rw [hperm.countP_eq, List.countP_cons, hall a List.mem_cons_self]
    have ih' := ih hnd' (fun x hx => by
      have hne : x ≠ a := fun e => hna (e ▸ hx)
      exact (List.mem_erase_of_ne hne).2 (hsub x (List.mem_cons_of_mem _ hx)))
      (fun x hx => hall x (List.mem_cons_of_mem _ hx))
    simp only [ite_true, List.length_cons]
    omega

theorem lower_slice {d dSub T TSub L : Nat} {roots rootsSub : List Nat}
    (hd : d &&& mask256 = d) (hdSub : dSub &&& mask256 = dSub) (hsub : dSub &&& d = dSub)
    (hT : T &&& dSub = TSub &&& dSub)
    (hnc : isConstB d T = false) (hncSub : isConstB dSub TSub = false)
    (hcov : roots.all (availB dSub rootsSub) = true)
    (singles : List (Nat × Nat × Nat))
    (hs_nd : (singles.map Prod.fst).Nodup)
    (hs_ok : singles.all (fun e => isConstB dSub e.1 && essOK d (T &&& d) (roots.map (· &&& d)) e.1 e.2) = true)
    (hprior : Lower dSub rootsSub TSub L) :
    Lower d roots T (L + singles.length) := by
  have hnc' : ¬ IsConst d T := fun h => by rw [(isConstB_iff _ _).2 h] at hnc; contradiction
  have hncSub' : ¬ IsConst dSub (T &&& d) := by
    intro h
    have e : (T &&& d) &&& dSub = TSub &&& dSub := by
      rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]
    rcases h with h0 | h1
    · exact absurd ((isConstB_iff _ _).2 (Or.inl (e.symm.trans h0))) (by simp [hncSub])
    · exact absurd ((isConstB_iff _ _).2 (Or.inr (e.symm.trans h1))) (by simp [hncSub])
  intro p bank hr ha
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run hd hnc' hr ha
  have hws_av : ∀ w ∈ ws, Avail dSub rootsSub w := by
    intro w hw
    obtain ⟨r, hr_m, rfl⟩ := List.mem_map.1 (hws_sub w hw)
    have hav := (availB_iff _ _ _).1 (List.all_eq_true.1 hcov r hr_m)
    exact avail_of_eq (by rw [Nat.and_assoc, Nat.and_comm d dSub, hsub]) hav
  obtain ⟨q, next, hq, ht, hle⟩ := contraction hdSub hsub hncSub' hrun (p := 0) (bank := rootsSub) rfl hws_av
  have hTSub_av : Avail dSub next TSub := avail_of_eq (by
    rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]) ht
  have hL : L ≤ q := hprior q next hq hTSub_av
  have hsin_mem : ∀ a ∈ singles.map Prod.fst, a ∈ ws := by
    intro a ha
    obtain ⟨⟨a', r1, r2⟩, hm, rfl⟩ := List.mem_map.1 ha
    have hok := List.all_eq_true.1 hs_ok (a', r1, r2) hm
    simp only [Bool.and_eq_true, essOK, pairOK, bne_iff_ne, List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at hok
    obtain ⟨_, ⟨⟨hr1, hr2⟩, hdiff⟩, hiso⟩ := hok
    by_contra hnot
    apply hdiff
    apply runD_bits hd hrun r1 r2 hr1 hr2
    intro w hw
    rcases hiso w (hws_sub w hw) with rfl | heq
    · exact absurd hw hnot
    · exact heq
  have hsin_const : ∀ a ∈ singles.map Prod.fst, isConstB dSub a = true := by
    intro a ha
    obtain ⟨⟨a', r1, r2⟩, hm, rfl⟩ := List.mem_map.1 ha
    have hok := List.all_eq_true.1 hs_ok _ hm
    simp only [Bool.and_eq_true] at hok
    exact hok.1
  have hcnt := countP_ge_sublist (isConstB dSub) hs_nd hsin_mem hsin_const
  simp only [List.length_map] at hcnt
  omega

-- poolCut (compact 52-bit hint!) + covers + eval6 + bar!
def runChoices (d : Nat) (pool : List Nat) : Nat → Nat → Option (List Nat)
  | 0, _ => some pool
  | p + 1, bits =>
    let code := bits &&& 1023
    let op := code &&& 3
    let ia := (code >>> 2) &&& 15
    let ib := (code >>> 6) &&& 15
    if ia < pool.length && (op == 2 || ib < pool.length) then
      let a := pool.getD ia 0
      let b := pool.getD ib 0
      let w := if op == 2 then negD d a else binD d (op == 1) a b
      runChoices d (pool ++ [w]) p (bits >>> 10)
    else none

theorem getD_mem {xs : List Nat} {i : Nat} (hi : i < xs.length) : xs.getD i 0 ∈ xs := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  exact List.getElem_mem hi

theorem runChoices_sound {d : Nat} {roots : List Nat} :
    ∀ (p bits q : Nat) (bank pool result : List Nat),
      NatReach d roots q bank →
      (∀ v ∈ pool, Avail d bank v) →
      runChoices d pool p bits = some result →
      ∃ bank', NatReach d roots (q + p) bank' ∧ ∀ v ∈ result, Avail d bank' v
  | 0, _, q, bank, pool, result, hr, hsup, hok => by
    simp only [runChoices, Option.some.injEq] at hok; subst hok; exact ⟨bank, hr, hsup⟩
  | p + 1, bits, q, bank, pool, result, hr, hsup, hok => by
    simp only [runChoices] at hok
    split at hok
    · rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq] at hcond
      obtain ⟨hia, hopb⟩ := hcond
      set code := bits &&& 1023
      set op := code &&& 3
      set ia := (code >>> 2) &&& 15
      set ib := (code >>> 6) &&& 15
      set a := pool.getD ia 0
      set b := pool.getD ib 0
      set w := if op == 2 then negD d a else binD d (op == 1) a b
      have ha : Avail d bank a := hsup a (getD_mem hia)
      have hr1 : NatReach d roots (q + 1) (w :: bank) := by
        by_cases h2 : op = 2
        · simp only [w, h2, beq_self_eq_true, ite_true]
          exact Or.inl ⟨bank, a, rfl, hr, ha⟩
        · have hib : ib < pool.length := hopb.resolve_left h2
          have hb : Avail d bank b := hsup b (getD_mem hib)
          simp only [w, h2, beq_iff_eq, ite_false]
          exact Or.inr ⟨bank, a, b, (op == 1), rfl, hr, ha, hb⟩
      have hsup1 : ∀ v ∈ pool ++ [w], Avail d (w :: bank) v := by
        intro v hv; rcases List.mem_append.1 hv with hv | hv
        · exact avail_cons _ _ (hsup v hv)
        · rw [List.mem_singleton.1 hv]; exact Or.inr ⟨w, List.mem_cons_self, rfl⟩
      obtain ⟨bank', hrb', hsb'⟩ := runChoices_sound p (bits >>> 10) (q + 1) (w :: bank) (pool ++ [w]) result hr1 hsup1 hok
      exact ⟨bank', by simpa [Nat.add_assoc, Nat.add_comm 1] using hrb', hsb'⟩
    · contradiction

def checkCutEntry (dSub : Nat) (rootsSub : List Nat) (LSub s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  let p := (hint >>> 8) &&& 15
  decide (s + p < LSub + ws.countP (isConstB dSub)) &&
  match runChoices dSub rootsSub p (hint >>> 12) with
  | none => false
  | some pool => ws.all (availB dSub pool)

theorem checkCutEntry_sound {d dSub T TSub LSub s : Nat} {rootsSub ws : List Nat}
    (hdSub : dSub &&& mask256 = dSub) (hsub : dSub &&& d = dSub)
    (hT : T &&& dSub = TSub &&& dSub) (hncSub : isConstB dSub TSub = false)
    (hprior : Lower dSub rootsSub TSub LSub) (hint : Nat)
    (hchk : checkCutEntry dSub rootsSub LSub s ws hint = true) :
    ¬ RunD d (T &&& d) s ws := by
  intro hrun
  simp only [checkCutEntry, Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨hineq, hmatch⟩ := hchk
  cases hrc : runChoices dSub rootsSub ((hint >>> 8) &&& 15) (hint >>> 12) with
  | none => rw [hrc] at hmatch; contradiction
  | some pool =>
    rw [hrc] at hmatch
    have hsup0 : ∀ v ∈ rootsSub, Avail dSub rootsSub v := fun v hv => Or.inr ⟨v, hv, rfl⟩
    obtain ⟨bank, hrb, hsb⟩ := runChoices_sound _ _ 0 rootsSub rootsSub pool rfl hsup0 hrc
    simp only [Nat.zero_add] at hrb
    have hws_av : ∀ w ∈ ws, Avail dSub bank w := by
      intro w hw
      have hav := (availB_iff _ _ _).1 (List.all_eq_true.1 hmatch w hw)
      rcases hav with hc | ⟨v, hv, he⟩
      · exact Or.inl hc
      · exact avail_of_eq he (hsb v hv)
    have hnc' : ¬ IsConst dSub (T &&& d) := by
      intro h; have e : (T &&& d) &&& dSub = TSub &&& dSub := by rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]
      rcases h with h0 | h1
      · exact absurd ((isConstB_iff _ _).2 (Or.inl (e.symm.trans h0))) (by simp [hncSub])
      · exact absurd ((isConstB_iff _ _).2 (Or.inr (e.symm.trans h1))) (by simp [hncSub])
    obtain ⟨q, next, hq, ht, hle⟩ := contraction hdSub hsub hnc' hrun hrb hws_av
    have hL := hprior q next hq (avail_of_eq (by rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]) ht)
    omega

-- covers, eval6, hw256, hk, bsr, bar, bar_all!
def coversP (pairs : List (Nat × Nat)) (s : Nat) (ws : List Nat) : Bool :=
  if ws.length == s + 1 then
    pairs.all (fun p => ws.any (fun w => !w.testBit p.1 && w.testBit p.2))
  else
    pairs.all (fun p => ws.any (fun w => w.testBit p.1 != w.testBit p.2))

theorem coversP_ok {d T s : Nat} (hd : d &&& mask256 = d)
    (pairs : List (Nat × Nat))
    (hpairs : pairs.all (fun p => d.testBit p.1 && d.testBit p.2 && !(T &&& d).testBit p.1 && (T &&& d).testBit p.2) = true)
    {ws : List Nat} (h : RunD d (T &&& d) s ws) : coversP pairs s ws = true := by
  unfold coversP
  by_cases hl : ws.length = s + 1
  · simp only [hl, beq_self_eq_true, ite_true, List.all_eq_true, List.any_eq_true]
    intro ⟨u, v⟩ hm
    have hp := List.all_eq_true.1 hpairs (u, v) hm
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
    by_contra! hall
    have hle := runD_bits_le h hl v u hp.1.1.2 hp.1.1.1 (fun w hw => by
      have hbad := hall w hw
      cases hu : w.testBit u <;> cases hv : w.testBit v <;> simp_all)
    rw [hp.1.2, hp.2] at hle; contradiction
  · simp only [hl, beq_iff_eq, ite_false, List.all_eq_true, List.any_eq_true, bne_iff_ne]
    intro ⟨u, v⟩ hm
    have hp := List.all_eq_true.1 hpairs (u, v) hm
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
    by_contra! hall
    have heq := runD_bits hd h u v hp.1.1.1 hp.1.1.2 hall
    rw [hp.1.2, hp.2] at heq; contradiction

def unorientedCov (pairs : List (Nat × Nat)) (ws : List Nat) : Bool :=
  pairs.all (fun p => ws.any (fun w => w.testBit p.1 != w.testBit p.2))

theorem unorientedCov_ok {d T s : Nat} (hd : d &&& mask256 = d)
    (pairs : List (Nat × Nat))
    (hpairs : pairs.all (fun p => d.testBit p.1 && d.testBit p.2 && !(T &&& d).testBit p.1 && (T &&& d).testBit p.2) = true)
    {ws : List Nat} (h : RunD d (T &&& d) s ws) : unorientedCov pairs ws = true := by
  simp only [unorientedCov, List.all_eq_true, List.any_eq_true, bne_iff_ne]
  intro ⟨u, v⟩ hm
  have hp := List.all_eq_true.1 hpairs (u, v) hm
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
  by_contra! hall
  have heq := runD_bits hd h u v hp.1.1.1 hp.1.1.2 hall
  rw [hp.1.2, hp.2] at heq; contradiction

-- Fast bitmask-decorated covers (150x faster than per-pair testBit!)
def maskP (m : Nat) : Nat := 2 ^ m - 1

def projBit (rs : List Nat) (w : Nat) : Nat :=
  rs.foldr (fun r acc => (acc <<< 1) ||| (if w.testBit r then 1 else 0)) 0

theorem projBit_testBit (rs : List Nat) (w : Nat) (i : Nat) :
    (projBit rs w).testBit i = if h : i < rs.length then w.testBit rs[i] else false := by
  induction rs generalizing i with
  | nil => simp [projBit]
  | cons r rs ih =>
    cases i with
    | zero =>
      simp only [projBit, List.foldr_cons, Nat.testBit_or, Nat.testBit_shiftLeft,
        Nat.not_le.2 Nat.zero_lt_one, decide_false, Bool.false_and, Bool.false_or,
        List.length_cons, Nat.zero_lt_succ, dite_true, List.getElem_cons_zero]
      cases w.testBit r <;> simp
    | succ i =>
      simp only [projBit, List.foldr_cons, Nat.testBit_or, Nat.testBit_shiftLeft,
        Nat.succ_le_succ (Nat.zero_le i), decide_true, Bool.true_and, Nat.add_sub_cancel,
        List.length_cons, Nat.succ_lt_succ_iff, List.getElem_cons_succ]
      have h1 : (if w.testBit r = true then 1 else 0).testBit (i + 1) = false := by
        cases w.testBit r <;> simp [Nat.testBit_succ]
      rw [h1, Bool.or_false]; exact ih i

theorem projBit_negD {dm : Nat} (hd : dm &&& mask256 = dm) {rs : List Nat}
    (hrs : ∀ r ∈ rs, dm.testBit r = true) (w : Nat) :
    projBit rs (negD dm w) = projBit rs w ^^^ maskP rs.length := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [projBit_testBit, Nat.testBit_xor, projBit_testBit, maskP, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < rs.length
  · have hdr := hrs rs[i] (List.getElem_mem hi)
    have hmr : mask256.testBit rs[i] = true := by
      have := congrArg (fun v => v.testBit rs[i]) hd; simp [Nat.testBit_and, hdr] at this; exact this
    simp [hi, negD, hdr, hmr]
  · simp [hi]

theorem projBit_andD {dm : Nat} {rs : List Nat} (hrs : ∀ r ∈ rs, dm.testBit r = true) (a b : Nat) :
    projBit rs (andD dm a b) = projBit rs a &&& projBit rs b := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [projBit_testBit, Nat.testBit_and, projBit_testBit, projBit_testBit]
  by_cases hi : i < rs.length
  · simp [hi, andD, hrs rs[i] (List.getElem_mem hi)]
  · simp [hi]

theorem projBit_orD {dm : Nat} {rs : List Nat} (hrs : ∀ r ∈ rs, dm.testBit r = true) (a b : Nat) :
    projBit rs (orD dm a b) = projBit rs a ||| projBit rs b := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [projBit_testBit, Nat.testBit_or, projBit_testBit, projBit_testBit]
  by_cases hi : i < rs.length
  · simp [hi, orD, hrs rs[i] (List.getElem_mem hi)]
  · simp [hi]

theorem foldl_or_testBit {α : Type} (g : α → Nat) (xs : List α) (acc i : Nat) :
    (xs.foldl (fun a x => a ||| g x) acc).testBit i = (acc.testBit i || xs.any (fun x => (g x).testBit i)) := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, ih, Nat.testBit_or, List.any_cons, Bool.or_assoc]

def coversD (mp s : Nat) (dws : List (Nat × Nat × Nat)) : Bool :=
  if dws.length == s + 1 then
    dws.foldl (fun acc d => acc ||| ((d.2.1 ^^^ mp) &&& d.2.2)) 0 == mp
  else
    dws.foldl (fun acc d => acc ||| (d.2.1 ^^^ d.2.2)) 0 == mp

theorem coversD_eq (pairs : List (Nat × Nat)) (s : Nat) (ws : List Nat) :
    coversD (maskP pairs.length) s (ws.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))) =
      coversP pairs s ws := by
  set r1s := pairs.map Prod.fst
  set r2s := pairs.map Prod.snd
  set mp := maskP pairs.length
  have hr1 : r1s.length = pairs.length := List.length_map _
  have hr2 : r2s.length = pairs.length := List.length_map _
  unfold coversD coversP
  simp only [List.length_map]
  split
  · apply Bool.eq_iff_iff.2
    rw [beq_iff_eq, List.all_eq_true]
    constructor
    · intro heq pr hpr
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hpr
      have hb := congrArg (fun v => v.testBit i) heq
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map] at hb
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one, hi, decide_true] at hb
      obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 hb
      simp only [Function.comp_def, Nat.testBit_and, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true,
        Nat.testBit_two_pow_sub_one, decide_true, Bool.xor_true] at hwt
      exact List.any_eq_true.2 ⟨w, hw, by simpa [r1s, r2s] using hwt⟩
    · intro hall
      apply Nat.eq_of_testBit_eq; intro i
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map]
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one]
      by_cases hi : i < pairs.length
      · simp only [hi, decide_true]
        obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 (hall pairs[i] (List.getElem_mem hi))
        exact List.any_eq_true.2 ⟨w, hw, by
          simp only [Function.comp_def, Nat.testBit_and, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true,
            Nat.testBit_two_pow_sub_one, decide_true, Bool.xor_true, r1s, r2s, List.getElem_map]
          exact hwt⟩
      · simp only [hi, decide_false, List.any_eq_false]
        intro w _
        simp only [Function.comp_def, Nat.testBit_and, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_false,
          Nat.testBit_two_pow_sub_one, decide_false, Bool.xor_false, Bool.and_false, not_false_eq_true, Bool.false_eq_true]
  · apply Bool.eq_iff_iff.2
    rw [beq_iff_eq, List.all_eq_true]
    constructor
    · intro heq pr hpr
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hpr
      have hb := congrArg (fun v => v.testBit i) heq
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map] at hb
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one, hi, decide_true] at hb
      obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 hb
      simp only [Function.comp_def, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true] at hwt
      exact List.any_eq_true.2 ⟨w, hw, by simpa [r1s, r2s, bne] using hwt⟩
    · intro hall
      apply Nat.eq_of_testBit_eq; intro i
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map]
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one]
      by_cases hi : i < pairs.length
      · simp only [hi, decide_true]
        obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 (hall pairs[i] (List.getElem_mem hi))
        exact List.any_eq_true.2 ⟨w, hw, by
          simp only [Function.comp_def, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true, r1s, r2s, List.getElem_map]
          simpa [bne] using hwt⟩
      · simp only [hi, decide_false, List.any_eq_false]
        intro w _
        simp only [Function.comp_def, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_false,
          Bool.xor_false, Bool.false_eq_true, not_false_eq_true]

theorem erase_map_inj {α β : Type} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]
    (f : α → β) (hinj : Function.Injective f) (xs : List α) (a : α) :
    (xs.map f).erase (f a) = (xs.erase a).map f := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.erase_cons]
    by_cases h : x = a
    · subst h; simp
    · have hf : (f x == f a) = false := beq_false_of_ne (fun e => h (hinj e))
      have hx : (x == a) = false := beq_false_of_ne h
      simp [hf, hx, ih]

def value6 (a b c d e f : Bool) : Nat :=
  let x := b.toNat + c.toNat
  let y := (!e).toNat + (!f).toNat
  if a then (if d then y else max x (max y (x + y - 1))) else (if d then 0 else x)

theorem value6_and : ∀ a b c d e f g h i j l m : Bool,
    value6 (a && g) (b && h) (c && i) (d && j) (e && l) (f && m)
      ≤ value6 a b c d e f + value6 g h i j l m := by decide +kernel

theorem value6_or : ∀ a b c d e f g h i j l m : Bool,
    value6 (a || g) (b || h) (c || i) (d || j) (e || l) (f || m)
      ≤ value6 a b c d e f + value6 g h i j l m := by decide +kernel

theorem score_bound {d y s ws} (h : RunD d y s ws) (hl : ws.length = s + 1)
    (v : Nat → Nat) (hand : ∀ a b, v (andD d a b) ≤ v a + v b)
    (hor : ∀ a b, v (orD d a b) ≤ v a + v b) : v y ≤ (ws.map v).sum := by
  induction h using Run.fold with
  | done => simp
  | perm p _ ih => rw [← (p.map v).sum_eq]; exact ih (p.length_eq.trans hl)
  | one save _ _ _ h _ => have hh := run_len h; cases save <;> simp [kept] at hh hl <;> omega
  | two conj ka kb _ _ _ h ih =>
    have hh := run_len h; cases ka <;> cases kb <;> simp [kept] at hh hl <;> try omega
    have ih' := ih (by simp [kept]; omega)
    cases conj <;> simp [kept] at ih' ⊢ <;>
      first | grw [← Nat.add_assoc, ← hand]; exact ih' | grw [← Nat.add_assoc, ← hor]; exact ih'

def eval6 (a b c d e f v : Nat) := value6 (v.testBit a) (v.testBit b) (v.testBit c)
    (v.testBit d) (v.testBit e) (v.testBit f)

theorem eval6_bound {dm y s ws} (h : RunD dm y s ws) (hl : ws.length = s + 1)
    (a b c d e f : Nat)
    (ha : dm.testBit a = true) (hb : dm.testBit b = true) (hc : dm.testBit c = true)
    (hd : dm.testBit d = true) (he : dm.testBit e = true) (hf : dm.testBit f = true) :
    eval6 a b c d e f y ≤ (ws.map (eval6 a b c d e f)).sum := by
  apply score_bound h hl
  · intro v w
    simpa only [eval6, andD, Nat.testBit_and, ha, hb, hc, hd, he, hf, Bool.and_true] using value6_and
      (v.testBit a) (v.testBit b) (v.testBit c) (v.testBit d) (v.testBit e) (v.testBit f)
      (w.testBit a) (w.testBit b) (w.testBit c) (w.testBit d) (w.testBit e) (w.testBit f)
  · intro v w
    simpa only [eval6, orD, Nat.testBit_and, Nat.testBit_or, ha, hb, hc, hd, he, hf, Bool.and_true] using value6_or
      (v.testBit a) (v.testBit b) (v.testBit c) (v.testBit d) (v.testBit e) (v.testBit f)
      (w.testBit a) (w.testBit b) (w.testBit c) (w.testBit d) (w.testBit e) (w.testBit f)

def sumBelow (v : Nat → Nat) : List Nat → Nat → Bool
  | [], n => n != 0
  | w :: ws, n => decide (v w < n) && sumBelow v ws (n - v w)

theorem sumBelow_iff (v : Nat → Nat) (ws : List Nat) (n : Nat) :
    sumBelow v ws n = true ↔ (ws.map v).sum < n := by
  induction ws generalizing n with
  | nil => simp [sumBelow]
  | cons w ws ih => rw [sumBelow, Bool.and_eq_true, decide_eq_true_eq, ih, List.map_cons, List.sum_cons]; omega

def scoreCheck (dm y s : Nat) (ws : List Nat) (code : Nat) : Bool :=
  let a := code &&& 255
  let b := (code >>> 8) &&& 255
  let c := (code >>> 16) &&& 255
  let d := (code >>> 24) &&& 255
  let e := (code >>> 32) &&& 255
  let f := (code >>> 40) &&& 255
  dm.testBit a && dm.testBit b && dm.testBit c && dm.testBit d && dm.testBit e && dm.testBit f &&
    ws.length == s + 1 && sumBelow (eval6 a b c d e f) ws (eval6 a b c d e f y)

theorem scoreCheck_no {dm y s ws} (h : RunD dm y s ws) (code : Nat) :
    scoreCheck dm y s ws code = false := by
  unfold scoreCheck
  by_cases hok : dm.testBit (code &&& 255) = true ∧ dm.testBit ((code >>> 8) &&& 255) = true ∧
      dm.testBit ((code >>> 16) &&& 255) = true ∧ dm.testBit ((code >>> 24) &&& 255) = true ∧
      dm.testBit ((code >>> 32) &&& 255) = true ∧ dm.testBit ((code >>> 40) &&& 255) = true ∧
      ws.length = s + 1
  · obtain ⟨ha, hb, hc, hd, he, hf, hl⟩ := hok
    simp only [ha, hb, hc, hd, he, hf, hl, beq_self_eq_true, Bool.true_and]
    by_contra hbad
    have hsum := (sumBelow_iff _ _ _).1 (Bool.eq_true_of_not_eq_false hbad)
    exact (Nat.not_lt_of_ge (eval6_bound h hl _ _ _ _ _ _ ha hb hc hd he hf)) hsum
  · by_contra hbad
    have ht := Bool.eq_true_of_not_eq_false hbad
    simp only [Bool.and_eq_true, beq_iff_eq] at ht
    exact hok ⟨ht.1.1.1.1.1.1.1, ht.1.1.1.1.1.1.2, ht.1.1.1.1.1.2, ht.1.1.1.1.2, ht.1.1.1.2, ht.1.1.2, ht.1.2⟩

def scr (dm y s : Nat) (pool : List Nat) (zs : List Nat) : Bool :=
  zs.length == s + 1 && pool.any (scoreCheck dm y s zs)

theorem scr_no {dm y s : Nat} (pool : List Nat) {zs : List Nat}
    (h : RunD dm y s zs) : scr dm y s pool zs = false := by
  unfold scr; rw [Bool.and_eq_false_iff]; right; rw [List.any_eq_false]
  intro x _; rw [scoreCheck_no h x]; simp

def nextD (dm : Nat) (slack : Nat) (ws : List Nat) (f : List Nat → Bool) : Bool :=
  ws.any fun a =>
    let ra := ws.erase a
    (slack ≥ 1 &&
      (let w := negD dm a
       w != 0 && w != dm && !(ws.contains w) &&
         (f (w :: ra) || (slack ≥ 2 && f (w :: a :: ra))))) ||
    ra.any fun b =>
      a ≤ b && (let r := ra.erase b
        [false, true].any fun conj =>
          let w := if conj then andD dm a b else orD dm a b
          w != 0 && w != dm && !(ws.contains w) &&
            (f (w :: r) || (slack ≥ 1 && (f (w :: a :: r) || f (w :: b :: r))) ||
              (slack ≥ 2 && f (w :: a :: b :: r))))

theorem nextD_one {dm y a rest} {save : Bool} {s ws} (p : (a :: rest).Perm ws)
    (h0 : negD dm a ≠ 0) (hd : negD dm a ≠ dm) (hnm : negD dm a ∉ (a :: rest))
    (h : RunD dm y s (negD dm a :: kept save a rest))
    (f : List Nat → Bool) (hf : ∀ ys, RunD dm y s ys → f ys = true) :
    nextD dm (s + 2 - ws.length) ws f = true := by
  have ha := p.mem_iff.1 List.mem_cons_self
  have pr : rest.Perm (ws.erase a) := (p.trans (List.perm_cons_erase ha)).cons_inv
  have hh := run_len h; have hl := p.length_eq; simp only [List.length_cons] at hl hh
  have hsl : 1 ≤ s + 2 - ws.length := by cases save <;> simp [kept] at hh <;> omega
  have hnc : ws.contains (negD dm a) = false := by
    cases h : ws.contains (negD dm a) with
    | false => rfl
    | true => exact absurd (p.mem_iff.2 (by simpa using h)) hnm
  have h0b : (negD dm a != 0) = true := bne_iff_ne.2 h0
  have hdb : (negD dm a != dm) = true := bne_iff_ne.2 hd
  apply List.any_eq_true.2 ⟨a, ha, ?_⟩
  rw [Bool.or_eq_true]; left; rw [Bool.and_eq_true]; refine ⟨decide_eq_true hsl, ?_⟩
  simp only [h0b, hdb, hnc, Bool.not_false, Bool.true_and]
  have ht := hf _ (Run.perm ((keep_perm pr save a).cons _) h)
  cases save with
  | false => simp [kept] at ht; simp [ht]
  | true => simp [kept] at ht hh; simp [ht, show 2 ≤ s + 2 - ws.length by omega]

theorem nextD_two_sorted {dm y a b rest} {conj ka kb : Bool} {s ws} (hab : a ≤ b)
    (p : (a :: b :: rest).Perm ws)
    (h0 : (if conj then andD dm a b else orD dm a b) ≠ 0)
    (hd : (if conj then andD dm a b else orD dm a b) ≠ dm)
    (hnm : (if conj then andD dm a b else orD dm a b) ∉ (a :: b :: rest))
    (h : RunD dm y s ((if conj then andD dm a b else orD dm a b) :: kept ka a (kept kb b rest)))
    (f : List Nat → Bool) (hf : ∀ ys, RunD dm y s ys → f ys = true) :
    nextD dm (s + 2 - ws.length) ws f = true := by
  have ha := p.mem_iff.1 List.mem_cons_self
  have pp := (p.trans (List.perm_cons_erase ha)).cons_inv
  have hb := pp.mem_iff.1 List.mem_cons_self
  have pr := (pp.trans (List.perm_cons_erase hb)).cons_inv
  have hh := run_len h; have hl := p.length_eq; simp only [List.length_cons] at hl hh
  have hnc : ws.contains (if conj then andD dm a b else orD dm a b) = false := by
    cases h : ws.contains (if conj then andD dm a b else orD dm a b) with
    | false => rfl
    | true => exact absurd (p.mem_iff.2 (by simpa using h)) hnm
  have h0b : ((if conj then andD dm a b else orD dm a b) != 0) = true := bne_iff_ne.2 h0
  have hdb : ((if conj then andD dm a b else orD dm a b) != dm) = true := bne_iff_ne.2 hd
  apply List.any_eq_true.2 ⟨a, ha, ?_⟩
  rw [Bool.or_eq_true]; right; apply List.any_eq_true.2 ⟨b, hb, ?_⟩
  rw [Bool.and_eq_true]; refine ⟨decide_eq_true hab, ?_⟩
  apply List.any_eq_true.2 ⟨conj, by cases conj <;> simp, ?_⟩
  simp only [h0b, hdb, hnc, Bool.not_false, Bool.true_and]
  have ht := hf _ (Run.perm ((keep_perm (keep_perm pr kb b) ka a).cons _) h)
  cases ka <;> cases kb <;> simp [kept] at ht hh <;>
    simp only [ht, Bool.true_or, Bool.or_true, Bool.and_true] <;>
    first | (simp [show 2 ≤ s + 2 - ws.length by omega]) | (simp [show 1 ≤ s + 2 - ws.length by omega])

theorem nextD_two {dm y a b rest} {conj ka kb : Bool} {s ws} (p : (a :: b :: rest).Perm ws)
    (h0 : (if conj then andD dm a b else orD dm a b) ≠ 0)
    (hd : (if conj then andD dm a b else orD dm a b) ≠ dm)
    (hnm : (if conj then andD dm a b else orD dm a b) ∉ (a :: b :: rest))
    (h : RunD dm y s ((if conj then andD dm a b else orD dm a b) :: kept ka a (kept kb b rest)))
    (f : List Nat → Bool) (hf : ∀ ys, RunD dm y s ys → f ys = true) :
    nextD dm (s + 2 - ws.length) ws f = true := by
  rcases le_total a b with hab | hba
  · exact nextD_two_sorted hab p h0 hd hnm h f hf
  · have he : (if conj then andD dm a b else orD dm a b) = (if conj then andD dm b a else orD dm b a) := by
      cases conj <;> simp [andD, orD, Nat.and_comm, Nat.or_comm]
    have hnm' : (if conj then andD dm b a else orD dm b a) ∉ (b :: a :: rest) := by
      rw [← he]; intro hm; exact hnm ((List.Perm.swap _ _ _).mem_iff.1 hm)
    apply nextD_two_sorted (conj := conj) (ka := kb) (kb := ka) hba ((List.Perm.swap _ _ _).trans p)
      (he ▸ h0) (he ▸ hd) hnm' _ f hf
    rw [he] at h; apply Run.perm (List.Perm.cons _ ?_) h
    cases ka <;> cases kb <;> simp [kept]; exact List.Perm.swap _ _ _

theorem nextD_complete {dm y t ws} (h : RunD dm y t ws) :
    ∀ s, t = s + 1 → ∀ zs, ws.Perm zs → ∀ f : List Nat → Bool,
      (∀ ys, RunD dm y s ys → f ys = true) →
      nextD dm (s + 2 - zs.length) zs f = true := by
  induction h using Run.fold with
  | done => simp
  | perm p _ ih => intro s he zs q; exact ih s he zs (p.trans q)
  | one save h0 hd hnm h _ => intro s he zs p f hf; cases he; exact nextD_one p h0 hd hnm h f hf
  | two conj ka kb h0 hd hnm h _ => intro s he zs p f hf; cases he; exact nextD_two p h0 hd hnm h f hf

def span (f : Nat → Bool) : Nat → Nat → Bool
  | 0, _ => true
  | n + 1, i => f i && span f n (i + 1)

theorem span_ok {f n o} (h : span f n o = true) : ∀ i, o ≤ i → i < o + n → f i = true := by
  induction n generalizing o with
  | zero => omega
  | succ n ih =>
    simp only [span, Bool.and_eq_true] at h; intro i hi hj
    rcases Nat.eq_or_lt_of_le hi with rfl | hi
    · exact h.1
    · exact ih h.2 i (by omega) (by omega)

theorem range_split {P : Nat → Prop} {lo mid hi : Nat}
    (h1 : ∀ i, lo ≤ i → i < mid → P i) (h2 : ∀ i, mid ≤ i → i < hi → P i) :
    ∀ i, lo ≤ i → i < hi → P i := fun i hlo hhi =>
  if h : i < mid then h1 i hlo h else h2 i (Nat.le_of_not_lt h) hhi

def fld (T w i : Nat) : Nat :=
  (T >>> (w * i)) &&& (if w == 32 then 4294967295 else if w == 52 then 4503599627370495 else if w == 256 then mask256 else 2 ^ w - 1)

def bsr (read : Nat → Nat) (h : Nat) : Nat → Nat → Nat → Nat
  | 0, lo, _ => lo
  | f + 1, lo, hi =>
    if lo + 1 < hi then
      (if read ((lo + hi) / 2) ≤ h then bsr read h f ((lo + hi) / 2) hi
       else bsr read h f lo ((lo + hi) / 2))
    else lo

def hw256 (seed w : Nat) : Nat :=
  let x := (((w &&& 4294967295) ^^^ seed) * 2654435761 +
            (((w >>> 32) &&& 4294967295) ^^^ seed) * 2246822519 +
            (((w >>> 64) &&& 4294967295) ^^^ seed) * 3266489917 +
            (((w >>> 96) &&& 4294967295) ^^^ seed) * 668265263 +
            (((w >>> 128) &&& 4294967295) ^^^ seed) * 374761393 +
            (((w >>> 160) &&& 4294967295) ^^^ seed) * 1274126177 +
            (((w >>> 192) &&& 4294967295) ^^^ seed) * 2869860233 +
            (((w >>> 224) &&& 4294967295) ^^^ seed) * 1640531527) &&& 4294967295
  let y := ((x ^^^ (x >>> 16)) * 2246822519) &&& 4294967295
  ((y ^^^ (y >>> 13)) * 3266489917) &&& 4294967295

def hz (seed : Nat) : List Nat → Nat
  | [] => 0
  | w :: t => hw256 seed w + hz seed t

def hk (seed : Nat) (zs : List Nat) : Nat := hz seed zs &&& 4294967295

def found (S : Nat → Nat → List Nat) (N : Nat → Nat) (idx : Nat → List Nat → Nat)
    (s : Nat) (zs : List Nat) : Bool :=
  decide (idx s zs < N s) && zs.isPerm (S s (idx s zs))

def foundH (S : Nat → Nat → List Nat) (N : Nat → Nat) (htAt : Nat → Nat → Nat)
    (idxH : Nat → Nat → Nat) (s h : Nat) (zs : List Nat) : Bool :=
  let i := idxH s h
  decide (i < N s) && (htAt s i == h) && zs.isPerm (S s i)

def nextD_decor (dm mp : Nat) (slack : Nat) (dws : List (Nat × Nat × Nat))
    (f : List (Nat × Nat × Nat) → Bool) : Bool :=
  dws.any fun da =>
    let a := da.1
    let ra := dws.erase da
    (slack ≥ 1 &&
      (let w := negD dm a
       w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
         let dw := (w, da.2.1 ^^^ mp, da.2.2 ^^^ mp)
         (f (dw :: ra) || (slack ≥ 2 && f (dw :: da :: ra))))) ||
    ra.any fun db =>
      let b := db.1
      a ≤ b && (let r := ra.erase db
        [false, true].any fun conj =>
          let w := if conj then andD dm a b else orD dm a b
          w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
            let dw := if conj then (w, da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                      else (w, da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
            (f (dw :: r) || (slack ≥ 1 && (f (dw :: da :: r) || f (dw :: db :: r))) ||
              (slack ≥ 2 && f (dw :: da :: db :: r))))

theorem nextD_decor_gen (dm mp : Nat) (dec : Nat → Nat × Nat × Nat)
    (hfst : ∀ w, (dec w).1 = w)
    (hneg : ∀ a, (negD dm a, (dec a).2.1 ^^^ mp, (dec a).2.2 ^^^ mp) = dec (negD dm a))
    (hbin : ∀ (c : Bool) a b,
      (if c then (if c then andD dm a b else orD dm a b, (dec a).2.1 &&& (dec b).2.1, (dec a).2.2 &&& (dec b).2.2)
       else (if c then andD dm a b else orD dm a b, (dec a).2.1 ||| (dec b).2.1, (dec a).2.2 ||| (dec b).2.2)) =
      dec (if c then andD dm a b else orD dm a b))
    (slack : Nat) (ws : List Nat) (g : List (Nat × Nat × Nat) → Bool) :
    nextD_decor dm mp slack (ws.map dec) g = nextD dm slack ws (fun zs => g (zs.map dec)) := by
  have hinj : Function.Injective dec := fun x y h => by rw [← hfst x, ← hfst y, h]
  have herase : ∀ (l : List Nat) x, (l.map dec).erase (dec x) = (l.erase x).map dec :=
    fun l x => erase_map_inj dec hinj l x
  have hcont : ∀ (l : List Nat) w, (l.map dec).any (fun x => x.1 == w) = l.contains w := by
    intro l w; apply Bool.eq_iff_iff.2; simp [hfst]
  unfold nextD_decor nextD
  simp only [List.any_map, Function.comp_def, hfst, herase, hcont, hneg, hbin, List.map_cons]

theorem nextD_decor_eq {dm : Nat} (hd : dm &&& mask256 = dm)
    (pairs : List (Nat × Nat))
    (hr1 : ∀ r ∈ pairs.map Prod.fst, dm.testBit r = true)
    (hr2 : ∀ r ∈ pairs.map Prod.snd, dm.testBit r = true)
    (slack : Nat) (ws : List Nat) (g : List (Nat × Nat × Nat) → Bool) :
    let dec := fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w)
    nextD_decor dm (maskP pairs.length) slack (ws.map dec) g =
      nextD dm slack ws (fun zs => g (zs.map dec)) := by
  intro dec
  apply nextD_decor_gen
  · intro w; rfl
  · intro a
    simp only [dec, projBit_negD hd hr1, projBit_negD hd hr2, List.length_map]
  · intro c a b
    cases c <;> simp only [dec, ↓reduceIte, Bool.false_eq_true, projBit_andD hr1, projBit_andD hr2,
      projBit_orD hr1, projBit_orD hr2]

def colB (mp : Nat) (d : Bool) (p : Nat × Nat) : Nat :=
  if d then (p.1 ^^^ mp) &&& p.2 else p.1 ^^^ p.2

def addC (x : Nat) (c : Nat × Nat × Nat) : Nat × Nat × Nat :=
  (c.1 ||| x, c.2.1 ||| (c.1 &&& x), c.2.2 ||| (c.2.1 &&& x))

def cov3 (mp : Nat) (d : Bool) (dws : List (Nat × Nat × Nat)) : Nat × Nat × Nat :=
  dws.foldl (fun c dw => addC (colB mp d dw.2) c) (0, 0, 0)

def takeOne (c : Nat × Nat × Nat) (x : Nat) : Nat := (c.1 ^^^ x) ||| c.2.1
def takeTwo (c : Nat × Nat × Nat) (x y : Nat) : Nat :=
  (c.1 ^^^ (x ||| y)) ||| (c.2.1 &&& (x ^^^ y)) ||| c.2.2

theorem cov3_bit (mp : Nat) (d : Bool) (dws : List (Nat × Nat × Nat)) (i : Nat) :
    let k := dws.countP (fun dw => (colB mp d dw.2).testBit i)
    (cov3 mp d dws).1.testBit i = decide (1 ≤ k) ∧
    (cov3 mp d dws).2.1.testBit i = decide (2 ≤ k) ∧
    (cov3 mp d dws).2.2.testBit i = decide (3 ≤ k) := by
  have hgen : ∀ (xs : List (Nat × Nat × Nat)) (c : Nat × Nat × Nat) (k0 : Nat),
      (c.1.testBit i = decide (1 ≤ k0) ∧ c.2.1.testBit i = decide (2 ≤ k0) ∧ c.2.2.testBit i = decide (3 ≤ k0)) →
      let k := k0 + xs.countP (fun dw => (colB mp d dw.2).testBit i)
      (xs.foldl (fun acc dw => addC (colB mp d dw.2) acc) c).1.testBit i = decide (1 ≤ k) ∧
      (xs.foldl (fun acc dw => addC (colB mp d dw.2) acc) c).2.1.testBit i = decide (2 ≤ k) ∧
      (xs.foldl (fun acc dw => addC (colB mp d dw.2) acc) c).2.2.testBit i = decide (3 ≤ k) := by
    intro xs
    induction xs with
    | nil => intro c k0 ⟨h1, h2, h3⟩; simp [h1, h2, h3]
    | cons dw xs ih =>
      intro c k0 ⟨h1, h2, h3⟩
      simp only [List.foldl_cons, List.countP_cons]
      have hc : (addC (colB mp d dw.2) c).1.testBit i =
            decide (1 ≤ k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) ∧
          (addC (colB mp d dw.2) c).2.1.testBit i =
            decide (2 ≤ k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) ∧
          (addC (colB mp d dw.2) c).2.2.testBit i =
            decide (3 ≤ k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) := by
        simp only [addC, Nat.testBit_or, Nat.testBit_and, h1, h2, h3]
        cases hb : (colB mp d dw.2).testBit i <;>
          rcases k0 with _ | _ | _ | k0 <;>
          simp [hb, Nat.le_add_left]
      have ih' := ih (addC (colB mp d dw.2) c) (k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) hc
      cases hb : (colB mp d dw.2).testBit i <;> simp only [hb, ↓reduceIte, Bool.false_eq_true, Nat.add_zero] at ih' ⊢
      · exact ih'
      · simpa only [Nat.add_assoc, Nat.add_comm 1] using ih'
  simpa only [cov3, Nat.zero_testBit, Nat.zero_add] using hgen dws (0, 0, 0) 0 (by simp)

theorem cov3_perm (mp : Nat) (d : Bool) {xs ys : List (Nat × Nat × Nat)} (p : xs.Perm ys) :
    cov3 mp d xs = cov3 mp d ys := by
  have heq : ∀ i, (cov3 mp d xs).1.testBit i = (cov3 mp d ys).1.testBit i ∧
      (cov3 mp d xs).2.1.testBit i = (cov3 mp d ys).2.1.testBit i ∧
      (cov3 mp d xs).2.2.testBit i = (cov3 mp d ys).2.2.testBit i := by
    intro i
    obtain ⟨a1, a2, a3⟩ := cov3_bit mp d xs i
    obtain ⟨b1, b2, b3⟩ := cov3_bit mp d ys i
    rw [p.countP_eq] at a1 a2 a3
    exact ⟨a1.trans b1.symm, a2.trans b2.symm, a3.trans b3.symm⟩
  apply Prod.ext
  · exact Nat.eq_of_testBit_eq (fun i => (heq i).1)
  · apply Prod.ext
    · exact Nat.eq_of_testBit_eq (fun i => (heq i).2.1)
    · exact Nat.eq_of_testBit_eq (fun i => (heq i).2.2)

theorem takeOne_eq (mp : Nat) (d : Bool) (a : Nat × Nat × Nat) (rest : List (Nat × Nat × Nat)) :
    takeOne (cov3 mp d (a :: rest)) (colB mp d a.2) = (cov3 mp d rest).1 := by
  apply Nat.eq_of_testBit_eq; intro i
  obtain ⟨h1, h2, _⟩ := cov3_bit mp d (a :: rest) i
  obtain ⟨r1, _, _⟩ := cov3_bit mp d rest i
  simp only [takeOne, Nat.testBit_or, Nat.testBit_xor, h1, h2, r1, List.countP_cons]
  set k := rest.countP (fun dw => (colB mp d dw.2).testBit i)
  cases ha : (colB mp d a.2).testBit i <;> simp only [ha, Bool.false_eq_true, ↓reduceIte] <;>
    rcases k with _ | _ | _ | k
  · decide
  · decide
  · decide
  · simp only [show 1 ≤ k + 3 by omega, show 2 ≤ k + 3 by omega, decide_true, Bool.xor_false, Bool.or_true]
  · decide
  · decide
  · decide
  · simp only [show 1 ≤ k + 3 + 1 by omega, show 2 ≤ k + 3 + 1 by omega, show 1 ≤ k + 3 by omega,
      decide_true, Bool.xor_true, Bool.or_true, Bool.or_false]

theorem takeTwo_eq (mp : Nat) (d : Bool) (a b : Nat × Nat × Nat) (rest : List (Nat × Nat × Nat)) :
    takeTwo (cov3 mp d (a :: b :: rest)) (colB mp d a.2) (colB mp d b.2) = (cov3 mp d rest).1 := by
  apply Nat.eq_of_testBit_eq; intro i
  obtain ⟨h1, h2, h3⟩ := cov3_bit mp d (a :: b :: rest) i
  obtain ⟨r1, _, _⟩ := cov3_bit mp d rest i
  simp only [takeTwo, Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor, h1, h2, h3, r1, List.countP_cons]
  set k := rest.countP (fun dw => (colB mp d dw.2).testBit i)
  cases ha : (colB mp d a.2).testBit i <;> cases hb : (colB mp d b.2).testBit i <;>
    simp only [ha, hb, Bool.false_eq_true, ↓reduceIte] <;>
    rcases k with _ | _ | _ | k <;>
    (first | decide | simp only [
      show 1 ≤ k + 3 by omega, show 2 ≤ k + 3 by omega, show 3 ≤ k + 3 by omega,
      show 1 ≤ k + 3 + 1 by omega, show 2 ≤ k + 3 + 1 by omega, show 3 ≤ k + 3 + 1 by omega,
      show 1 ≤ k + 3 + 1 + 1 by omega, show 2 ≤ k + 3 + 1 + 1 by omega, show 3 ≤ k + 3 + 1 + 1 by omega,
      decide_true, Bool.xor_true, Bool.xor_false, Bool.or_true, Bool.or_false, Bool.and_true, Bool.and_false])

theorem cov3_coversD (mp s : Nat) (dw : Nat × Nat × Nat) (rest : List (Nat × Nat × Nat)) :
    let d := (dw :: rest).length == s + 1
    ((cov3 mp d rest).1 ||| colB mp d dw.2 == mp) = coversD mp s (dw :: rest) := by
  intro d
  have e : ∀ b : Bool, ((cov3 mp b rest).1 ||| colB mp b dw.2) =
      (dw :: rest).foldl (fun acc x => acc ||| colB mp b x.2) 0 := by
    intro b; apply Nat.eq_of_testBit_eq; intro i
    obtain ⟨h1, _, _⟩ := cov3_bit mp b rest i
    rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, Nat.testBit_or, h1, List.any_cons]
    have hp : decide (1 ≤ rest.countP (fun dw => (colB mp b dw.2).testBit i)) =
        rest.any (fun x => (colB mp b x.2).testBit i) := by
      rw [Bool.eq_iff_iff, decide_eq_true_eq, Nat.succ_le_iff, List.countP_pos_iff, List.any_eq_true]
    rw [hp, Bool.or_comm]
  have hf : ∀ b : Bool, (cov3 mp b rest).1 ||| colB mp b dw.2 =
      (dw :: rest).foldl (fun acc x => acc ||| (if b then (x.2.1 ^^^ mp) &&& x.2.2 else x.2.1 ^^^ x.2.2)) 0 := by
    intro b; simpa only [colB] using e b
  unfold coversD
  dsimp only [d]
  cases (dw :: rest).length == s + 1
  · simpa only [Bool.false_eq_true, ↓reduceIte] using congrArg (· == mp) (hf false)
  · simpa only [↓reduceIte] using congrArg (· == mp) (hf true)

def nextD_cov (dm mp s slack : Nat) (dws : List (Nat × Nat × Nat))
    (f : List (Nat × Nat × Nat) → Bool) : Bool :=
  let len := dws.length
  let covF := cov3 mp false dws
  let covT := cov3 mp true dws
  let du0 := len == s + 1
  let du1 := len + 1 == s + 1
  let db0 := len - 1 == s + 1
  let db1 := len == s + 1
  let db2 := len + 1 == s + 1
  dws.any fun da =>
    let a := da.1
    (slack ≥ 1 &&
      (let pneg := (da.2.1 ^^^ mp, da.2.2 ^^^ mp)
       let uok0 := (takeOne (if du0 then covT else covF) (colB mp du0 da.2) ||| colB mp du0 pneg) == mp
       let uok1 := slack ≥ 2 && (((if du1 then covT.1 else covF.1) ||| colB mp du1 pneg) == mp)
       (uok0 || uok1) &&
       (let w := negD dm a
        w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
          let dw := (w, pneg)
          let ra := dws.erase da
          ((uok0 && f (dw :: ra)) || (uok1 && f (dw :: da :: ra)))))) ||
    (dws.erase da).any fun db =>
      let b := db.1
      a ≤ b &&
        [false, true].any fun conj =>
          let pz := if conj then (da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                    else (da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
          let ok0 := (takeTwo (if db0 then covT else covF) (colB mp db0 da.2) (colB mp db0 db.2) ||| colB mp db0 pz) == mp
          let ok1a := slack ≥ 1 && ((takeOne (if db1 then covT else covF) (colB mp db1 db.2) ||| colB mp db1 pz) == mp)
          let ok1b := slack ≥ 1 && ((takeOne (if db1 then covT else covF) (colB mp db1 da.2) ||| colB mp db1 pz) == mp)
          let ok2 := slack ≥ 2 && (((if db2 then covT.1 else covF.1) ||| colB mp db2 pz) == mp)
          (ok0 || ok1a || ok1b || ok2) &&
          (let w := if conj then andD dm a b else orD dm a b
           w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
             let dw := (w, pz)
             let r := (dws.erase da).erase db
             ((ok0 && f (dw :: r)) || (ok1a && f (dw :: da :: r)) || (ok1b && f (dw :: db :: r)) || (ok2 && f (dw :: da :: db :: r))))

theorem nextD_cov_eq (dm mp s slack : Nat) (dws : List (Nat × Nat × Nat))
    (g : List (Nat × Nat × Nat) → Bool) :
    nextD_cov dm mp s slack dws g =
      nextD_decor dm mp slack dws (fun dzs => coversD mp s dzs && g dzs) := by
  unfold nextD_cov nextD_decor
  dsimp only
  apply Bool.eq_iff_iff.2; simp only [List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true]
  constructor
  · rintro ⟨da, hda, hrest⟩
    refine ⟨da, hda, ?_⟩
    rcases hrest with ⟨hsl, _, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩ | ⟨db, hdb, hab, conj, hcj, _, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩
    · left
      refine ⟨hsl, ⟨⟨hw0, hwdm⟩, hnw⟩, ?_⟩
      set dw := (negD dm da.1, da.2.1 ^^^ mp, da.2.2 ^^^ mp)
      set ra := dws.erase da
      have hp : dws.Perm (da :: ra) := List.perm_cons_erase hda
      have hcov0 : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: ra) := by
        have hl : (dw :: ra).length = dws.length := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc0 := cov3_coversD mp s dw ra
        rw [hl] at hc0
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc0 ⊢
        · rw [hc false, takeOne_eq, hc0]
        · rw [hc true, takeOne_eq, hc0]
      have hcov1 :
          (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
            colB mp (dws.length + 1 == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: da :: ra) := by
        have hl : (dw :: da :: ra).length = dws.length + 1 := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc1 := cov3_coversD mp s dw (da :: ra)
        rw [hl] at hc1
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc1 ⊢
        · rw [hc false, hc1]
        · rw [hc true, hc1]
      rcases hfx with ⟨hu0, hf0⟩ | ⟨⟨hsl2, hu1⟩, hf1⟩
      · left; exact ⟨hcov0 ▸ hu0, hf0⟩
      · right; exact ⟨hsl2, hcov1 ▸ hu1, hf1⟩
    · right
      refine ⟨db, hdb, hab, conj, hcj, ⟨⟨hw0, hwdm⟩, hnw⟩, ?_⟩
      set pz := if conj then (da.2.1 &&& db.2.1, da.2.2 &&& db.2.2) else (da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
      set w := if conj then andD dm da.1 db.1 else orD dm da.1 db.1
      set dw := (w, pz)
      have hdw : (if conj = true then (w, da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                  else (w, da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)) = dw := by cases conj <;> rfl
      simp only [hdw]
      set ra := dws.erase da
      set r := ra.erase db
      have hp : dws.Perm (da :: db :: r) := (List.perm_cons_erase hda).trans (List.Perm.cons _ (List.perm_cons_erase hdb))
      have hlen_r : (dw :: r).length = dws.length - 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_a : (dw :: da :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_b : (dw :: db :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_ab : (dw :: da :: db :: r).length = dws.length + 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hc2 : ∀ d, cov3 mp d dws = cov3 mp d (da :: db :: r) := fun d => cov3_perm mp d hp
      have hcov0 := cov3_coversD mp s dw r
      rw [hlen_r] at hcov0
      have hcov0' : ((takeTwo (if dws.length - 1 == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length - 1 == s + 1) da.2) (colB mp (dws.length - 1 == s + 1) db.2) |||
          colB mp (dws.length - 1 == s + 1) pz) == mp) = coversD mp s (dw :: r) := by
        cases hd : (dws.length - 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov0 ⊢
        · rw [hc2 false, takeTwo_eq, hcov0]
        · rw [hc2 true, takeTwo_eq, hcov0]
      have hc_a : ∀ d, cov3 mp d dws = cov3 mp d (db :: da :: r) :=
        fun d => cov3_perm mp d (hp.trans (List.Perm.swap _ _ _))
      have hcov1a := cov3_coversD mp s dw (da :: r)
      rw [hlen_a] at hcov1a
      have hcov1a' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) db.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: da :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1a ⊢
        · rw [hc_a false, takeOne_eq, hcov1a]
        · rw [hc_a true, takeOne_eq, hcov1a]
      have hcov1b := cov3_coversD mp s dw (db :: r)
      rw [hlen_b] at hcov1b
      have hcov1b' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: db :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1b ⊢
        · rw [hc2 false, takeOne_eq, hcov1b]
        · rw [hc2 true, takeOne_eq, hcov1b]
      have hcov2 := cov3_coversD mp s dw (da :: db :: r)
      rw [hlen_ab] at hcov2
      have hcov2' : (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
          colB mp (dws.length + 1 == s + 1) pz) == mp) = coversD mp s (dw :: da :: db :: r) := by
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov2 ⊢
        · rw [hc2 false, hcov2]
        · rw [hc2 true, hcov2]
      rcases hfx with ((⟨hu0, hf0⟩ | ⟨⟨hsl1, hu1a⟩, hf1a⟩) | ⟨⟨hsl1, hu1b⟩, hf1b⟩) | ⟨⟨hsl2, hu2⟩, hf2⟩
      · left; left; exact ⟨hcov0' ▸ hu0, hf0⟩
      · left; right; exact ⟨hsl1, Or.inl ⟨hcov1a' ▸ hu1a, hf1a⟩⟩
      · left; right; exact ⟨hsl1, Or.inr ⟨hcov1b' ▸ hu1b, hf1b⟩⟩
      · right; exact ⟨hsl2, hcov2' ▸ hu2, hf2⟩
  · rintro ⟨da, hda, hrest⟩
    refine ⟨da, hda, ?_⟩
    rcases hrest with ⟨hsl, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩ | ⟨db, hdb, hab, conj, hcj, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩
    · left
      set dw := (negD dm da.1, da.2.1 ^^^ mp, da.2.2 ^^^ mp)
      set ra := dws.erase da
      have hp : dws.Perm (da :: ra) := List.perm_cons_erase hda
      have hcov0 : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: ra) := by
        have hl : (dw :: ra).length = dws.length := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc0 := cov3_coversD mp s dw ra; rw [hl] at hc0
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc0 ⊢
        · rw [hc false, takeOne_eq, hc0]
        · rw [hc true, takeOne_eq, hc0]
      have hcov1 : (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
            colB mp (dws.length + 1 == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: da :: ra) := by
        have hl : (dw :: da :: ra).length = dws.length + 1 := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc1 := cov3_coversD mp s dw (da :: ra); rw [hl] at hc1
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc1 ⊢
        · rw [hc false, hc1]
        · rw [hc true, hc1]
      rcases hfx with ⟨hc0, hg0⟩ | ⟨hsl2, hc1, hg1⟩
      · have hu0 : ((takeOne _ _ ||| _) == mp) = true := hcov0.symm ▸ hc0
        exact ⟨hsl, Or.inl hu0, ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl ⟨hu0, hg0⟩⟩
      · have hu1 : ((_ ||| _) == mp) = true := hcov1.symm ▸ hc1
        exact ⟨hsl, Or.inr ⟨hsl2, hu1⟩, ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inr ⟨⟨hsl2, hu1⟩, hg1⟩⟩
    · right
      refine ⟨db, hdb, hab, conj, hcj, ?_⟩
      set pz := if conj then (da.2.1 &&& db.2.1, da.2.2 &&& db.2.2) else (da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
      set w := if conj then andD dm da.1 db.1 else orD dm da.1 db.1
      set dw := (w, pz)
      have hdw : (if conj = true then (w, da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                  else (w, da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)) = dw := by cases conj <;> rfl
      simp only [hdw] at hfx
      set ra := dws.erase da
      set r := ra.erase db
      have hp : dws.Perm (da :: db :: r) := (List.perm_cons_erase hda).trans (List.Perm.cons _ (List.perm_cons_erase hdb))
      have hlen_r : (dw :: r).length = dws.length - 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_a : (dw :: da :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_b : (dw :: db :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_ab : (dw :: da :: db :: r).length = dws.length + 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hc2 : ∀ d, cov3 mp d dws = cov3 mp d (da :: db :: r) := fun d => cov3_perm mp d hp
      have hcov0 := cov3_coversD mp s dw r; rw [hlen_r] at hcov0
      have hcov0' : ((takeTwo (if dws.length - 1 == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length - 1 == s + 1) da.2) (colB mp (dws.length - 1 == s + 1) db.2) |||
          colB mp (dws.length - 1 == s + 1) pz) == mp) = coversD mp s (dw :: r) := by
        cases hd : (dws.length - 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov0 ⊢
        · rw [hc2 false, takeTwo_eq, hcov0]
        · rw [hc2 true, takeTwo_eq, hcov0]
      have hc_a : ∀ d, cov3 mp d dws = cov3 mp d (db :: da :: r) :=
        fun d => cov3_perm mp d (hp.trans (List.Perm.swap _ _ _))
      have hcov1a := cov3_coversD mp s dw (da :: r); rw [hlen_a] at hcov1a
      have hcov1a' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) db.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: da :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1a ⊢
        · rw [hc_a false, takeOne_eq, hcov1a]
        · rw [hc_a true, takeOne_eq, hcov1a]
      have hcov1b := cov3_coversD mp s dw (db :: r); rw [hlen_b] at hcov1b
      have hcov1b' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: db :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1b ⊢
        · rw [hc2 false, takeOne_eq, hcov1b]
        · rw [hc2 true, takeOne_eq, hcov1b]
      have hcov2 := cov3_coversD mp s dw (da :: db :: r); rw [hlen_ab] at hcov2
      have hcov2' : (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
          colB mp (dws.length + 1 == s + 1) pz) == mp) = coversD mp s (dw :: da :: db :: r) := by
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov2 ⊢
        · rw [hc2 false, hcov2]
        · rw [hc2 true, hcov2]
      rcases hfx with (⟨hc0, hg0⟩ | ⟨hsl1, ⟨hc1a, hg1a⟩ | ⟨hc1b, hg1b⟩⟩) | ⟨hsl2, hc2', hg2⟩
      · have u0 : ((takeTwo _ _ _ ||| _) == mp) = true := hcov0'.symm ▸ hc0
        exact ⟨Or.inl (Or.inl (Or.inl u0)), ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl (Or.inl (Or.inl ⟨u0, hg0⟩))⟩
      · have u1a : ((takeOne _ _ ||| _) == mp) = true := hcov1a'.symm ▸ hc1a
        exact ⟨Or.inl (Or.inl (Or.inr ⟨hsl1, u1a⟩)), ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl (Or.inl (Or.inr ⟨⟨hsl1, u1a⟩, hg1a⟩))⟩
      · have u1b : ((takeOne _ _ ||| _) == mp) = true := hcov1b'.symm ▸ hc1b
        exact ⟨Or.inl (Or.inr ⟨hsl1, u1b⟩), ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl (Or.inr ⟨⟨hsl1, u1b⟩, hg1b⟩)⟩
      · have u2 : ((_ ||| _) == mp) = true := hcov2'.symm ▸ hc2'
        exact ⟨Or.inr ⟨hsl2, u2⟩, ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inr ⟨⟨hsl2, u2⟩, hg2⟩⟩

def bar (dm Y : Nat) (pairs : List (Nat × Nat)) (r1s r2s : List Nat) (mp : Nat)
    (SD : Nat → Nat → List (Nat × Nat × Nat)) (S : Nat → Nat → List Nat)
    (N : Nat → Nat) (htAt idxH : Nat → Nat → Nat)
    (ori : List Nat → List Nat) (seed : Nat) (pool : List Nat) (cutHitH : Nat → Nat → List Nat → Bool) : Nat → Nat → Bool
  | 0, i => !(S 0 i == [Y])
  | s + 1, i =>
    let dws := SD (s + 1) i
    !(nextD_cov dm mp s (s + 2 - dws.length) dws fun dzs =>
        let zs := dzs.map Prod.fst
        !(scr dm Y s pool zs) &&
        (let cz := ori zs
         let h := hk seed cz
         !(cutHitH s h cz) && !(foundH S N htAt idxH s h cz)))

theorem bar_all {dm T : Nat} {pairs r1s r2s mp SD S N htAt idxH ori seed pool cutHitH cap}
    (hd : dm &&& mask256 = dm)
    (hr1_eq : r1s = pairs.map Prod.fst) (hr2_eq : r2s = pairs.map Prod.snd) (hmp_eq : mp = maskP pairs.length)
    (hSD : ∀ s j, SD s j = (S s j).map (fun w => (w, projBit r1s w, projBit r2s w)))
    (hpairs : pairs.all (fun p => dm.testBit p.1 && dm.testBit p.2 && !(T &&& dm).testBit p.1 && (T &&& dm).testBit p.2) = true)
    (hr : ∀ {u ys}, RunD dm (T &&& dm) u ys → RunD dm (T &&& dm) u (ori ys))
    (hcut : ∀ {u ys}, cutHitH u (hk seed ys) ys = true → ¬ RunD dm (T &&& dm) u ys)
    (hc : ∀ s ≤ cap, ∀ i < N s, bar dm (T &&& dm) pairs r1s r2s mp SD S N htAt idxH ori seed pool cutHitH s i = true) :
    ∀ s ≤ cap, ∀ i < N s, ¬ RunD dm (T &&& dm) s (S s i) := by
  subst hr1_eq hr2_eq hmp_eq
  have hr1 : ∀ r ∈ pairs.map Prod.fst, dm.testBit r = true := by
    intro r hr'; obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hr'
    have h := List.all_eq_true.1 hpairs p hp; simp only [Bool.and_eq_true] at h; exact h.1.1.1
  have hr2 : ∀ r ∈ pairs.map Prod.snd, dm.testBit r = true := by
    intro r hr'; obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hr'
    have h := List.all_eq_true.1 hpairs p hp; simp only [Bool.and_eq_true] at h; exact h.1.1.2
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro hs i hi hh
    have hb := hc s hs i hi
    cases s with
    | zero => simp [bar, zero_done hh rfl] at hb
    | succ s =>
      by_contra! hn
      let F (zs : List Nat) :=
        coversP pairs s zs && !(scr dm (T &&& dm) s pool zs) &&
        (let cz := ori zs
         let h := hk seed cz
         !(cutHitH s h cz) && !(foundH S N htAt idxH s h cz))
      have hF (zs) (hz : RunD dm (T &&& dm) s zs) : F zs = true := by
        have hcz := hr hz
        have hcutf : cutHitH s (hk seed (ori zs)) (ori zs) = false := by
          cases h : cutHitH s (hk seed (ori zs)) (ori zs) with
          | false => rfl
          | true => exact absurd hcz (hcut h)
        simp only [F, coversP_ok hd pairs hpairs hz, scr_no pool hz, hcutf, Bool.not_false, Bool.true_and, foundH]
        simp only [Bool.not_eq_true', Bool.and_eq_false_imp, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
        rintro ⟨hj, _⟩
        by_contra! hp
        have p := List.isPerm_iff.1 (Bool.eq_true_of_not_eq_false hp)
        exact ih s (by omega) (by omega) _ hj (Run.perm p hcz)
      have hN := nextD_complete hh s rfl _ (List.Perm.refl _) F hF
      dsimp only [bar] at hb
      rw [hSD, List.length_map, nextD_cov_eq, nextD_decor_eq hd pairs hr1 hr2] at hb
      have hFeq : (fun zs => coversD (maskP pairs.length) s (zs.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))) &&
          (let zs' := (zs.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))).map Prod.fst
           !(scr dm (T &&& dm) s pool zs') &&
           (let cz := ori zs'
            let h := hk seed cz
            !(cutHitH s h cz) && !(foundH S N htAt idxH s h cz)))) = F := by
        funext zs
        have hfst : (zs.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))).map Prod.fst = zs := by
          simp [List.map_map, Function.comp_def]
        rw [coversD_eq, hfst]
        simp only [F, Bool.and_assoc]
      rw [hFeq, hN] at hb
      contradiction

def pickMin (seed : Nat) (orig : List Nat) : List (List (Nat × Nat)) → List Nat → Nat → List Nat
  | [], best, _ => best
  | ms :: rest, best, bestH =>
    let img := orig.map (applyMoves ms)
    let h := hk seed img
    if h < bestH then pickMin seed orig rest img h else pickMin seed orig rest best bestH

theorem pickMin_runD {dm Y u} (seed : Nat) (orig : List Nat) (h0 : RunD dm Y u orig) :
    ∀ (syms : List (List (Nat × Nat))) (best : List Nat) (bestH : Nat),
      syms.all (fun ms => ms.all moveOK256 && (applyMoves ms dm == dm) && (applyMoves ms Y == Y)) = true →
      RunD dm Y u best →
      RunD dm Y u (pickMin seed orig syms best bestH)
  | [], _, _, _, hb => hb
  | ms :: rest, best, bestH, hok, hb => by
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at hok
    unfold pickMin; dsimp only; split
    · exact pickMin_runD seed orig h0 rest _ _ hok.2 (applyMoves_runD ms hok.1.1.1 hok.1.1.2 hok.1.2 h0)
    · exact pickMin_runD seed orig h0 rest best bestH hok.2 hb

-- Bridge: HasCircuitSize 8 fG s -> Lower mask256 xs256 (enc256 fG) lb -> lb <= s!
def gvN (w : List Nat) (g : Gate) : Nat :=
  match g.op with
  | .and => g.inputs.foldr (fun i acc => andD mask256 (w.getD i 0) acc) mask256
  | .or  => g.inputs.foldr (fun i acc => orD mask256 (w.getD i 0) acc) 0
  | .not => match g.inputs with | [] => mask256 | i :: _ => negD mask256 (w.getD i 0)
  | _ => 0

def execN (gs : List Gate) (w : List Nat) : List Nat :=
  gs.foldl (fun l g => l ++ [gvN l g]) w

theorem gvN_bit (w : List Nat) (g : Gate) (r : Nat) (hr : r < 256)
    (hop : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    (gvN w g).testBit r = g.op.eval (g.inputs.map fun i => (w.map (·.testBit r)).getD i false) := by
  have hm : mask256.testBit r = true := by simp [mask256_bit, hr]
  have hgd : ∀ i, (w.map (·.testBit r)).getD i false = (w.getD i 0).testBit r := by
    intro i; simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
    cases w[i]? with | none => simp | some v => rfl
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with h | h | h
  · simp only [gvN, GateOp.eval, h]
    induction g.inputs with
    | nil => simp [hm]
    | cons i l ih =>
      rw [List.foldr_cons, List.map_cons, List.all_cons, id_eq, andD, Nat.testBit_and, Nat.testBit_and, hm, Bool.and_true, hgd, ih]
  · simp only [gvN, GateOp.eval, h]
    induction g.inputs with
    | nil => simp
    | cons i l ih =>
      rw [List.foldr_cons, List.map_cons, List.any_cons, id_eq, orD, Nat.testBit_and, Nat.testBit_or, hm, Bool.and_true, hgd, ih]
  · simp only [gvN, GateOp.eval, h]
    cases g.inputs with
    | nil => simp [hm]
    | cons i l => simp only [List.map_cons, List.headD_cons, negD, Nat.testBit_and, Nat.testBit_xor, hm, Bool.and_true, Bool.xor_true, hgd]

theorem execN_bit (gs : List Gate) (w : List Nat) (r : Nat) (hr : r < 256)
    (hfan : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    (execN gs w).map (·.testBit r) =
      gs.foldl (fun l g => l ++ [g.op.eval (g.inputs.map fun i => l.getD i false)]) (w.map (·.testBit r)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    simp only [execN, List.foldl_cons] at ih ⊢
    rw [ih _ (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg'))]
    simp [gvN_bit w g r hr (hfan g List.mem_cons_self)]

theorem execN_reach (gs : List Gate) (roots : List Nat)
    (hfan : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    ∀ (p : Nat) (w bank : List Nat), NatReach mask256 roots p bank →
      (∀ v ∈ w, Avail mask256 bank v) →
      ∃ p' bank', p' ≤ p + gs.length ∧ NatReach mask256 roots p' bank' ∧
        ∀ v ∈ execN gs w, Avail mask256 bank' v := by
  induction gs with
  | nil => intro p w bank hr hsup; exact ⟨p, bank, by omega, hr, hsup⟩
  | cons g gs ih =>
    intro p w bank hr hsup
    have hav_gd : ∀ i, Avail mask256 bank (w.getD i 0) := by
      intro i; by_cases hi : i < w.length
      · exact hsup _ (getD_mem hi)
      · rw [List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
    -- Use gvN_step directly on roots=roots:
    have hstep : ∃ p1 bank1, p1 ≤ p + 1 ∧ NatReach mask256 roots p1 bank1 ∧
        (∀ v ∈ w ++ [gvN w g], Avail mask256 bank1 v) := by
      have hg := hfan g List.mem_cons_self
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      obtain ⟨hop, hlen⟩ := hg
      have hand_m : ∀ a, andD mask256 a mask256 &&& mask256 = a &&& mask256 := fun a => by
        simp [andD, Nat.and_assoc, Nat.and_self]
      have hor_0 : ∀ a, orD mask256 a 0 &&& mask256 = a &&& mask256 := fun a => by
        simp [orD, Nat.and_assoc, Nat.and_self]
      have lift_w : ∀ z, (∀ v ∈ w, Avail mask256 (z :: bank) v) := fun z v hv => avail_cons z v (hsup v hv)
      rcases hop with h | h | h
      · rcases hgi : g.inputs with _ | ⟨i, _ | ⟨j, _ | ⟨k, l⟩⟩⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; exact Or.inl (Or.inr (by simp [gvN, h, hgi]))⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
              exact avail_of_eq (hand_m _).symm (hav_gd i)⟩
        · refine ⟨p + 1, binD mask256 false (w.getD i 0) (w.getD j 0) :: bank, le_rfl,
            Or.inr ⟨bank, _, _, false, rfl, hr, hav_gd i, hav_gd j⟩, fun v hv => ?_⟩
          rcases List.mem_append.1 hv with hv | hv; · exact lift_w _ v hv
          · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
            exact Or.inr ⟨_, List.mem_cons_self, by simp [binD, andD, Nat.and_assoc, Nat.and_self]⟩
        · rw [hgi] at hlen; simp at hlen
      · rcases hgi : g.inputs with _ | ⟨i, _ | ⟨j, _ | ⟨k, l⟩⟩⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; exact Or.inl (Or.inl (by simp [gvN, h, hgi]))⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
              exact avail_of_eq (hor_0 _).symm (hav_gd i)⟩
        · refine ⟨p + 1, binD mask256 true (w.getD i 0) (w.getD j 0) :: bank, le_rfl,
            Or.inr ⟨bank, _, _, true, rfl, hr, hav_gd i, hav_gd j⟩, fun v hv => ?_⟩
          rcases List.mem_append.1 hv with hv | hv; · exact lift_w _ v hv
          · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
            exact Or.inr ⟨_, List.mem_cons_self, by apply Nat.eq_of_testBit_eq; intro r; simp [binD, orD]; cases mask256.testBit r <;> simp⟩
        · rw [hgi] at hlen; simp at hlen
      · rcases hgi : g.inputs with _ | ⟨i, l⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; exact Or.inl (Or.inr (by simp [gvN, h, hgi]))⟩
        · refine ⟨p + 1, negD mask256 (w.getD i 0) :: bank, le_rfl,
            Or.inl ⟨bank, _, rfl, hr, hav_gd i⟩, fun v hv => ?_⟩
          rcases List.mem_append.1 hv with hv | hv; · exact lift_w _ v hv
          · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi]; exact Or.inr ⟨_, List.mem_cons_self, rfl⟩
    obtain ⟨p1, bank1, hp1, hr1, hsup1⟩ := hstep
    obtain ⟨p2, bank2, hp2, hr2, hsup2⟩ := ih (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg')) p1 _ bank1 hr1 hsup1
    exact ⟨p2, bank2, by simp; omega, hr2, hsup2⟩

def xs256 : List Nat :=
  [0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,
   0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,
   0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,
   0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,
   0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,
   0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,
   0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,
   0xffffffffffffffffffffffffffffffff00000000000000000000000000000000]

def pt8 (r : Nat) : Fin 8 → Bool := fun i => r.testBit i.val

theorem xs256_bits : ∀ r : Fin 256, xs256.map (·.testBit r.val) = List.ofFn (pt8 r.val) := by
  decide +kernel

theorem lower_to_circuit (f : (Fin 8 → Bool) → Bool) (T lb : Nat)
    (hT : ∀ r : Fin 256, T.testBit r.val = f (pt8 r.val))
    (hlow : Lower mask256 xs256 T lb) :
    ∀ t : ℕ, HasCircuitSize 8 f t → lb ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ xs256, Avail mask256 xs256 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates xs256 hfan 0 xs256 xs256 rfl hsup0
  have hout : (execN C.gates xs256).getD C.output 0 &&& mask256 = T &&& mask256 := by
    apply Nat.eq_of_testBit_eq; intro r
    rw [Nat.testBit_and, Nat.testBit_and, mask256_bit]
    by_cases hlt : r < 256
    · simp only [hlt, decide_true, Bool.and_true]
      have h1 := execN_bit C.gates xs256 r hlt (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [xs256_bits ⟨r, hlt⟩] at h2
      have hgd : ((execN C.gates xs256).map (·.testBit r)).getD C.output false =
          ((execN C.gates xs256).getD C.output 0).testBit r := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates xs256)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      have h3 : (C.wires (List.ofFn (pt8 r))).getD C.output false = f (pt8 r) := hev (pt8 r)
      exact h2.trans (h3.trans (hT ⟨r, hlt⟩).symm)
    · simp [hlt]
  have hav_out : Avail mask256 bank ((execN C.gates xs256).getD C.output 0) := by
    by_cases hi : C.output < (execN C.gates xs256).length
    · exact hsup _ (getD_mem hi)
    · rw [List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hL := hlow p bank hr (avail_of_eq hout hav_out)
  show lb ≤ t
  have : C.gates.length ≤ t := hsz
  omega

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xffffa800c8008800e000a000c0000000ffffa800c8008800e000a000c0000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_127
def pairsG : List (Nat × Nat) := [(11, 75), (13, 45), (14, 30), (15, 31), (15, 47), (15, 79), (22, 30), (23, 31), (26, 30), (27, 31), (27, 91), (28, 30), (29, 31), (29, 61), (37, 45), (39, 47), (41, 45), (43, 47), (43, 107), (44, 45), (46, 47), (46, 62), (48, 112), (49, 113), (50, 114), (51, 115), (52, 116), (53, 61), (53, 117), (54, 62), (54, 118), (55, 63), (55, 119), (56, 120), (57, 61), (57, 121), (58, 62), (58, 122), (59, 63), (59, 123), (60, 61), (60, 62), (60, 124), (67, 75), (71, 79), (73, 75), (74, 75), (77, 79), (77, 109), (78, 79), (78, 94), (80, 112), (81, 113), (82, 114), (83, 91), (83, 115), (84, 116), (85, 117), (86, 94), (86, 118), (87, 95), (87, 119), (88, 120), (89, 91), (89, 121), (90, 91), (90, 94), (90, 122), (92, 94), (92, 124), (93, 95), (93, 125), (96, 112), (97, 113), (98, 114), (99, 107), (99, 115), (100, 116), (101, 109), (101, 117), (102, 118), (103, 111), (103, 119), (104, 120), (105, 107), (105, 109), (105, 121), (106, 107), (106, 122), (108, 109), (108, 124), (110, 111), (110, 126)]
def r1sG : List Nat := [11, 13, 14, 15, 15, 15, 22, 23, 26, 27, 27, 28, 29, 29, 37, 39, 41, 43, 43, 44, 46, 46, 48, 49, 50, 51, 52, 53, 53, 54, 54, 55, 55, 56, 57, 57, 58, 58, 59, 59, 60, 60, 60, 67, 71, 73, 74, 77, 77, 78, 78, 80, 81, 82, 83, 83, 84, 85, 86, 86, 87, 87, 88, 89, 89, 90, 90, 90, 92, 92, 93, 93, 96, 97, 98, 99, 99, 100, 101, 101, 102, 103, 103, 104, 105, 105, 105, 106, 106, 108, 108, 110, 110]
def r2sG : List Nat := [75, 45, 30, 31, 47, 79, 30, 31, 30, 31, 91, 30, 31, 61, 45, 47, 45, 47, 107, 45, 47, 62, 112, 113, 114, 115, 116, 61, 117, 62, 118, 63, 119, 120, 61, 121, 62, 122, 63, 123, 61, 62, 124, 75, 79, 75, 75, 79, 109, 79, 94, 112, 113, 114, 91, 115, 116, 117, 94, 118, 95, 119, 120, 91, 121, 91, 94, 122, 94, 124, 95, 125, 112, 113, 114, 107, 115, 116, 109, 117, 118, 111, 119, 120, 107, 109, 121, 107, 122, 109, 124, 111, 126]
def mpG : Nat := 0x1fffffffffffffffffffffff
def pool6G : List Nat := [121347477565470, 94790184807792, 121201196998189, 95911839428683, 32141009046302, 95030700092784, 121346720603723, 121201446711326, 102492266197037, 113486177443440, 25354922979358, 65125581925744, 58673802988400, 16730632712222, 59847809772830, 16730630878238]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 5 => 6
  | 6 => 143
  | 7 => 460
  | 8 => 310
  | 9 => 20
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x8a8d6b925470cb5e2cb091fc243fa2d11cf71d3d047654f4
  | 6, 0 => 0x216e12bf212a0d3920bc6dba1fd500f11f2e06811e2bd6b41d6c194c1cf9c8bd1b699fb019f772eb19f5bffe19dc34421929c9fc17f6bf5a175ee7b81710c4a016f48f3c16d27718153271cb1488676d146de57c13ee828513863b64134c674a133958aa12b3e27b10ee93a1100e5818100579870f01ab7d0e228d240dfdc9e40d00aa460cc3e3a70c7a1ccd0c70d6520bafa45a0ba877a50b2cbf290aa64aaa0a2d139009dd5c2c0863b3ff0808b1a807e71fa506e46e1a0641cbc405793b0305730ba2042afcf203eb20ac03518324033fbd940319023502cde62a024d93530208112301f2ba4a01e5ae7c01294fc50123acfa00f4df220088576d0069f1ef
  | 6, 1 => 0x6a5164686a14e89b60f5a0e7608a24d75fced0e35cb08e775c6dce415c00def5594311d456140c0c55f1f0d753ffb1c1515b035450ac99ed500f70394c55a2744a722e714a45772c4a219f0046f2ac163c1eabaa3bf33cf83a7f17023a26784039d3a6b039cc400b3979cb6c384dae24380da3c3379b9937378053da3701c371368cab0d360b9e8832b83d0132abe6ee31fe715f31e81035319ed997318a3d2930ba5a912e1b38512db2f07e2da90bdd2c0753bf2be2e7a72b3792ec2ae3a6f12916d33e28f2400228ef72ff28d42da228afdb8728a8250f27d525502595c2112524581a2492db05242e5c0723b9815f2388e114234e8699221cb35c2195e58a
  | 6, 2 => 0xd8afef43c405e489bdeaaff3ba746958ba2c5bcea6eaece39f8617be96030ac895932e6091fc2bdc907e80cf84b65c8780c817527027dbb96dbf2254
  | 7, 0 => 0x79798d60752c675072f7f9a06eb86ba06eb5efe06e68293069a9c1e069311150679547206702c4b065e0f1506477c68064302cb0635cb10062a64c90625404d060a6a3f05f3d59705c9aa8f05bbb0bd05adbcb6059368410587632c056a15c80562d82e05382aab0508f76c04f27c6e04efe59204c274a20469870f045d2b9c03d14905038ed9790387ae640342b742033fbd940307533202f6ee5302d6b59702c36ffb02a8b1740285c8da02802b10027a56cc02608f5602451e7e0217769f01db182601c8edaf01c0a2e70195f83c014f16710149ad36010903cc00f4df2200e3454100ddacaa00dc2c9a006f4674006590fa003debbf002734cd0013caee
  | 7, 1 => 0x120d0f3e1193db23116fd0db11523d8b1139cdfc1137c776105286ac1050cf870f544ec70f3ec5f50f3ad1d20f3385cf0eb4685e0ea52b100e6fa2b50e34febe0e150fb00dfd8ba00db22c3a0d69f8b30d1cb5990d0c48db0cff68d80cdaac260cd661dd0cd582ae0ca67d530c6a32600c51f0e90bfe21200bf902b20bda75390baad0170b54e87e0b39e2650afc95d40ac65b250aacf1fd0a8dbed60a8559900a6f5a300a6e173a0a52c2c80a448bfe0a3ba75e0a35e04f0a04f85209d4292b098bc15f09892a5e097a66210944c5ab09380fd4091783d608f32e1e08f199e808c240fe08b20ca808a9fb460891d3ec08426d4b07fb2ad107c4f17b07986884
  | 7, 2 => 0x1c5e9a9f1c1b4f211bf5e1041bbca6341baa94c31b6db82a1b56186d1b45f92f1acd78dd1ac9611a1aa030a61a64ce491a609bfb1a48c7521a35a33b19f6988819edad7f19cc541719c58f47199cc2f1196005fc195f3bea195bc1fb1931313f190ee44f19011df91865da1917e67a6017c4581e17b4472e178e88c91727759e171fe5ec16fa6d0e16f48f3c16e0664516d9da461677a176165ad6cc1634d81615ce4e6915c9631715670eae1566e6f2152fb4ee14e2356714c0460a14be8abf14a557e0148b7a5c146ac20b13d5607813c0d0781399e5af137d159a135c295e134bd769130cb9c812d65d86124acf14123acfc012373fbc12344f2212210860
  | 7, 3 => 0x2ba14e5f2b57f9062b57d14a2ada22932aaf75172a9d14172a5c92ff2a53970329e3487529cea10f29689b07293cc1c129118cb728fb3b4428ef72ff28e7344628ab0abf28a985ec28727a4428370b7227b0a8062795f4ba2774b6b72757fe682738bc4926bde4b6268b58172689abb7267858ab265d765725ba81a2254d36b024dbb8c0247d0fd323d66c012303c0fb2277646122508b892238671a2133f628212098c820e5525020e0c95520d44a1520b904b820a5f121208cfc25202c095d2014f6c6200418631f3c79491ec9a6f71ec642f01ec5cdd51ebb6f221e99ebb21e6fda161e54eed61e164d8a1d6f7c091d2d173c1caf01861c8e841f1c71e488
  | 7, 4 => 0x3bf33cf83bdd40a63b8824803b41eb9b3af7f12a3a5873ea3a45c5f43a04e49639cd456f39b5888339900e23397f8a9a3926d0fb390fc926390150a3389862be380da3c3377d400336ee023836e9b4de3698b3b8367e9fd236652eb0365c1b033652973f364a855435001e8d34b1ebf2347febe23466b384340361eb33d34bc13352c3963347d5dc32f7a626328181fc321b92e731fa49f931e4291431b117213181ca6130ff640830fe9cc530f8a76830ed730b30c1874830166e862fd35c222fa77c282efc0c8a2eecde952ed47f692e1b1a982e17c79a2da87be62d82a3da2d2626e52c8b66352c5edd722c5170532c4f33532c46766c2c0bc31d2bb7946e
  | 7, 5 => 0x5aa9b1995a6ac51a5a659f5159cbb913598bd12757eebc4c577cac4656f8a744567f2d7855e79f9b54f0ea9854323c22542b245f5428944e510786b5509c515d508cb81250705f924f3dc68f4e04f6154cdeec904be2eb4c4bdef1464b96cca04b7097a64a4638e34991c11b4982a83a49767a6a496638ed48eba98648471d16483e998a46f7d7e646f2ac1646dcc42c46ccef2a46516fa54634331745553f88446036eb43c39038434e2aa44345535f428ebcaa421dfd19421ddd714211d022418a3b5f41665d3f4159779940c821be3ff6b5433fa462ac3f61959f3f4e59103f341a963e02b9c43dbcd7213daeaf7e3d459d153d0d0d823c763adf3c26095c
  | 7, 6 => 0x9dede79d9ad29507993a630597acbdb1954e69d1934059458c4661908bd8affb87a8c8a6875bae16868e905285325e8684b65c87847892e483bda70982af60f1828dfe7f7c674eb07b6994847acfa675790c87ae7868339678273e6277d0a064775bb92976d780d676547652758b4a9b757ec6317477b381744b2fc670ff8aad70c409cc703d20ac6fc74e8e6e6463096dd475796dbf22546cf2dada6cf2899a6c67603c6b47c2456a5d6d8d6a1c89146a09992e69fa57be6998238368fdd11e68e44eaa6810395f679d2e7c63e0daa360ad96c6600c5bfc5f8d5de55ea479365e542e935dfc1d035d8657255d2039a05ca815a85c8581a55c00def55b8875b9
  | 7, 7 => 0xf2366f09e3932ba4e19bcdc4db57c61aba2c5bceb777c4cfab3fa912a2d4b0bba12ecd699e9673539e5a14da9e5494c7
  | 8, 0 => 0xca67d530c96cc030c8c6ab90c773f860c5d09e50c51f0e90bfe0a830b0609310ab35a530a944c7d0a7b81a90a79ceff0a6e173a0a332f510a1fa6d609d68ccf09bf261d09b19a35095975070958a75709362f25090539cd08f35af2089092cb0833f08108132e7707db97c807c4f17b078c2302074f616d072f7f9a06eb5efe069910f8068a0226066678db05dedabf0542e9eb05133d1404c0635404782a160449746d03b7b653039fa6b5033fbd940335e21d030b9f2e02c61e3b02aad2c5029f3d0302364b0c022591170207384501dbcf08012c952501203cb5011ae94c00e490f200e34df100ddf2a300cfb35b0028e6e600274461002734cd000825aa
  | 8, 1 => 0x1c4397801c429a3b1b5837d81b23c1681afe2ed51aea0a4d1acd78dd1ac0a6871a69146e1a64ce491a23b76719d9378519cec221194af0fa19056fde179e92531795e89716fa6d0e168f19c1165c071915d5932115c9f8f4158378621566e6f214a557e01472a59a143b447a13e03d4013d5d6711398ef501383d22813753dcd13741cbf134c04e3133beb4813172ba712d340b4127e0843120d0f3e1203cd3d12034bf411f56dd811f2fca411aa665d11a74fbc1134d98b1133706110fb98ac10cf47f7100673930fd78a7a0fccaf800fc3b1df0f597a970f3fa5900f3ad1d20f0eb80d0ebf39420ebc67fb0e0eabe20e0815b50dd52f760dadfa5a0d1f0d05
  | 8, 2 => 0x31b11721315b8c383157935130f8a76830ef0df92f407caf2efa42272ecb0af82e8161812e4d59812dbc729b2d9c2f0a2c6412602c54b4db2c07c3d52b7606152b745f432b6edaf12b61d0852b57d14a2b1fd4852adb030f2a92cbe42a709c152a4383fa2a23fcd829d9da5e299e18fb298a64c92948805528e43b1e28d33cda28c93b4a281f54352795f4ba2770017726404a90263c19f42629e4ba2617efd5254a64ef252c39f924bbdf5924582c842406283b23d66c0123c8f7f1224ab559211ed87820e76f1520e0c95520d44a15207f55312073dbac20413c611f7a0c981f233dd11f1de2f31ec5cdd51d6cc1251d29cf891d12c60c1cca14431c4f9d40
  | 8, 3 => 0x5dfdfb1f5cd9d4965ccd19515c4f4d0e5b104e755ad971495a659f5158d9d41758afec95586cdc5d56f6dacc55eec6f4547a381d53064a7252d9dbb3526dcb4f5146eedb50a5f51e4fb656414f3dc68f4ef8d9b44ea4dd984d1f0d0a4c197ce34a3e12424982a83a490f85aa48812873485d335648262bfc4824f9f147aa865046f7d7e6467d24f344cc33124273a13c41bedf3841a5e61041082a1640c7e707404f1c0b3eaffdf93e70b6583d4653de3d421e443cd658e83c82caf53c1a0eb139b9f00639b588833958a0f3394f079338e1339037db8c5937839df3375cae6736b8da2f3674907336652eb03517af4532f7a626321af59831e4c1ee31cd2cc2
  | 8, 4 => 0xd5785759d2ef6187c4c3a943b777c4cfaed3962eaa8f5ebaa787170ba51d260f9fe86e8d9b2729919422854892e93b1e92e0a5cc925f47ca9222e770904481bd8bd8affb869920c384a4eb098379858d81a96b4a7f3218677b6994847a72d595790c87ae78bbf1df781bbe88775fe21d748f851c744b2fc670c409cc6e9f6f316e6463096d90491569a020e9699823836992b6f7698745fb696c7d4d67c38335679d2e7c670c27f966a00faf6684927765b7cff0658d4dec6589e6d063e0daa363c0dad3615fcb715ffebdc45faa0f485ed814615e10b92b
  | 9, 0 => 0xb777c4cf9222e770904481bd6992b6f763e0daa35c4f4d0e586cdc5d3d421e442efa42272a92cbe41acd78dd19d9378515d5932113753dcd120d0f3e11f2fca40ebf39420c51f0e90a79ceff0542e9eb
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xccccccccccccccccccccccccccccccccaa00aa0000000000aa00aa0000000000ffffffffaa00aa000000000000000000ffffffff00000000ffffffff00000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0cc00cc00cc00cc00cc000000cc000000aa00aa00aa00aa00aa00aa00aa00aa00ffff0000ffff00000000000000000000
  | 0, 1 => 0xfffff0f000000000fffff0f000000000f0f00000f0f00000f0f00000f0f00000cc00cc00cc00cc00cc00cc00cc00cc00ffffffffffffffff0000000000000000ffffffff00000000aa00aa0000000000aa00aa00aa00aa000000000000000000ffff0000ffff0000ffff0000ffff0000f000f000f000f000f000f000f000f000
  | 0, 2 => 0xff00ff00ff00ff00ff00ff00ff00ff00fffff00000000000fffff00000000000ffff0000cc000000ffff0000cc000000aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaae000e000e000e000e000e000e000e00088008800880088008800880088008800aaaaaaaaaaaaaaaaaaaaaaaa00000000ffffffff000000000000000000000000
  | 0, 3 => 0xffffffffffffffffffffffff00000000ee00aa00ee00aa00ee00aa00ee00aa0088888888888888888888888888888888ff00ff00ff00ff00ff00ff000000000055ff55ff55ff55ff55ff55ff55ff55ff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f333333333333333333333333333333330000ffff0000ffff0000ffff0000ffff
  | 0, 4 => 0xc800c800c800c800c800c800c800c800a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0cc33cc33cc33cc33cc33cc33cc33cc33f000a000f000a000f000a000f000a000ffffffff00000000aaaaaaaa00000000aaaaaaaaaaaaaaaa0000000000000000ffffffffcc00cc000000000000000000ee00ee00ee00ee00ee00ee00ee00ee00
  | 0, 5 => 0xcc000000cc000000cc000000cc00000033333333cccccccc33333333ccccccccaaaaaaaaaa00aa00aaaaaaaa00000000ffff0000ff000000ff000000ff000000cccc0000cccc0000cccc0000cccc0000ffffcccccccccccc0000000000000000ccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc055555555555555555555555555555555
  | 0, 6 => 0xc8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c800ff00ff00ff00ff00ff00ff00ff00ff0000000000000000ffffffffffffffffcc88cc88cc88cc88cc88cc88cc88cc8800000000ffffffff00000000ffffffffc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8ffffcc00ffffcc00ffffcc00ffffcc00
  | 0, 7 => 0xf0f0f0f0f0f0f0f00000000000000000a800a800a800a800a800a800a800a800aa00aa0088008800aa00aa0088008800ffffaa00ffffaa00ffffaa00ffffaa00aa000000aa000000aa000000aa000000aa88aa88aa00aa00aa88aa88aa00aa00ffff0000ffff0000c0c00000c0c00000cccccccccccccccc0000000000000000
  | 0, 8 => 0xaaaaaa00aaaaaa00aa00aa00aa00aa0033ff33ff33ff33ff33ff33ff33ff33ffa8a8a8a8a8a8a8a8a0a0a0a0a0a0a0a0ffffff00ffffff000000000000000000ffff0000ffff0000ff000000ff000000ff00ff00ff00ff000000000000000000ffffffff00000000f0f0f0f000000000ff00ff00ff00ff00f000f000f000f000
  | 0, 9 => 0x3377337733773377337733773377337705ff05ff05ff05ff05ff05ff05ff05ffff000000ff000000ff000000ff000000aaaaaa00aaaaaa00aaaaaa00aaaaaa00ffff0000cccc0000ffff0000cccc00000ff00ff00ff00ff00ff00ff00ff00ff0ff00ff0000000000ff00ff0000000000ffffffffff00ff000000000000000000
  | 0, 10 => 0xcccccccc00000000cccccccc00000000c000c000c000c000c000c000c000c000ff00ff0000ff00ffff00ff0000ff00ffaaaaaaaa88008800aaaaaaaa88008800aaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0f000f000c000c000f000f000c000c000ffffccccffffcccc00000000000000000fff0fff0fff0fff0fff0fff0fff0fff
  | 0, 11 => 0xc8c0c8c0c8c0c8c0c8c0c8c0c8c0c8c0a000a000a000a000a000a000a000a000aa00aa00aaaaaaaaaa00aa00aaaaaaaaf800f800f800f800f800f800f800f800ffff0000ffff0000cc000000cc000000fcccfcccfcccfcccfcccfcccfcccfccc0f0fffff0f0fffff0f0fffff0f0fffffffffffffccccccccffffffffcccccccc
  | 0, 12 => 0xc888c888c888c888c888c888c888c888f080f080f080f080f080f080f080f080ccccccccccccccccc0c00000c0c00000ffffffffaa00aa00ffffffffaa00aa00ccccccccccccccccc0c0c0c0c0c0c0c0ffff0000f0f00000ffff0000f0f00000f0f0f0f000000000f0f0f0f000000000ffffaaaaffffaaaa0000000000000000
  | 0, 13 => 0xf0f0f0f0f000f000f0f0f0f0f000f000aaaaaaaa00000000aaaaaaaa00000000ffffffffaaaaaaaa0000000000000000e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e077777777777777777777777777777777aa88aa88aa88aa88aa88aa88aa88aa88cc00cccccc00cccccc00cccccc00ccccf000f000f0000000f000f000f0000000
  | 0, 14 => 0xaa22aa22aa22aa22aa22aa22aa22aa22ffff0000ffff0000f0000000f0000000a8a0a8a0a8a0a8a0a8a0a8a0a8a0a8a03333cccc3333cccc3333cccc3333ccccf0c0f0c0f0c0f0c0f000f000f000f000a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5ffffff0000000000ffffff000000000033003300330033003300330033003300
  | 0, 15 => 0xf0000000f0000000f0000000f0000000f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0ffff0000ffff00000000ffff0000fffffc00fc00fc00fc00fc00fc00fc00fc00cccccccccccccccccccc0000cccc0000ffffffffaaaaaaaaffffffffaaaaaaaaaaaaaaaa88888888aaaaaaaa88888888f0a0f0a0f000f000f0a0f0a0f000f000
  | 1, 0 => 0x3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f00ff00ff00ff00ffff00ff00ff00ff00f0f0f0f00f0f0f0ff0f0f0f00f0f0f0ff0a0a0a0f0a0a0a0f0a0a0a0f0a0a0a0f0f0f000f0f0f000f0f0f000f0f0f000f0f0f0f0f0f00000f0f0f0f0f0f000000000ffffffffffff0000ffffffffffffaaffaaffaaffaaffaaffaaffaaffaaff
  | 1, 1 => 0xffff000000000000ffff000000000000cc44cc44cc44cc44cc44cc44cc44cc4437373737373737373737373737373737fa00fa00fa00fa00fa00fa00fa00fa00f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a000000000ffffffffffffffff00000000aa00aa00aa00aa00aa00aa00000000000000ffff0000ffff3333ffff3333ffff
  | 1, 2 => 0xffffffffaaaaaaaaaaaaaaaaaaaaaaaaeeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaaea00aa00ea00aa00ea00aa00ea00aa00cccccccc33333333cccccccc333333330f0f0f0f0f0fffff0f0f0f0f0f0ffffffcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfccccccccccc00cc00cccccccccc00cc003c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c
  | 1, 3 => 0xf0c0f0c0f000f000f0c0f0c0f000f000ffff00ffffff00ffffff00ffffff00ff00ff000000ff000000ff000000ff0000ffffffffffffffffcc00cc00cc00cc00ffffffffffffffffff00ff00ff00ff00fffffffffffffffff0f0f0f0f0f0f0f0aaaaaaaaaaaa8888aaaaaaaaaaaa8888eaeaeaeaeaeaeaeaeaeaeaeaeaeaeaea
  | 1, 4 => 0xaaaaaa00aa00aa00aaaaaa00aa00aa00f0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a0aaa0aaa0aa00aa00aaa0aaa0aa00aa00cccc8888cccc8888cccc8888cccc888800ff00ff00ff00ffffffffffffffffffcccccccccccccccccccccc00cccccc000000000055555555ffffffffffffffff11ff11ff11ff11ff11ff11ff11ff11ff
  | 1, 5 => 0xffffaaaa00000000ffffaaaa00000000ccc8ccc8ccc8ccc8ccc8ccc8ccc8ccc8cccccc00cccccc00cccccc00cccccc00ffffffaaffffffaa0000000000000000fffffffff000f000fffffffff000f000f000f00000000000f000f000000000000f000f000f000f000f000f000f000f00333333333333333333ff33ff33ff33ff
  | 1, 6 => 0xffffff00ff00ff00ffffff00ff00ff00ffff0000ffff0000f0f00000f0f00000aaaaaaaaaa00aa00aaaaaaaaaa00aa00fff0fff0fff0fff0fff0fff0fff0fff0ccffccffccffccffccffccffccffccffdddddddddddddddddddddddddddddddd44444444444444444444444444444444aaaaaaaaaaaaaaaaa000a000a000a000
  | 1, 7 => 0xffff0000ffff0000cccc0000cccc0000eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeffffffffaaaaaaaaffffffff0000000055005500550055005500550055005500ffffaaaaffffaaaaffffaaaaffffaaaaff00aa00ff00aa00ff00aa00ff00aa00aaaa0000aaaa0000aaaa0000aaaa0000ffffffffffffffffaaaaaaaaaaaaaaaa
  | 1, 8 => 0xffff0000cccc0000ffff0000ccccffffffff888888880000000000000000cccccccccccccccccc000000cc000000ff00ff00ff00ff00cc00cc00cc00cc00aaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a0ffaaffaaffaaffaaffaaffaaffaaffaaf0fff0fff0fff0fff0fff0fff0fff0ffffffccccffffccccffffccccffffcccc
  | 1, 9 => 0xa888a888a888a888a888a888a888a8880f0f0f0f0f0f0f0ffffffffffffffffff0f0f5f5f0f0f5f5f0f0f5f5f0f0f5f5cc888888cc888888cc888888cc888888ffffff00ffffff00ffffff00ffffff00ee00ee00cc00cc00ee00ee00cc00cc0055505550555055505550555055505550cccccccccccccccccc00cc00cc00cc00
  | 1, 10 => 0xaaaaaaaaaaaaaa00aaaaaaaaaaaaaa00aaaaaaaa88888888aaaaaaaa00000000ffff0000f0000000ffff0000f0000000eeeecccccccccccceeeeccccccccccccffccffccccccccccffccffccccccccccaa00aa00aa00aa00a000a000a000a000ff00ff00cc00cc00ff00ff00cc00cc000f0f0f0f3f3f3f3f0f0f0f0f3f3f3f3f
  | 1, 11 => 0xfaf0faf0faf0faf0faf0faf0faf0faf0f0f0f0f0f0f0f0f0f000f000f000f000ff55ff55ff55ff55ff55ff55ff55ff5500f000f000f000f000f000f000f000f0f0f0f000f000f000f0f0f000f000f000ffff0000ff000000ffff0000ff000000ffaaffaaffaaffaaff00ff00ff00ff00ff00ff00ff000000ff00ff00ff000000
  | 1, 12 => 0xececececccccccccececececccccccccffffffcc00000000ffffffcc00000000ffffaaaaaaaaaaaa0000000000000000aaeeaaeeaaeeaaeeaaeeaaeeaaeeaaeecccccccccccccccccccc8888cccc8888ffffffffffffffffa0a0a0a0a0a0a0a0ccccffffccccffffccccffffccccffff0000cccc0000cccc0000cccc0000cccc
  | 1, 13 => 0xaaffaaffaaffaaffaaaaaaaaaaaaaaaaffffffffffff0000ffffffffffff0000ffffffff00000000ffffffff5555555500ffffff00ffffff00ffffff00ffffffffffffffff00ff00ffffffffff00ff00ff00ff00aa00aa00ff00ff00aa00aa00fffff0f0ffff0000fffff0f0ffff0000f0f0f0f0f0f0f0f0f0f0f0f0f0f00000
  | 1, 14 => 0xffffffffcccccccccccccccccccccccc0000ffff00ffffff0000ffff00ffffffe0a0e0a0e0a0e0a0e0a0e0a0e0a0e0a0ffff0000fafa0000ffff0000fafa0000ffffffffffffffffffff0000ffff0000ffff0000ffff00ffffff0000ffff00ff00000000fffffffffffffffffffffffffffffffff0f0f0f0fffffffff0f0f0f0
  | 1, 15 => 0xffff0000ff000000ffff0000ff00f0f0f0f0f0f0f0f0ffffffffffffffff0000000000000000f0f0f0f0f0f0f0f005050505050505050505050505050505ffccffccffccffccffccffccffccffccaaaaaaaaaa88aa88aaaaaaaaaa88aa88ffffffffcccccccc0000000000000000ffffffff00000000ffffff0000000000
  | 2, 0 => 0x55550000555500005555000055550000ffffffffffffffffff000000ff000000ffffff0000000000ff00ff0000000000f0f0f0f0e0e0e0e0f0f0f0f0e0e0e0e0f0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c0aa00aa00aa00aa00aaaaaaaaaaaaaaaa0f5f0f5f0f5f0f5f0f5f0f5f0f5f0f5faaaaaaaaaaaaaaaaaa00aa00aa00aa00
  | 2, 1 => 0xccccccc0ccccccc0ccccccc0ccccccc033333333333333333030303030303030aa00aaaaaa00aaaaaa00aaaaaa00aaaaeeeeeeeecccccccceeeeeeeeccccccccfe00fe00fe00fe00fe00fe00fe00fe0000cc00cc00cc00cc00cc00cc00cc00ccf0fff0fff0fff0fff0f0f0f0f0f0f0f0ffff5555ffff5555ffff5555ffff5555
  | 2, 2 => 0x5555555555005500555555555500550000005555000055550000555500005555ffffaa00ffffaa000000000000000000aaffaaaaaaffaaaaaaffaaaaaaffaaaaeecceecceecceecceecceecceecceeccfafafafafafafafafafafafafafafafa1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f000000000000000000ff00ff00ff00ff
  | 2, 3 => 0xff00fa00ff00fa00ff00fa00ff00fa00ccccccccccccccccccccffffccccffff00ff00ff0000000000ff00ff00000000f0faf0faf0faf0faf0faf0faf0faf0faaaa0aa00aaa0aa00aaa0aa00aaa0aa00ff0fff0fff0fff0fff0fff0fff0fff0faaaaaaa0aaaaaaa0aaaaaaa0aaaaaaa0aaffaaffaaaaaaaaaaffaaffaaaaaaaa
  | 2, 4 => 0xffffffffffffffff555555555555555555555555555555550000000000000000f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f13333333333ff33ff3333333333ff33fffffffafa00000000fffffafa000000000f0f0f0f0f0f00000f0f0f0f0f0f0000ffffffffcc00cc00ffffffffcc00cc00ffffffff00000000ff00ff0000000000
  | 2, 5 => 0x5555555555555555ffff0000fff00000ffff0000fff00000ffff0000ffffffffffff0000ffffffff00000000ffff000000000000ffff000000ff00ff00ff00ff0fff0fff0fff0fffaaaaaaaaaaaaaaaaaaffaaffaaffaafffff0fff0fff0fff00000000000000000ffffaaaaffff0000ffffaaaaffff0000
  | 2, 6 => 0xfc00fc00fc00fc00fc00fc00fc00fc3333333333333333ffffffffffffffffffffffffffffffffccccccccccccccccffff0000ffff0000ffff0000f0f00000ffccffccff00ff00ffccffccff00ff00aa80aa80aa80aa80aa80aa80aa80aa80f0f3f0f3f0f3f0f3f0f3f0f3f0f3f0f3ccccccccccffccffccccccccccffccff
  | 2, 7 => 0xffff0000eeee0000ffff0000eeee0000ffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa0ff00ff00ff00ff00ee00ee00ee00ee00ff33ff33ff33ff33ff33ff33ff33ff33f0f0f0f0c000c000f0f0f0f0c000c00000000000ffffffff00000000aaaaaaaaff00ff00ff00ff00ffffffffffffffffcc00cc0000000000cc00cc0000000000
  | 2, 8 => 0xfffff0f0f0f0f0f0f0f0f0f0f0f0f0f0ff00ff00ff00ff00ff00aa00ff00aa00000000000000000000000000ffffffffff00ff55ff00ff55ff00ff55ff00ff55ff00ffffff00ffffff00ffffff00ffff0000ff000000ff000000ff000000ff00cc00cc00cccccccccc00cc00ccccccccff11ff11ff11ff11ff11ff11ff11ff11
  | 2, 9 => 0x3232323232323232323232323232323200330033003300330033003300330033aaaaa8a8aaaaa8a8aaaaa8a8aaaaa8a8ffff0000ffff3333ffff0000ffff3333faaafaaafaaafaaafaaafaaafaaafaaa0000ffff3333ffff0000ffff3333ffff0f0f0f0f0f0f0f0f0f000f000f000f0000ff00aa00ff00aa00ff00aa00ff00aa
  | 2, 10 => 0xccccccccffffffffccccccccffffffffaaaaffffaaaaffffaaaaffffaaaafffffafafafaaaaaaaaafafafafaaaaaaaaaffffffffffffffff00000000ffffffff00aa00aa00aa00aa00aa00aa00aa00aaffffff00ff00ff00ff00ff00ff00ff00ff00ff00ffffffffff00ff00ffffffffff00ff00ff00ff00ff00ff00ff000000
  | 2, 11 => 0xfffffffffffffffff000f000f000f000bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbf0f0f0f0f0f0f0f0f0f00000f0f00000fffff0f0fffff0f0fffff0f0fffff0f0f0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a0ffaaaaaaffaaaaaaffaaaaaaffaaaaaa00003333000033330000333300003333cccc000000000000cccc000000000000
  | 2, 12 => 0x3333ffff3333ffff3333ffff3333ffff88888888888888880000000000000000ffffffffffffffffcccccccc00000000fffcfffcfffcfffcfffcfffcfffcfffc0000ffff000000000000ffff00000000eeeeeeeeaaaaaaaaeeeeeeeeaaaaaaaaeeeeeeee00000000eeeeeeee0000000000000000cccccccc00000000cccccccc
  | 2, 13 => 0xffffffccffffffccffffffccffffffccffffffffffffffff3333333333333333fcfcfcfcfcfcfcfcf0f0f0f0f0f0f0f0ccccccccccccccccffffffffffffffff00000000000000000000ffff0000ffffffffffffeeeeeeeeffffffffeeeeeeee0000000000000000cccccccccccccccc0000aaaa0000aaaa0000aaaa0000aaaa
  | 2, 14 => 0xf0f0f0f000000000f0f0f0f00000000000f000f000f000f000f000f000f000ff8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f0f0fffff0f0fffff0f0fffff0f0ffffffffffffffff00000000000000000000ccccccccc0c0c0c0ccccccccc0c0c0c0f0f0000000000000f0f0000000000000ffccffccffccffcc0000000000000000
  | 2, 15 => 0xffffccccffffccccccccccccccccccccfcfc0000fcfc0000fcfc0000fcfc0000fffff000fffff000fffff000fffff000ffffffffffffffffc0c0c0c0c0c0c0c0ffffffffffffffff00ff00ff00ff00ffffffffffff000000ffffffffff000000333333330000000033333333000000000000000000000000ff00ff00ff00ff00
  | 3, 0 => 0xffffffaaffffffaaffffffaaffffffaaff000000ff0000000000000000000000ffff0000ffff0000ffffffffffffffff00000000333333330000000033333333ffffffffffffffffffffaaaaffffaaaa00000000aaaaaaaa00000000aaaaaaaaffffffffffffffffeeeeeeeeeeeeeeeeffffffffffff0000ffffffff00000000
  | 3, 1 => 0xffffccccffffccccffff0000ffff0000ff00ff00ff00ff00aa00aa00aa00aa00a0a0a0a0a0a0a0a00000000000000000ffaa0000ffaa0000ffaa0000ffaa00000a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0affffffffccccccccffffffff00000000f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5ffccccccffccccccffccccccffcccccc
  | 3, 2 => 0xf000f000f000f00000000000000000000f0f0f0f0f0f0f0f0000000000000000000000ff000000ff000000ff000000ffffffff00ffffff00ff00ff00ff00ff005555ffff5555ffff5555ffff5555ffffffffffffffffffffffffffffff00ff00fefefefefefefefefefefefefefefefeffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0
  | 3, 3 => 0xffffffffffffffffffffffffffff0000ffff0000000000000000000000000000ffffffffffffffff0f0f0f0f0f0f0f0f80808080808080808080808080808080ffffc0c0ffffc0c0ffffc0c0ffffc0c0ffffffffffffffffffffccccffffccccffccffccffccffccff00ff00ff00ff00ffffffff00000000cccccccc00000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x8090984818a090403422105078381a0106282410070582941208038180aa040180802005
  | 6, 0, 0 => 0x2024102914031808090b89c4c0c60202406250a031808091201c020c60202410070083181217018344622602024100d0a0858080910074340c60f824060d0084180809018783a0c60487010070a041808090686c340c60202002190c03181e170701c280c60b024100d0a0318081504034280c6
  | 6, 0, 1 => 0x2024100d1f031808090401c7a0c6020f0060d1d8318080901834740c60205c06390a0e1808091b8986c0c61a81012031a0058060d00860660c60205c64310c03180830018bc020c60485c0614170318080310074300c60485c060716841808030686c300c6020b006070083180817018ac282a6
  | 6, 0, 2 => 0x2024100729831808092901c7a0c60200c56141b1458080d0a140300c60202406012783180809038989c0c6021340607261118084b0401c020c6020240e1425031812490401c2848602024060d23831808090186c8c0c6020242e32228318080904034284460210c10070a109812412001c283f6
  | 6, 0, 3 => 0x1a81012171b89981e0904034280c6020241007009818120800864660c6020242e5f2f0318120306974660c60485c060705889808092e01c4c0c6020201a5b0a031808092d158020c60785c0e142c8318b0090415c020c6020242e5618831812550181c280c602024100d2a031808090401c02516
  | 6, 0, 4 => 0x485c066e0c9b5808090b9b0d60c61a8101208068518080904034d40c6020240669008318080904034220c602024d00d0a031812030686c660c6020241067008318080933034280c60205c06650a0018c8090401c0c0c61a810120806805812170401c22106020241063008318c41730834280c6
  | 6, 0, 5 => 0x2024f8320083180817019ec500063d024100d37031896170195cf20c60f824100d0a041808093c01c020c61a81012081485180809041dc320c602020ec070a109808090401cea0c60205c06143a0318080939834280c6020242e07390318e20901834020c6020241001380318080937834020c6
  | 6, 0, 6 => 0x20250c03038518086204034280c60485d0a070a03180809018048c0c602025080700831808093e0c8280c60213506070a11182e8203851020c6049041007008318080904035000c61a8241007008cd82c173f81c280c6020241a010d03186a04049f81a14602024fc0d35031808170181c287d6
  | 6, 0, 7 => 0x1a83c2e0e038518080904238280c6020241a0128031808090b8991a0c60202518072f031808094581c360c6020242e6713031808090b8c8620c6450242e0303851808090401c7c0c602024f83218831812170181d121060205c0614440e181e1707050320c602024f8144383181203038446c106
  | 6, 0, 8 => 0x80901a540e0c60485c06940a0318128c03898660c64785c0e14498318080904034020c60b80c0e110c0418e2090401c020c6020252456008318e24d0181c2844602024109100831808090b851200c64785d04070a03180809040dc020c60202440130e8318080806850300c6
  | 7, 0, 0 => 0x480c80070a0cc18e040480c02191b031c089e0181c289d0639e812170401cdc0c7020242e6c0387418e0404821380d0a031c08094d80c1a010638001e170701c280c6020242e9a0a0647ee040485c06074c831c3e090b8200e140838101217068a0340c7020242e980389818e040485c06074b889ce2090b80c0e1406381012034b01c020c7
  | 7, 0, 1 => 0x1a8242e032081c28e0447934060700831c12170181c2823113824920306850660c70001012080380418c040485c06140c911c08090ba90281a063810129b03850344275181012080385018e0f0485c060714031c08090b80d4414063810121701a38500c75081012170181c28e040480c0e1450031c08090ba7c0e140638242e070a140660c7
  | 7, 0, 2 => 0x20242e03592c418e040485c100758031c0809040ac1a14063abc12175301c280c7020242e035705018e040485d5a140d031c08090b80c0e14563aac12175501c280c7020242e070a24c18e35020242e070a2a5c08090b80c28a806381012170181d4e0c7020242ea6038a018e0404a680e141b0fdc08090b80c0ea5063810120306804760c7
  | 7, 0, 3 => 0x20c02e031585018e040bad80e140d031c08090185032360638102e4303850340c7020242e070086818e040480c0e141b111c08090183428500638242e0303ad4660c71a81012173f01c28e0404ad010140c831c08090b9f80e6a06382406b30a0d8660c702024f8070a06818e1f02024100d0a031c081701834501806381012081001c280c7
  | 7, 0, 4 => 0x20242e034b07418e0460024060d00831c2e08038503033063810121701afc283870485c06be0e8cc18ebd0485c060737031c08090b8200ebc063810120803804183f7022ed740303ae418e040b80d48140c031c08090b8200e800638113603038503042702024100d0a06818e040485c64260e831c08090b80c0eb8113adc12490181c280c7
  | 7, 0, 5 => 0x20242e086405018e040b80c0e1463831c6aaf0485c06070a381012170181c28c67020242e036285018e040480c1a010d831c08090181c02bc063810120306804180070202410076205018e35020242e03038a1c0809040500219063810120303a00020c70205c06b603b0c18e040b850321a0c031c0809610200e0106381012c1038a06c0c7
  | 7, 0, 6 => 0x201c281a1b06018e04018201a140c031c08090b80c0ecf063b3808090ba680e147020242ecd0385018e090b80c0e14199b5c08090b80d98140638d40809018200e017659c49a030385018e040485d040714031c08170181c021806381012036501c280c7020242e070a06818e043e00c0e140c031c08090b8206e1406381012170181d920c7
  | 7, 0, 7 => 0x205c06070a06018e090b80c0e2300831c08d50b80c0e14063810129b0183428427020242e036a05018e040480c40140e831c08096980c1a1406381012032001da40c7020242e031411818e0404b44060700831c08090b80c0ec30638242e030388c18227020242e070a34018e04048201a140e831c6a040485d06070a3810124901a44280c7
  | 7, 0, 8 => 0x2025a2030385018e04048201a560a031c08096081c28dc063824060d0a004660c70202410071403084e040485db6070a031c3e090b80c0e28083810121719050620c7023682e030685018e0404b64060700831c08096c00c1a140638102e03039ec280070485c100d0a0cc18e040ba4864140c031c08090b80c0ed706381012170181dac0c7
  | 7, 0, 9 => 0x20242e0303851cae090b80c0e1411831c0004048200e5306301012170181dc80c7020242e037185018e040485c060771089c081701b8428e006381012176f81cbc0c70205c06b60685018e040bb780e140c031c08172180c1a14063810121701834020c7078242e030a06418e04048200e0106029c08096e8200e14063810127c01834280c7
  | 7, 0, 10 => 0x7582492034885018e0404ba810070a031c0809042f81a14063ba51e170181c280c7020c012080685018e040485d160700831c08095d00c0e1430381012177401c280c70782406070a0d818e04659340e140d031c08090b80dce14063b9812170181c280c70205cd8070a06018e040480c0e0d35031c6a040485c06010cb8101203040508c0c7
  | 7, 0, 11 => 0x212c2e070a06818e170181c501819831de0173081c28180638102e03039e4300c7020240607778d818e35020240607008d9c08095301c2836063bb808090401c020c7020242e030685018e8f0b9841c070a031c08090b81ca61a063810128c0181c280c7388242e030393018e04048200e1406029dda090b80c0e14063811960303851d80c7
  | 7, 0, 12 => 0x1a81012b40401c28ef80485c06070a031c08090b80dee141c38102e0303851ec0c7020242ef50685018e040485d16070a031c08f40b80c0e140638101217018dc500c7020242e033d80418e0404b4406073c831c08090b80c5201063bc0080901834020c7020242e084885018e047985c060714001c08f20b80c0e14063bc43e090b80c0e147
  | 7, 0, 13 => 0x485c060d140cc18e040485c060d3c831c08090b80cf614063810121701acc500c7023ec060d0a06018e046005c062b00831c08170181d7e01063810121749158280c72c01012080685018e040485c06077d031c08090b80c0e147cb8d408090181c28367020240607350d818e040480c1a010c031c08090181c223606381012170181cba0c7
  | 7, 0, 14 => 0x20242e070a40418e580b80cae140c031c08090b81e001a06381012170181d120c7022ec2e0306ae418e040485c06070d831c08bb048201a140638102e0303851fe0c70205d82070a06018e7a0485c066e0c831c08090b81c981a063810120806850240c775824926f0385018efe020242efd03851c0809018508c36063810121703899f80c7
  | 7, 0, 15 => 0x2025f6030a11818e172180c0e1419831c12170181c0233063810961701834280c7049f006070a0cc18e7a0480c0e6e1b031c08178300c0e140038242f050181c280c70f82406070a0d820e040485c0e140d181c08090bc100e14063b682e0303850660c70205e06070a06018e35020242e0303c09c003502024100d0a30242e140c868660c7
  | 7, 1, 0 => 0x20242e030a43818e040485cde070a121c08090b80c0f0d0638d41e090b80c0e147020242e035e06418e040485c066361831c08090181cac0106381012170189c280c7020242e038607418e041e024060d00831c08098580c0e14063810120803852140c70202612070a0d818e040b80c0e4c0c031c08170181c621806381210170181e0e0c7
  | 7, 1, 1 => 0x20242e0303c5018e040480e260d00831c08090bc480e2606380c0e141b060660c7020242e070a44418e040480c0ebc1b031c08090b80c0e45063810120303a006c0c70202410070089818e0404a6c100d0a031c08092480c1a01063bb91e170181c280c70212c2e0303851f2e040480c0e1488109c08090b80e1e14063810121703804a00c7
  | 7, 1, 2 => 0x10120d0086818c580485c06570a3e5c08090b80c1b0006381012170181e320c76d05c92030385018e35020242e03039a9c08092480c1a1406381012170181e300c71a81012170181c22e040485c06078b831c0809018dc28360638101203640506c0c70205c06075cc5818e040485c060700c55c080901acc023606381012034581c020c7
  | 7, 1, 3 => 0x10127c1905018c0404c7c06070a031c08c00b80c561428b824060d0a0d8660c7020242e038f05018e040480c1a148e831c08090b80c0e0102b8102e030a1c0300c7020242e03038522ae040485c06075a831c08098e01c2836063811800904034280c7020242e0303c6c18e0404ae8060714031c6a040485d04070a3810131a03804340c7
  | 7, 1, 4 => 0x485c10070a08c18e041e134060700831ce2090ba0c0e1406381012179281c280c7020242e080680418e040485c061492031c3e090b80c0e11083810127c04034280c7020242e0303b4818f230485c06070a031c08090b81c292206381012b401834020c7908242e032b85018e040485c06073b831c2f202180c0e1406381012170385034487
  | 7, 1, 5 => 0x24b82e030385018e040480c1a1400831c00040480c024606301012c103a006c0c7020f09a030385018e040497006070a031c080901a442836063cb42e0303852580c70202406280c8d818e040480c0e1495831c08090b80c0f2a063810120803850192979423c2e030385018e040485c060793c99dd6092480c1a1406381012175f1b03a0c7
  | 7, 1, 6 => 0x9b010121701cd428e040493406070d831c08170181c501806381268170181c280c70485c0607800cc18e0404ccc060d0a031c088f0ba080e1406381012ba01850320c7020242e0803851f2e040485c060799031c08090bcc40e140638101217038a0340c70202410071580418e040485c07300a031c08090b80c0f2f1138d42e030385030337
  | 7, 1, 7 => 0x202678030a1c018e040480c100d00831c08094d80c0e1421381012179d81c280c70485c06070a4e818e045b82410070a031c08090b80d7019113811b4170181c020c79c8d408090401c28e090b8200e0119831e42090b80e70140638249a0303804660c70485c0607118a018e040480c0e149b831c6a090b80c1a1419b810120806850300c7
  | 7, 1, 8 => 0x202680030385018e049f85c06070a031c08090bb780e1406381012170181c280c7020242e03148a018e040485c06b340031c0809200200e140638101217490c8020c7020267c030380418e0404a48f8320a031c080901834020c2138242e1c0181c2810702024073d0385018e040485d3407618fdc00040485c64310633b91e170401c280c7
  | 7, 1, 9 => 0x22ec2e0303ae418e040485c0e14a4831c08090181c29480638101203068506c0c7020242f470385018e00020201a140c03180809a300c0e140638242e03038528a1070202410070086418e0404d1006070a031c09430181c2942063810128c01850320c70485c07410a0cc18e090b9f80e1419831c08090b9b00e140638101203068046c0c7
  | 7, 1, 10 => 0x20242e08068a018e04a605c06070a031c6a040b80c0e140c381182070a0d8300c7020242ec10385018e0404d2c100d0a031c08090ba482887063810127c0181c620c7020242e035693018e040485d180713031c08095a020521406381012080685018107020242f030380418e040480c0e141b3e5c08097d80c1a140638102e0303852940c7
  | 7, 1, 11 => 0x2024060d0a53818e04048201a14060e1c08090b8a0321a06381012170181e9a0c702024060d008307ee04048201a2f0a031c08170181d0018063810121701850e00c7020240e14282a418e1703850341819831c08098901c4c360639e82e03039b8300c70023c2e820385018c1f0b80c0e140c041c08095d00c0eb9063810121789098320c7
  | 7, 1, 12 => 0x2026a4030385018e0404d44060d0a031c0809490201a1406381013500181c280c70001012080680418c040480c0e141b031c08093e00c0e3e0638100607140d8300c7020242e030a53c18e35020242e070a141c6a040480c80070a3810121741ab4280c7
  | 8, 0, 0 => 0x2c01012170181c500c8020242e0303d60280c8020242e038981c020c8020242e03ab81c280c80205c0607ab050300c8020242f550181c280c8020242e0303852a80c80485c060706850660c8020242e0303850bc0c8020242e0303852a60c8020242e070a0a0340c8020f012170181c280c8020251e170181c500c80202406070a0686c0c8001c412170181c280c7020242e0803850a00c8
  | 8, 0, 1 => 0x205c06070a0a0300c80202406070a0746c0c8020242e030385020228020242e03ae81c280c8020242e490181c280c8023cc12170181c020c8020242f1203850340c802570121701834280c8020242e92018c8280c8020242e03ad81c280c8758242e0303850660c80000008090401c020c6020242e0303850186d802026b4170181c280c8020242e0303852b20c8020242e030a074320c8
  | 8, 0, 2 => 0x5dabc12170181c280c8020242e03b081c280c8020242e080385018008020242e9a0181c020c8020242e03038523a0c8020242f200181c280c8022ec12170181c500c8020242e0303852c00c802026781701850320c8020242f5f0401c280c8020242e036f01c280c80001012170181d70227020242e038981c280c8020242e0303d78280c80001012030a0646c0c700010121703804340c7
  | 8, 0, 3 => 0x102e0303804300c77581012170181d6a0c80202568170181c020c81a81012170181c28b9802026c8170181c280c800010121703850340c70485c06070a0cc183880205c06070a062c60c83d0242e0303850660c8023001217018ac280c80205e240303850300c8023cc12170181c280c8000d408090b80c0e287020242e03b101c280c80485c06070a0d8660c8020242e033601c280c8
  | 8, 0, 4 => 0x20242e0303852d60c804bec2e0303850660c8b501012170181c280c8020242e03038510e0c8020242e0303ae0500c8020242e0306850500c8020242e0303da4280c80001012170181d860c70205c06070a062d00c8020242e9a0181c280c8020242e0303852ce0c8020242e030380418228780242e033081c280c8020242e030385019668020242e0303d94280c8020242e4d0181c020c8
  | 8, 0, 5 => 0x1a81012170181c56148020242e03039b83a0c8020242f1201834280c802025841703850340c802026248c0181c280c80202536170181c500c8000102e0303850300c7020242e070a068183f8025bc12170181c280c8020242e030a5b8320c80202568170181c280c80202406be038506c0c8020242f6d0181c280c8b601012170181c280c8020242e0303ce0280c8758242e490181c280c8
  | 8, 0, 6 => 0x20242e0303dc8280c8000242e0303850460c7020251e03038506c0c8020242e03b881c280c8020242e0303850020c8020242e030385019708020242e03038040c0c800010121701834020c70001012d10181c280c7020242e0303804181080485c066103850660c81a87c08090b80c0e148770251e170181c280c80f81012170181c220c804a3c2e0303850dc0c8020242e030385018228
  | 8, 0, 7 => 0x7801012170401c280c8020242f750181c280c80202634170181c280c8020242e038181c280c80230012170181c500c8020242e03038500c0c800010121701834280c70202666170181c280c8ae0242e0303850660c800010128c0181c280c73d01012170181c286d8020242e0303850181080205ee80303850300c8020242ec10181c280c82c0101203038506c0c8020242e030385019738
  | 8, 0, 8 => 0xbd01012170181c280c8020242e0303852f20c80001012170181c28f97000d408090181c28367020242e0306850183f8020242e037b81c280c80202568170181ca60c8020242e0803850300c8020242f780181c280c8020242e0303852ee0c80001012174581c280c70202536030385018428020242e0303852ec0c8020242e030701c020c8020242e03038a0192681a81012170181c281d8
  | 8, 0, 9 => 0x20242f7e0181c280c8022ec2e0303851720c80001012170181c360c71a810121701af80e148020242e08038c8280c8025f412170181c280c80202406075c0506c0c8020242e0303df0280c80485c06070a0a0660c80232c12170181c020c8020242e03038502042877010121703850340c8020242e070a1b8340c8000101217019ec280c7020242e0303852f60c8020242e035c050320c8
  | 8, 0, 10 => 0x20242e0803850bc0c8020242e030385019868c28d408090b80c0e148000242e0303804660c7020242e0303853080c80260c12170181c280c80232c12170181c280c80485c06070a0cf040c8020242e03c081c280c8c001012170181c280c8020242e03038983a0c80250c2e0303850300c8020242e0303850a60c8020242e030401c020c8020253603038506c0c8020242e03bf81c280c8
  | 8, 0, 11 => 0x10120303a006c0c77581012170181c020c8020242e1c0181c280c8003b91e170181c280c7c501012170181c280c875811b4170181c280c8020242e039a81c280c81a96008090b80c0e148020242e030a06418008020242e03038a1620c8020242f890181c500c8020242e9a0198c280c8020242e0303804184281a810128f0b80c0e1480202710170181c280c80261c12170181c280c8
  | 8, 0, 12 => 0x20242e0303804183880001012170181d6a0c7020242e03038531c0c8020242e9a0401c280c8020242e03038c8500c8020242e03038046c0c804b082e0303850660c8020242e0303852000c8020242e030395c500c8020242e0303850198d800010124901834280c7020242e03038a0660c80001012178901c4c0c7020242e03038a0300c80202718170181c280c8020242e0303853160c8
  | 8, 0, 13 => 0x10120306850020c70263c12170181c280c80232c12170181c980c8020242e490181c500c8020242e035b01c280c82c01012170195c280c83201012170181c020c8020242e03038524e0c80205c06070a098300c8020249a0303850020c81a8102e0303850300c8020242e03039ec280c8020242e03038506c0c8020242e9201834280c80202568170401c280c8020242e0303851520c8
  | 8, 0, 14 => 0x205c06070a2e4300c8020242e03038a018228020242e4d0181c500c8000102e03038a0300c7c901012170181c280c8020242e0303851f80c80202406072b8506c0c8020242f910181c280c80202720170181c280c8000101217038a0340c7020242e03068504c0c80202406070a0d8300c89c81012170181c280c81a81012170181c280080257012170181c020c8023cc12170181c500c8
  | 8, 0, 15 => 0x5181012170181c280c8020242e0303852c60c80202406070a0da3a0c8020242f120181c280c81abc008090b80c0e14802024060803850020c800010129b0181c28427020249203038506c0c80f8102e0303850300c8020242e0303850500c80202568030401c280c8020242e0303853260c80202406070a0daa60c8020242e0303804500c80202406b3038506c0c8020242ec1038506c0c8
  | 8, 1, 0 => 0x202406070a0046c0c80232c12170181c500c80001012176f01c280c70202406070a0d818228020242e03038532a0c8020242ebe03850340c8020242e610701c280c8020242e030a004320c8020256803038506c0c80001012170181c280c7022ec12ba0181c280c8020242e031001c280c87881012170181c280c8020242e030701c500c80202728170181c280c8023cc1203038506c0c8
  | 8, 1, 1 => 0xd408170181c28187020242e03038a06c0c80001012176081c280c7020242e0303e60280c81a81012174d00c0e1480202406070a5ec6c0c80242012170181c280c80001012fb01834280c70001176170181d720c71a81012172480c0e148000101203068506c0c7020242e0803850199780205c06070a062840c80001012173601c280c7020242e0303850183f8020242e070a06819968
  | 8, 1, 2 => 0x20242e070a674340c80f81012170181c020c8020242e920181c620c81a81012170181c28428020242e0803850183f8020242e0303853380c802025f61701850320c80266c12170181c280c8020242e03038504c0c81a81012170181c280c800010121701850e00c70266812170181c280c80202732170181c280c80226c2e0303850300c8020242eba0181c280c81a81012170181c28018
  | 8, 1, 3 => 0x20242e0303850a00c8020242e03038a1780c8cf81012170181c280c8000101203038506c0c7020242e0306850660c8020242e0303850199e8
  | 9, 0, 0 => 0x1012170181c280c7020242f120181c280c8020242e0303850500c8020242e03038506c0c8020242e039a81c280c80232c12170181c280c800010121701834280c7020242e030385018108020242e0303850020c8020242e030385018228000102e0303850300c70202568170181c280c8020242e9a0181c280c800010121703850340c7023cc12170181c280c8020242e490181c280c8
  | 9, 0, 1 => 0x101203038506c0c7020242e03038504c0c81a81012170181c280c8020242e0303850183f8
  | 10, 0, 0 => 0x1012170181c280c7
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 49
  | 6 => 58
  | 7 => 67
  | 8 => 76
  | 9 => 76
  | 10 => 67
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 128 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 9 0) :: stateWires n (ids >>> 9)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xcc38e071e732c78f19b43fe81c0000000000330001c0003fffff830003400000000001fffff00000007ffffffc000f03f0781f83cb80fe1c7c7f66000038001903c000001c000e0018300034198000e6c7600000fffff8000000000000
  | 0, 1 => 0xf03f000000003fffffc6000000003c0fc001c07f000e303300001c000c81e0006c0e7bffffffffffff80000000000fffff80000000660003800001c00306000680000000000000001fffff00fffff807f81e0000f0000787000038383e
  | 0, 2 => 0xffc007fe003f3ff001f9f9ff800000000001fffffe00000000001c00000fffff800e00076dac1b2d1b8cd9a87f6bbc0000600003c0000018181f0000000000000300001818e40edb58365a3719b350f8001fffff000000000000000000
  | 0, 3 => 0xfffffffffffffffffffe00001c0033e000683f0001cdcec00c300061803183040d0d73ff800ffc007e7fe003f0000fc7ff9f3fff2f99fffc64e207e07c3f03e1a3f80f1c1c04cf1c7e386334e1c3992f005fffff000007f800003fc03f
  | 0, 4 => 0xc00000000030060001b031e801b0300c80640066003c2eb301c61c063c81e039ec8e7a00000f0000187000000383afffff8000000066cd43e00001db6b06cb46e00000000003ffffe1c000c8000000000019f000cf8007e0fc0037373f
  | 0, 5 => 0x7000000780000038019e38c38f3997c3873251ff40edb5830003419b350f800000000ffc00007fe00003f0000000071e700078f18003e0661c7038f39960000000000330e001c780ca1e3c06d0ffbf89253e4d2e473265780944
  | 0, 6 => 0xc038c001e630c60f11b437e801ffc00ffe06007ff030300000000000000fffffffffff986180e30c658f1823687bd000007ffffffc0000001fffe01c0000f018400780c203f000db18065833183340ded7798000fffffe47fffff63ffd
  | 0, 7 => 0xf03f0781f83c8000000000000000300000603000018d8ec0e0000000000198000e0c7207000fffff9a7ffffc73ffb0000060c000006600001b0001d8630600068336081ed8ec00001fffff00003c00001819871c0e3ce6580000000000
  | 0, 8 => 0x380060d968d06600039b1d99ffffc7ffe6fc3fff27e30800db180658330033001e175ff800ffffffe00000000000000007ffffc03ff00001f807fe003ff001f800000000003ffffe0000000e03f8718001ff800ffc007e7000038383e
  | 0, 9 => 0x33cf3f8e79cd3873ee4bc21063ffc39ffe160cfff03070000001ff80000ffc00007e0007000c1b2d1a0cd9a8736bb00000071e7003ffffe003e007ff803ffc01c3fff01f1f07ff0000000000ffc007e0001fffffffc007e00000000000
  | 0, 10 => 0xcc38e0000000078f19b4000600000000018000000c000f3ff000007ff03ffc007e0180076da00000000cd9a87c63903b6060d900d866cc03fb5df800000000181c0000e000f330e39fffffcb000000000001ffff0ffff878ffffc7c7c1
  | 0, 11 => 0xc0380001e030860f01b437e80000300000600000000c0e80e0018365a37198000e6d77e0000f0000787c0003e3e3f000007ffffc0078000003807e1c73f8f39f7fc78cfaffffffffe1f81fff1fc07ff8e7ffffff0e3ce65fffffffc7fd
  | 0, 12 => 0xc030c0018630c60c11b435ef81803c0c01e5c0600e2e2fb30e381c79ccb003c0000181fffffc18001a7fffffff63bcc38e071e732c00f018407e000003c0fc001fffff00e303c0fc00000000e03f8718000076dafffff9b80000000000
  | 0, 13 => 0xf03f0780003c380fe1c7c1f01db6800000003366a1f0003fffff8365a3700000000001807c0c03e079001f830f0feffcf3ffe79ff39f3efcbca301d86306c306e336081edaef30e381c000cb1e0006d0e7be0000f00000070000383800
  | 0, 14 => 0x386160c108d0660c43bb1d800003ffffe01c000000e00000d818064032183300ded779871cf1c31e5f0e1cf6b83df0380781e03cb80001c1c1f063b1739c8a740ce6503c6ebff0000000000ffffffe000067800f1c001a70e00093802
  | 0, 15 => 0x780000038000001c00781c03c0f01e5c0780e2e3f800001fffff00000007f807ff8000fe0007c7f0003e3f3fcc38e071e732c78f18003e07fffff06cb46ffffffffdaec0edb4006180319b350f8d73e06c0f0000787019838f83e
  | 1, 0 => 0x3fc7fffe1fcf7ff0fe7bf81801ffc00ffe07ff800fcfcffc0fc01f81f0de03f8718e02006c0f0320197019800f8baf0000781f83c380fe1c1c7f781f83c0fc001c07f0e3e303ffffffffffff000007ffffe077ffc1bff9b8cdffc7f6fb
  | 1, 1 => 0x3ffffe0000066041038309903c184d81df4ff1cfff8673ce7c3b92f205e7000f18007a7cc003f3e3ff0360781903cb80cc1c7c5f000003ffffffffffffff00000e0018300034198000e0001fffff000007ff0e1cfff83f
  | 1, 2 => 0xfffffe0d968dc66cd43fb5de7db6b3ecb5fe3f66adfdefc0e0018300034198000e6c779871cf1c319a0f1e336b8020fc0f87e07ffc7f01e3839ffe1ff3f8ff9f7fc7fcfbffff30e381c000c81e3c66d0e7a780fcfe03e1cff01f0e7f03
  | 1, 3 => 0xf0380780003c380f01c5c1f001fffffffe07fffff03ff0000000007ff00003ff800181ffffffffffff8f00036073dfffffffffffffff001f9f9ffffffffffffffc07f0e3e3f80edb58365a0319b350fed73877dac1bed7b8cdfab7f6ff
  | 1, 4 => 0x380060c000d066cd439b1d801b03c0fc065c07f003e3e80ed81830003419b300fec76006180e3ce018f1e30687f9003ff801ffc0fffffffffffe61c7038f39963c78cd81ff4000007c9a5c8ffffffffffe60fff307ff81f03ffc8c8c0
  | 1, 5 => 0x3b6d00000003ffffe3e000661c6038f31963c788da1ff7300001c79cc81e3c66c0ffbffedafffffff80000000000ffffff80003c3fffffffc1f7800000000001c0000e000003f0001f8000c1fc000e0e02678e3f1c319a70fffc9f8c2
  | 1, 6 => 0xffc007fe003f3ffffff9f9f800003ffffe01c07f000e3000edb5830003419b350fec77fffe0ffff07f7fffc3fffffcc3ff871fff2c78fffb63fefe3cf4f9f7b97fcf9dfa3ff7302081c184c8060c2600288076dac1b2d1b8000000303a
  | 1, 7 => 0x7ffffc0078f18003e067df7b3efbdfe3f7eedfdffffffff8365a37fffffff8001f88003e400647320038090403b6d7ffffcdfffffe3fffd81c003ff00069ff8001cfcec000018365a0019b35006d01ffffffffffff8cd9a87f6bb
  | 1, 8 => 0xfffff8000032c00001fe01efffffc00c30060000000000330e381c79ccb1e000000e01ff800ffc007e0f00036073d03b6d60d968dc00cc00785d7ffb6bffcb5ffffe6afffeffc0fffe07fff3e03fff1f1fd9871cfffffe5ffffff6bffd
  | 1, 9 => 0x30c601860cc60c1035b5d87e07c3f03e1bffffffffffff1fcbe07e0fae03f871f1fc006180e30c018f1820687b9ffc007ffffff3ffffff9fffe7c00038001903f000dc1cf7f12407c9a0c8e64c87012899871c0e3ce658f00036073d
  | 1, 10 => 0x3b6d60d968d066cd43fb5d81db6800c30063366a1f000000001e000000fffff8070019871c0e3ce658fdfbb687fdfff8e071e732ffff19fc3fe81c00306000680000000c0ebff0001c000c8ffc007e0e7a1f81fffc3f9e8fe03c73f03
  | 1, 11 => 0xf3bf078df83dbe6fe1fff7ff81f83c0fc1e5c0000e0e0fbff24bff9a5fcffccafe7efe007e0003f001001fc00c0c0f0000780003c380fe1c1c1f000003ff00001fffff00fc03ffdb5ffe5affffc007e7e7fff800ffc00007fe003f3f00
  | 1, 12 => 0xcc3ee071e732c78fd9b63fefffc700000001ffffffe00000edb58365a3700000000000077dec1bef1b8cdfb87f6fbcc38e071e732c78f18343fcffffffffffffe0066003c2ebffffe1c79cff1e3c67f8fff9871c00000658000036803d
  | 1, 13 => 0x3bffe0dffcdc66cd43fb5dffffffffffe01fffffffff03ffffe0000000fffffff9289fffff003ffff801ffffc0fffffffffe003f3ffffffff9fffe0030600069ff800fcd8efc0fc1fffff00ffffff1ff81e07e0f03f079701fc38f8c0
  | 1, 14 => 0xfffff871e732c78f19b43fefffffc00ffffe00000ff03ff00d8180640f20033061e17c00000f1bfd007ffffc03ec0fffffffffffffffffe01fe0000003ffffe07fffff00ff0000001ffffffffffffffffffffffff03f0797fffffff8fe
  | 1, 15 => 0xfffff800003f000001fe01ff81f83c0fc1e5ffffffffffc000000000000e03f871f1fc188050e4028403201400100fff8e7ffe73fffff19fdfff81db6b06c306e3366a1fdaefffffe1c79ccb00000000001fffff00000007ffffff0000
  | 2, 0 => 0x1f2694039932a004a07ffffffffffffff80000fc03ff0000000000ffc007e0001e07e0c03e079701fc38f0fef03f0001e030b80fe1c607e01c00306000683366a1fdaec3f27e1f9bf0d1fccf8e0e82076dac1b2d1b8cc0007363b
  | 2, 1 => 0xcc380071e732878f19b43fe99e38fc70c669c007021e0080edb58300037198000fec779f7de0e3ce658fdfbb7c7fdff8007fc003f3fe001f9f9f801c7000f38060078c020303c0fffe07fff3e03f871f1fdf8925fffffe47fffff83fc4
  | 2, 2 => 0xfc4929f2003239932bc04827e2494000019000000e000100e001fffff3400000000000076dac1bff9b8cdffc7f6fbcfb8e67de73fc7ef19bdbfff9dfebc6ff5eff37fafffbfcff07e7f83f0dffc0f9e1e02000000000000001ffc0c0c0
  | 2, 3 => 0xf38007fe003d3ff001f9f9fe61c7038f39963c78cff1ffc00ffe0000000003ff818001e07faf03fd79f01feb8f8fe0380060d900d066cc039b5dffe07fff03ffbff80ffcfcfc0ed818365a3619b350fed76077ffc1b2d1b8cdffc7f6bb
  | 2, 4 => 0xfffffffffffff9932bc04a27e2494f934b9000000000003c1fc3e0fe1f2e07f8f1f1fc678e3f1fff9bf0e1cc978c2f3bfd00000003ffffffe00007e07c3f03e003f80f1c1c03ffffe1c000c8fffffff8e7bfffff00000007fe003f0000
  | 2, 5 => 0x39932bc04a2000003fffc001fffff00ff0000001ffffffffffff807ffe00000fffff8000000003fc0003ff801ffc0c7fffe3e3e081db6b06cb46e337ff1fdbeffffc1fffe0fe00000000000076dafffff807ffffc7ffc0
  | 2, 6 => 0x3fe001ff00c00ff80606019e38fc70c669fffffffffffffffffffffff1e3c66d0ffa00000fffff807ffffc038c0fff8e7fe003f3fff19fdf9f81d80306c006c336001edaefc0fc7e07e3f2e03f9f1f1fd9871c0e3ffe58f1e33687fd
  | 2, 7 => 0x67df7803ffffe01be07ffb03ffc81fdffe60fffeffff001ff800fc1f8006e6e7fff8e3ffc31fe7fe1cff7f3ff03f00000030380fe1c601e000003ffffffe0000000daefff001ff800fcfffffffffff9800000000000f000360000
  | 2, 8 => 0xf03f0781f83cb80fe1c7c7f7fe003ff001f9ff8001cfcec00000000000000000007fffff925ffc007e7fe003f3f3ffffffffe003ffff001fff9fffe00000001f800000fc00ff300001c79ccb1e0006c0ffbff821ffc10fe7fe047f3f3f
  | 2, 9 => 0x3387178c188d3860e44bc0100038c000c6000007301000000db18365a3319b350ded7600000fffff9a7ffffc03fc2f3b6d78d96bdfe6cd5fff5fffffffc70c7fe00000ffe0fc3f03e1f81f0d1fc000e0e02006da003ff81801ffc0c0c0
  | 2, 10 => 0xcc38e7ffffffc78f19b5fffffffff06cb5fe3366affdaffceff58365a37f9bfd7fed77ffffffffffff80000003fff0036d0019680c00cd4060407fe003ff001f9ff800fcfcffff001fffffffffc007e7fffff800ffc007e7fe003f3f00
  | 2, 11 => 0xfffffffffffff80001c1c1f19fbefc7cf66ff3e7b3ffaefc0fc1e07e0f2e03f8007181e07e0ffffff97fffff8fffef03f0601900cb80fe1c785d01db6bffcb46fffe6a1ffeeccf1c60000034000001280040000000000000f1e3000000
  | 2, 12 => 0xffffff8e18fff870e7ffc1f80186000c300600000000003ffffffffffff1e3c66d0001ffffcffffe7ffffff3ffffffffff8000000000001fe00067df7b06cb46e3f7eedfdaef3efbc00000001fbf76f8000000000e3ce65800000007fd
  | 2, 13 => 0xfff8e7fffffffffffffdffffffffffffffffc387325e00bf0ff9fc7fcfbe03f871f1fd9871c0e3ce65fffffffffff000000000000000001fe01fffffff3efbdfffffffffdffc0000000000001e3c66d0ffa076da000001b8000007c03b
  | 2, 14 => 0xfc0f800000007f01e3800000007c0003e020000f000003c0ff1e07f8f3f83fc7dfdffffffff03f07ff01fc3ff8ffffffffffffc000000000000661c7000f01843c78cda03f0000000000000e03f8000001fff1cfffce7f80000000000
  | 2, 15 => 0xcc38e7fffff2c78f19b43fe800003f8ff801fc7fc00ff03c0001ffffff0ffffff07ffdffffffffffff801e03080fcffffffffffffc00ffe060607fffffff00001ffffffffc00cf1c60000000e1c399280000000000000007fe003f3f3f
  | 3, 0 => 0xfff6d7fffffffffffffffff800003ff000000000000000000001fffff00ffffffffffe00000f1c319a00000003802fffffffffffffffffe3fffd80000306cb46e0000000daefffffffffffff1fbf76fefffffffffffff807ffffffc000
  | 3, 1 => 0xcc38e7fffff2fffffe01fe07fe003ff001f8330001cd8ec00d8180640320000000000000000fff2d007ff9a803f800380d00c068146601438300fffffc38f3997fffffff0003f1fcbfcfe5fae67faf1f3fd9871cfffce65fffe336bffd
  | 3, 2 => 0xf0000780003c0000000000007e07c3f03e1a0000000000000ffe000000300000018001ff800ffffffe7fe003f3f3ffffff9f2697ff9932bfe4bffffffffffffffffffffffcfffeffdff7feffffbff7ffffffff00fffc07f7ffe03fbfff
  | 3, 3 => 0xfffffffffffffffffffffe0000000000000000000000003ffffffffffff1fc078e0e02006000030001001800080b8c03807fffff0bfffff85ffe7fffffffffffffffffdafff7ffe39fff9cffffc007e7e7ffffff00000000f1e3368000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xccb8e2f5e737d78f19b4ffeabc9220400040732207f804bfffffd7f7f7f956af880843fffffa96bb907ffffffe012f13f07a1f83cbaafe1dfdff6648217a511bebc280907fb55e491872087f399103fed7754db7fffffc04ab57c00400
  | 0, 1 => 0xfb7fbd4b5dc83fffffdf009501683d0fc101d57f080ef3332410bd288df5e1406d3ffbffffffffffffcab57c40421fffffd4b5dc82f7efeff0092bc9230e410fe22000101086a9b6ffffff80fffffc07f99e2240f414079754a83bfbfe
  | 0, 2 => 0xffd247fea23ffff541ffffffdbfdea5aee41fffffef804aa9b6ffffff80fffffc07f98af6dac3b2d3f9cd9a9ff6bbd11206a0a03c9aa541dfdff2248210a410be302005a5ae55edb58765a7f39b353fc867fffffa96bb904ab57c40000
  | 0, 3 => 0xffffffffffffffffffff219efc9237e511feff2a0fffffd12c30856185f183042d2d73ffa48ffd447fffea83fe433a86db9e37de0319bbf004a207607c2f03e1a2a80f101004cd1c74286320a1c3992c004ab248000003f800001fc033
  | 0, 4 => 0xc49042b4a237d68501b4ffea89b0300c80e4516606fcaeb32556bd2ebdf5e169ed3ffbe2240f414079754a83bfbfefffffd4b5dc82f7efeff0092bdb6b0ecb4fe2244a101087ffffffffffff956af880843bf248df9447fbfca83fffff
  | 0, 5 => 0x880002f4a22017850100fe619a38fdf5d7ff4387325ffbd5edb58765a7f39b353fc86754db7fffffc07ffffe03fcc8828a2f5e720178f1900fe6777efffffffbf2ad5f10108732e10bd788df5e3c06d3ffb509253c4d2c063265600944
  | 0, 6 => 0xc4b8c2b5e637d68f11b4ffe8016dc00aee000055f0000000000000000006a95077f7bd996185eb4c6faf1a2369ffd000002b4a237c0000000ff6e01c0150f01a494780ca6ff156db1856587f38b343fed77ddfbffffffefffffff6bffd
  | 0, 7 => 0xf13f07a1f83ca00aa0000102ac9230a410fe712207fdaed5e491872087f399103fed77fffffffffffffffffffffff0200061c82000e644001b442bd9630ec30fe736287fdaeea9b6ffffff80df7efc03f999971c5ebce6f8a143040421
  | 0, 8 => 0x57b6d61d969fce6cd4ffb5d99b7de85aee4143d7f25800956db1856587f38b343fed77ffffffffffffcab57c40421aa6dbfffffe03fffff01fe67fe923ff511ff2a800101087fffff52d7720fffffffc025ffa48ffd447fffea83fffff
  | 0, 9 => 0x334f3d0a59c82872ee4b0010436dc21aee0008d5f000002a9001ffa8880ffd50407f98af6dac3b2d3f9cd9a9ff6bbaa6dbfffffe03fffff01fe60776a02fad01a2ad50101007ff4915280020ffd507fc025ffffffffffffcab57c40421
  | 0, 10 => 0xccb8e0414500178f19b400860080150501a494280ca6ff3ff4915280020ffd507fc024af6dac3b2d3f9cd9a9ff6bb57b6461d921fce6cc0ffb5df88903d0501e5d52a0efeffbbbf7ffffffdf956af8808421ddbf0bebf868ab57c40401
  | 0, 11 => 0xc4b842b5e237d68f01b4ffea8890300400e4512206fcae95e491872087f399103fed77eb248f69447ffd4a83fffffaa6dbfffffe037dfbf00fe67edd73faf39fffd7acfffffd7f4be1781f7f15407bf8867fffffffffffffffffffffff
  | 0, 12 => 0xc4b0c2b5a637d68d11b4ffef89903d0d01e5d56a0efeffb32e38bd79cdf5e3c6483fdbfffffebfbfbfffffffff6bbccb8e2f5e737d78f19b4ffed536dff5fef01fffff80ef33c4fc14056020eabf877c025ffffffffffffcab57c40421
  | 0, 13 => 0xf13f07a1f83cbaafe1dfdff2bdb6a048a4407366a7f804bfffffd7f7f7f956af880843a27c0d43e079355f83bfbfebb4f3dea79e839f3ef4b4a32bd9630ec30fe736287fdaef32410bd288df5e1406d3ffbe2240f414050754a83bfbde
  | 0, 14 => 0x5796561c929fce64c4ffb5dd536dffffff01fffff80ff3156d91856487f38b303fed76cdaaba1431afd0e1cd6a031f13a07a1e03cbaaf41dfdff2cbb1721c8ae459e656fcaebfffff52d7720fffffffc02466840a14001050e08096002
  | 0, 15 => 0xa00007a0a0203aa54101de6789d03d0f01e5d57a0efeffaa9b6ffffff80956afb78825fb248fe9447fff4a83fffffccb8e2f5e737d78f1920ff6ffffffafefefffffffffdaed5edb58765a7f39b353fed77e26c0f436079755b83bfbfe
  | 1, 0 => 0x3fc7fd5e1fcb6d70fe6b2018016dc00aee00d57ffefef7bc4fc1455682deabf877c827e26c0f436079755b83bfbfef13f07a1f83cbaafe1dfdff789f83d0fc141d57f0efef7956490ad288ff000003fbffeaf7ffc3bbfbf9cddfdff6bb
  | 1, 1 => 0xaa6dbd4b5dc03fffff01000664c317a719bebc384da7ff4ed1cf5286720a5c3b92c005ef248f79447ffdca83ffffff13607a1b03cbaadc1dfdff0000015a511bed52a0ef90cd5e491872087f399103fc866ab248000003f904081fe033
  | 1, 2 => 0xffffff5fdfdfef7efeffb5defdb6b7edb5feff6eaffffff5e491af288ff7b9507fffff9971c0828a002f1e33680100ec0f85e07d7c5501e20210fedff3faff9fffd7fcffffff32e38bd79cdf5e3c66d3ffa7b0fcaa83e16da41f0d6403
  | 1, 3 => 0xf13a07a1e03cbaaf41dfdff5536dffffff01fffff80ff3000b6e0057700002af800001ffffffffffffefbf7f69ffdffffffffffffffffffffffffffffffffffffffffffffffd5edb58765a7f39b353fed77af7dad7bed7fbddfabfffff
  | 1, 4 => 0x57b6d61d969fce6cd4ffb5df89f83d0fc1e5d57f0efeff95ed91876487f39b303fed779971c5ebce6faf1e3369ffd002db8015dc01aafffdfdef665c717af39bebc78cda7ff40000028080806a95077f7bc40db7206bb8040357c00000
  | 1, 5 => 0xfffffd4b5dc83fffffff009665c617af31bebc788da7ff732e38bd79cdf5e3c66d3ffbffffffffffffcab57c40421ffffffebfdfcbfffffffdff7889028000041d52a0ef80483b010178080d15400080802668e3a14319050e1cc96002
  | 1, 6 => 0xfffffffffffffffffffffffd536dffffff01fffff80ff315edb58765a7f39b353fed77fffe8ffff47fffffc3fffffccbdfaf5fff7d78fbfb4ffef67cf5fbf7bbfbcf9dda7ff6202083818480460c2401288af6dac3b2d3f9cd9a9ff6bb
  | 1, 7 => 0xaa6dbfffffe037dfbf00fe66fdf7b7efbdfeff7eefffffffffffd7f7f7ffffffffc867508003c4404063220200944fffffffffffffffffffffffffe923ff511ffffaa0fffffc089258765a0039b35006d11ffffffffffffdefdfdff6bb
  | 1, 8 => 0x55924000001fc00000fe019ffffffafefeff2ad5f10108732e38bd79cdf5e3c6483fdbffa48ffd447fefaa0369ffd57b6d61d969fce6cd4ffb5dfffb6bffdb5ffffeeaffffffc4fefe87f7f2eabfff7f7fdddfbffffffefffffff6bffd
  | 1, 9 => 0x55b2c615861fce2c50ffb5d87607c2f03e1affaafffff7fc4fc1e87e0f2eabf877f7fd996185eb4c6faf1a2369ffdfffffffffffffffffffffffefc9237e511feff2a0fffffea1240789a080c64c84012899971c5ebce6faf1e3369ffd
  | 1, 10 => 0x57b6d61d969fce6cd4ffb5dabdb6b0ecb4fe7366a7f90cea9b6ffaff780fffffc077999d79edfbef6fbfdfbb6bffdfffae7ffe73fffff59fffffabc9230e410fe732207fdaefff491ffa88ffffd507ffffe1d81f0bc0f868aa03c40401
  | 1, 11 => 0xf7bf47bdfa3ffeefe1ffffff89f83d0fc1e5d57f0efeffbff6dbffbadffffddafffffe005a0002b00000154000000f13f07a1f83cbaafe1dfdff5536dffffff01fffff80ff33ffdb5ffedafffff757fffffffa48ffd44507fea83fffde
  | 1, 12 => 0xddbee6f5f73fdfafd9ffffffffffea5aee41fffffff804bfffffd7f7f7f956af880842af7dec3baf3f9cddb9ff6bbccb8e2f5e737d78f19b4ffefffffffffffff7bf7f7fdaef76eb8bd79cff5e3c67fbffe89208000002f80000168031
  | 1, 13 => 0x57bffe1ddfdfce6efeffb5dfffffffffff41fffffffff7bfffff52d7720fffffffd2acab7ff002bbbf80157dfc033fffffffffffffffffffffffffe923af410ffffaa0ffdaefedfeffffffa0ffffff7ffbde27e0f43f079755fc3bfbfe
  | 1, 14 => 0xfffffffffffff7dfbfb4ffeaac92000000fe000007f00cf44d81a86c0f26ab7077f7fd54db7fffffc07ffffe03fccffffffffffffffffff21ff6d536dffffff01fffff80ff3000000ad288df6a95077ffffffffffd7fbf97fffffffbfe
  | 1, 15 => 0x55924000001fc00000fe019f89f83d0fc1e5d57f0efeff80000000000006a95077f7bc10805084028002201400000fffae7ffe73fffff59fffffabdb6b0ecb4fe7366a7fdaefffffffffffff956af880843fffffa96bb907ffffffe012
  | 2, 0 => 0xa84929e2696031932b004a27fffffffffffffffff90ffb7fffff52d7720fffffffc025e27e0f43f079755fc3bfbfef13f07a1f83cbaafe1dfdff2bc9230e410fe732207fdaec3b27e1793f0d1548f880802af6dac3b2d3f9cd9a9ff6bb
  | 2, 1 => 0xccb8e2f5e737d78f19b4ffe99a38e850c641438732580095e491872087f399103fed77bf7dedfbef7fbfdfbbfffffff9247fca23fffe541fffff80145000a28000050c000003c4fefe87f7f2eabfff7f7fd54db7fffffc07ffffe03fcc
  | 2, 2 => 0xa84929e2696031932b004a2000000000000000000000003ffffffffffff956af880842af7ffc3bbfbf9cddfdff6bbdfbae6fde73fdfef59ffffffbdfebdeff5fff77fafffffcbb07e5783f0d9540f88080200000000000000000000000
  | 2, 3 => 0xffd247fea23ffff541fffffe65c717af39bebc78cff7ffc00b6e0057700002af800001e27f2f43f979755febbfbfe57b6461d921fce6cc0ffb5dffe97fff53fffffaaffffffd5edb58765a7f39b353fed76af7ffc3bbfbf9cddfdff6bb
  | 2, 4 => 0xfffffffffffff5dbbf206b2d42494f134b0108915000003c5fc3e8fe1f2eaff8f7f7fc668e3a14319050e1cc96002fffffd4b5dc83fffffff00907607c2f03e002a80f101003ffffffffffffffffffffffffffffa96bb907ffffffe012
  | 2, 5 => 0x108101004a25536dffffff01fffff80ff32a9b6ffffffdffffffc07fda00000569444000000001fcc002db8015dc0000abe000002bdb6b0ecb4fe7366a7fdaeffffd1fffe8ff956a8080843ffffffffffd07ffffffffde
  | 2, 6 => 0x2da0015d00000ab80000019a38e850c641d7af3efef7bffffffffffffdf7efed3ffb54db7fffffc07ffffe03fccfffae7ffe73fffff59fffffabd9230ec10fe736207fdaefc4fc7e87e3f2eabf9f7f7fd9971c5ebce6faf1e3369ffd
  | 2, 7 => 0xaa6dbfffffe03fffff01fe67ffb23ffd91ffffee0ffffffff491ffa88ffffd507fffffffaebffd75ffffebcfffffff13f07a1f83cbaafe1dfdff0000015a511be00000005aa7ff491ffa88ffffd507fffff9920808000002f0a0368010
  | 2, 8 => 0xfb7fbfebfdfcbfffffdfdff7fe923ff511ffffaa0fffffc00000000000000000003799ffa48ffd447fffea83fffffffd247fea23ffff541fffffaac92000000fe000007f00cf32410bd288df5e1406d3ffbffa69ffd54ffffeac7fffff
  | 2, 9 => 0x3307150818882860e44b00100028c000c600000530000015edb58765a7f39b353fed7754db7fffffc07ffffe03fccf7b6d7bdb6bffeedd5fffffaac92000000fe000007f00cc3b03e1781f0d15407880802005b7002bb8000157c00000
  | 2, 10 => 0xccb8e2f5e737d78f19b4ffeabdb6b0ecb4fe7366a7fdaefdeff5c777a7ffbbfd7fed77ffffffffffffcab57c41fed002490011480000894000007fffffffffffffffffffffffff491ffa88ffffd507fffffffa48ffd447fffea83fffff
  | 2, 11 => 0xfffffffffffffffffffffffbbfbef8fcf6ff73e7b7fdaefc4fc1e87e0f2eabf84077d9f6ff7ffffff97fffffbfffef13f0701d81cbaafe1df95d7ffb6bffdb5ffffeeafffffc44080000002000000128005105140828a002f1e3200000
  | 2, 12 => 0x77d75d0a18dfe870e6ff019a258610ac30be20408101087ffffffffffffdf7efed0863ffffcffffe7ffffff3fffff559240000008000000fe0096fdf7b2eebcfeff7eeffdaef7efbd12556207fbf77fc02400000569446f80000001fed
  | 2, 13 => 0xffffffffffffffffffffffffffffffffffff6bd7f35908ff6ff9fd7fcfffebfe7fffff9971c5ebce6fbf5eb3fffff000000000000000000de0097ffffffffffffffffffffffc0000000000004a1406537b8ab248000003f800001fc033
  | 2, 14 => 0xec0f84a05c005501e2000000005c0002e000000f000003d6ff1ed7f8fffabfc7fffffeb7e8f43f07ff55fc3ffbffffffffffffe8255abe20200665c7170f29a4bc78cda6ff280b414056000eabf8404001fff5cfffce7fcab43040421
  | 2, 15 => 0xeefdfffffff7f7dfbfb4ffed416d3faff901fd7fc80ff33edfefffffff2ffffff7fffdffffffffffffefbf7f69ffdffffffffffffe55abe20210fffffffffff41fffffffff78cd1c74286320a1c3992c004000000000000354a83bfbde
  | 3, 0 => 0xfffffffffffffffffffffffd52003ff511012a800001002a9b6ffffff80ffffff7ffbc00000000000000000000000fffffffffffffffffffffff8000010a410be00000005aa7fffffffffffffffffffffffffffffffffd07ffffffe412
  | 3, 1 => 0xeefdfffffff7ffffff21ff6ffe923ff511ff7ba207fdaed44d8180640720022000004154c92fff6d407ffbaa03fcc0680d01c068344401420200ffffffffffffffffffff90cfe5fcbf8fe5f2eeffaf7f7fdddf1cfffce6ffffeb36bffd
  | 3, 2 => 0xf11207a0a03ca000000001007607c2f03e1a2a80f10100400000000000000000000001ffffffffffffffffffffffffddb69e2697ff1932bfe4bbfffffffffffffffffffffffffeffdff7feffffbff7ffffffff48fffc47ffffe83fffff
  | 3, 3 => 0xfffffffffffffffffffffffd536dea5aee012ad5f000003ffffffffffff956af880842806004030029041801292b8ea7dbffffff4bfffff95ffe7fffffffffffffffffdafff7ffeb9fff9cfffffd67ffffffffffa96bb906fbf7f68010
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 93 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 93 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 416 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 416 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 416 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 416 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 9 0) :: stateWiresD n (ids >>> 9)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 9 0) :: stateWiresS n (ids >>> 9)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 10 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 1 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_127 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)], [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)], [(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48), (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)], [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xffff0000ffff00000000000000000000ffff0000ffff0000, 48), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)], [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_127 == dom_127) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_127 goalM u ys) : RunD dom_127 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_127 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 6 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 6 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 32 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_32 : ∀ i, 32 ≤ i → i < 48 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_48 : ∀ i, 48 ≤ i → i < 64 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_64 : ∀ i, 64 ≤ i → i < 80 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_80 : ∀ i, 80 ≤ i → i < 96 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_96 : ∀ i, 96 ≤ i → i < 112 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_112 : ∀ i, 112 ≤ i → i < 128 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_128 : ∀ i, 128 ≤ i → i < 143 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 15 128 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 143 → Z 6 i = true := (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 (range_split z6_112 z6_128))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 32 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_32 : ∀ i, 32 ≤ i → i < 48 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_48 : ∀ i, 48 ≤ i → i < 64 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_64 : ∀ i, 64 ≤ i → i < 80 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_80 : ∀ i, 80 ≤ i → i < 96 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_96 : ∀ i, 96 ≤ i → i < 112 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_112 : ∀ i, 112 ≤ i → i < 128 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_128 : ∀ i, 128 ≤ i → i < 144 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_144 : ∀ i, 144 ≤ i → i < 160 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_160 : ∀ i, 160 ≤ i → i < 176 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_176 : ∀ i, 176 ≤ i → i < 192 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_192 : ∀ i, 192 ≤ i → i < 208 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_208 : ∀ i, 208 ≤ i → i < 224 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_224 : ∀ i, 224 ≤ i → i < 240 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_240 : ∀ i, 240 ≤ i → i < 256 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_256 : ∀ i, 256 ≤ i → i < 272 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_272 : ∀ i, 272 ≤ i → i < 288 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_288 : ∀ i, 288 ≤ i → i < 304 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_304 : ∀ i, 304 ≤ i → i < 320 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 304 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_320 : ∀ i, 320 ≤ i → i < 336 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_336 : ∀ i, 336 ≤ i → i < 352 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_352 : ∀ i, 352 ≤ i → i < 368 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 352 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_368 : ∀ i, 368 ≤ i → i < 384 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 368 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_384 : ∀ i, 384 ≤ i → i < 400 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_400 : ∀ i, 400 ≤ i → i < 416 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 400 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_416 : ∀ i, 416 ≤ i → i < 432 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 416 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_432 : ∀ i, 432 ≤ i → i < 448 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_448 : ∀ i, 448 ≤ i → i < 460 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 12 448 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 460 → Z 7 i = true := (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split (range_split z7_48 z7_64) (range_split z7_80 z7_96))) (range_split (range_split z7_112 (range_split z7_128 z7_144)) (range_split (range_split z7_160 z7_176) (range_split z7_192 z7_208)))) (range_split (range_split (range_split z7_224 (range_split z7_240 z7_256)) (range_split (range_split z7_272 z7_288) (range_split z7_304 z7_320))) (range_split (range_split (range_split z7_336 z7_352) (range_split z7_368 z7_384)) (range_split (range_split z7_400 z7_416) (range_split z7_432 z7_448)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 16 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_16 : ∀ i, 16 ≤ i → i < 32 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_32 : ∀ i, 32 ≤ i → i < 48 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_48 : ∀ i, 48 ≤ i → i < 64 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_64 : ∀ i, 64 ≤ i → i < 80 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_80 : ∀ i, 80 ≤ i → i < 96 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_96 : ∀ i, 96 ≤ i → i < 112 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_112 : ∀ i, 112 ≤ i → i < 128 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_128 : ∀ i, 128 ≤ i → i < 144 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_144 : ∀ i, 144 ≤ i → i < 160 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_160 : ∀ i, 160 ≤ i → i < 176 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_176 : ∀ i, 176 ≤ i → i < 192 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_192 : ∀ i, 192 ≤ i → i < 208 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_208 : ∀ i, 208 ≤ i → i < 224 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_224 : ∀ i, 224 ≤ i → i < 240 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_240 : ∀ i, 240 ≤ i → i < 256 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_256 : ∀ i, 256 ≤ i → i < 272 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_272 : ∀ i, 272 ≤ i → i < 288 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_288 : ∀ i, 288 ≤ i → i < 304 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_304 : ∀ i, 304 ≤ i → i < 310 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 6 304 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 310 → Z 8 i = true := (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 (range_split z8_48 z8_64))) (range_split (range_split z8_80 z8_96) (range_split z8_112 (range_split z8_128 z8_144)))) (range_split (range_split (range_split z8_160 z8_176) (range_split z8_192 (range_split z8_208 z8_224))) (range_split (range_split z8_240 z8_256) (range_split z8_272 (range_split z8_288 z8_304)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 20 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 4 16 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 20 → Z 9 i = true := (range_split z9_0 z9_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z10 : ∀ i, 0 ≤ i → i < 1 → Z 10 i = true := span_ok (by decide +kernel : span (Z 10) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 10) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
  · exact fun i hi => z7 i (Nat.zero_le i) hi
  · exact fun i hi => z8 i (Nat.zero_le i) hi
  · exact fun i hi => z9 i (Nat.zero_le i) hi
  · exact fun i hi => z10 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_127 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 6 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 10) (h : RunD dom_127 goalM s xsM) : False := by
  have hmin : 6 ≤ s := by
    have hl := run_len h; change 7 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_127 roots_127 goal_127 11 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_127 goal_127 := by
    have h0 : isConstB dom_127 goal_127 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_127

theorem low_127 : Lower dom_127 roots_127 goal_127 11 := S_127.noCircuit

def target (x : Fin 7 → Bool) : Bool := (340280582130790986338629061079937843200 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [5, 6]⟩, ⟨.and, [2, 3]⟩, ⟨.and, [1, 8]⟩, ⟨.or, [7, 9]⟩, ⟨.and, [4, 10]⟩, ⟨.and, [2, 5]⟩, ⟨.and, [1, 6]⟩, ⟨.or, [12, 13]⟩, ⟨.and, [3, 14]⟩, ⟨.and, [0, 15]⟩, ⟨.or, [11, 16]⟩], 17⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 target 11 :=
  ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

def ptN (r : Nat) : Fin 7 → Bool := fun i => r.testBit i.val

theorem row_data : ∀ r : Fin 128, dom_127.testBit r.val = true →
    roots_127.map (·.testBit r.val) = List.ofFn (ptN r.val) ∧
    goal_127.testBit r.val = target (ptN r.val) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 target t → 11 ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ roots_127, Avail mask256 roots_127 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots_127 hfan 0 roots_127 roots_127 rfl hsup0
  set out := (execN C.gates roots_127).getD C.output 0
  have hout : out &&& dom_127 = goal_127 &&& dom_127 := by
    apply Nat.eq_of_testBit_eq
    intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    cases hd : dom_127.testBit r with
    | false => simp
    | true =>
      simp only [Bool.and_true]
      have hlt : r < 128 := by
        by_contra! bad
        have z := Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : dom_127 < 2 ^ 128)
          (Nat.pow_le_pow_right (by decide : 0 < 2) bad))
        rw [hd] at z
        contradiction
      obtain ⟨raw, truth⟩ := row_data ⟨r, hlt⟩ hd
      have h1 := execN_bit C.gates roots_127 r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [raw] at h2
      have hgd : ((execN C.gates roots_127).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates roots_127)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (ptN r)).trans truth.symm)
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates roots_127).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hd63 : dom_127 &&& mask256 = dom_127 := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& dom_127 = goal_127 &&& dom_127 := by
    rw [Nat.and_assoc, Nat.and_comm mask256 dom_127, hd63, hout]
  have hncT : ¬ IsConst dom_127 goal_127 := by unfold IsConst; decide +kernel
  have hnc_m : ¬ IsConst dom_127 (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hd63]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hwsD : ∀ w ∈ ws, Avail dom_127 roots_127 w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 dom_127, hd63]⟩
  obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hd63 hd63 hnc_m hrun (show NatReach dom_127 roots_127 0 roots_127 from rfl) hwsD
  have hL := low_127 q next hq (avail_of_eq houtm hav_q)
  show 11 ≤ t
  have : C.gates.length ≤ t := hsz
  omega

end PEqualNP.Outside.V_meta_99279__k11_aux

theorem PEqualNP.Outside.V_meta_99279__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340280582130790986338629061079937843200 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340280582130790986338629061079937843200 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_99279__k11_aux.upper, PEqualNP.Outside.V_meta_99279__k11_aux.lower⟩
