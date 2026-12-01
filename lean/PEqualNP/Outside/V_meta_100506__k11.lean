import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_100506__k11_aux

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

def dom_54 : Nat := 0x55005500550055
def goal_54 : Nat := 0xffffc0c0c0c00000ffffc0c0c0c00000ffffc0c0c0c00000ffffc0c0c0c00000
def roots_54 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_62 : Nat := 0x5555555555555555
def goal_62 : Nat := 0xffffc0c0ccc00000ffffc0c0ccc00000ffffc0c0ccc00000ffffc0c0ccc00000
def roots_62 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_103 : Nat := 0xff000000ff000000ff000000ff
def goal_103 : Nat := 0xffffffffa0a0a0a0c0c0c0c000000000ffffffffa0a0a0a0c0c0c0c000000000
def roots_103 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_118 : Nat := 0x550055005500550055005500550055
def goal_118 : Nat := 0xffffffffc0c00000ffffc0c0c0c00000ffffffffc0c00000ffffc0c0c0c00000
def roots_118 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_111 : Nat := 0xffff0000ffff0000ffff0000ffff
def goal_111 : Nat := 0xffffffffffa0ffa0c0c0c0c000000000ffffffffffa0ffa0c0c0c0c000000000
def roots_111 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_119 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff
def goal_119 : Nat := 0xffffffffe0e0a0a0ffffc0c0c0c00000ffffffffe0e0a0a0ffffc0c0c0c00000
def roots_119 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xffffffffffc0ff00ffffc0c0ccc00000ffffffffffc0ff00ffffc0c0ccc00000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xffffffffffe0ffa0ffffc0c0ccc00000ffffffffffe0ffa0ffffc0c0ccc00000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_54
def pairsG : List (Nat × Nat) := [(6, 22), (6, 38), (16, 48), (18, 22), (18, 50), (20, 22), (20, 52), (32, 48), (34, 38), (34, 50), (36, 38), (36, 52)]
def r1sG : List Nat := [6, 6, 16, 18, 18, 20, 20, 32, 34, 34, 36, 36]
def r2sG : List Nat := [22, 38, 48, 22, 50, 22, 52, 48, 38, 50, 38, 52]
def mpG : Nat := 0xfff
def pool6G : List Nat := [37460807915056]
def xsM : List Nat := roots_54.map (· &&& dom_54)
def goalM : Nat := goal_54 &&& dom_54
def NN : Nat → Nat
  | 3 => 1
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xfd56c442
  | 4, 0 => 0x86e9c2f8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x500050005000508800880088008954015400000002a8000002a800040004000400040
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x883
  | 4, 0, 0 => 0x4634
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 13
  | 4 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 55 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xc6331bf8007c003
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xd6b73bfd6afd52b
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 12 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 12 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 5 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 5 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 5 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 5 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 3 0) :: stateWiresD n (ids >>> 3)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 3 0) :: stateWiresS n (ids >>> 3)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 2 0 (NN s)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_54 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_54 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)], [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)], [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_54 == dom_54) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_54 goalM u ys) : RunD dom_54 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_54 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 4) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_54 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_54 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_54 roots_54 goal_54 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_54 goal_54 := by
    have h0 : isConstB dom_54 goal_54 = false := by decide +kernel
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

end S_54

theorem low_54 : Lower dom_54 roots_54 goal_54 5 := S_54.noCircuit

namespace S_62
def pairsG : List (Nat × Nat) := [(6, 22), (6, 38), (10, 26), (14, 30), (14, 46), (16, 48), (18, 22), (18, 26), (18, 50), (20, 22), (20, 52), (24, 26), (24, 56), (28, 30), (28, 60), (32, 48), (34, 38), (34, 50), (36, 38), (36, 52), (40, 56), (42, 46), (42, 58), (44, 46), (44, 60)]
def r1sG : List Nat := [6, 6, 10, 14, 14, 16, 18, 18, 18, 20, 20, 24, 24, 28, 28, 32, 34, 34, 36, 36, 40, 42, 42, 44, 44]
def r2sG : List Nat := [22, 38, 26, 30, 46, 48, 22, 26, 50, 22, 52, 26, 56, 30, 60, 48, 38, 50, 38, 52, 56, 46, 58, 46, 60]
def mpG : Nat := 0x1ffffff
def pool6G : List Nat := [48499008083504, 46239921352742, 46300488151066, 19852045982230, 48439112380454, 37460942658096]
def xsM : List Nat := roots_62.map (· &&& dom_62)
def goalM : Nat := goal_62 &&& dom_62
def NN : Nat → Nat
  | 4 => 1
  | 5 => 7
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x5125f564
  | 5, 0 => 0xb88e7d9fa92b75249e7b792b85d3f3cd69953c53188d805d18057e22
  | 6, 0 => 0xc99170a
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaa00aa00aa00aa010101010101010102aa82aa82aa82aa84444444444444444aaaaaaaa0000000155540001555400028282828282828284440444044404440
  | 0, 1 => 0x555555550a0a0a0a0a0a0a0a44444444444444440002aaa80002aaad555555555005500
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x32104
  | 5, 0, 0 => 0x2714c53274b53271a5371495832145327465325145
  | 6, 0, 0 => 0x327145
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 20
  | 5 => 24
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 63 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf83c0e000006ff8fc3e6301dfffc000001ff8318cc3660001f
  | 0, 1 => 0x7fff39ccf2673f883ff003ffff81c
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf83c4e294896ffafdbee72bdfffea9956bffb75accb6e52adf
  | 0, 1 => 0x2acd294cd246350814a0025fffdbe
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 25 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 25 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 13 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 13 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 13 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 13 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 4 0) :: stateWiresD n (ids >>> 4)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 4 0) :: stateWiresS n (ids >>> 4)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 4 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 1
  | 5 => 4
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xcf4d908
  | 5, 0 => 0xad0b77923a2c7bed1a3d9d910c99170a
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x40100
  | 5, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_54 roots_54 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 19 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_62 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_54 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_62 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_62 goalM u ys) : RunD dom_62 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_62 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 7 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 7 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 1 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 6) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_62 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_62 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_62 roots_62 goal_62 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_62 goal_62 := by
    have h0 : isConstB dom_62 goal_62 = false := by decide +kernel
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

end S_62

theorem low_62 : Lower dom_62 roots_62 goal_62 7 := S_62.noCircuit

namespace S_103
def pairsG : List (Nat × Nat) := [(5, 69), (6, 38), (7, 39), (7, 71), (32, 96), (33, 97), (34, 38), (34, 98), (35, 39), (35, 99), (36, 38), (36, 100), (37, 39), (37, 101), (64, 96), (65, 69), (65, 97), (66, 98), (67, 71), (67, 99), (68, 69), (68, 100), (70, 71), (70, 102)]
def r1sG : List Nat := [5, 6, 7, 7, 32, 33, 34, 34, 35, 35, 36, 36, 37, 37, 64, 65, 65, 66, 67, 67, 68, 68, 70, 70]
def r2sG : List Nat := [69, 38, 39, 71, 96, 97, 38, 98, 39, 99, 38, 100, 39, 101, 96, 69, 97, 98, 71, 99, 69, 100, 71, 102]
def mpG : Nat := 0xffffff
def pool6G : List Nat := [73817724888672, 38514100363302, 73697933549637]
def xsM : List Nat := roots_103.map (· &&& dom_103)
def goalM : Nat := goal_103 &&& dom_103
def NN : Nat → Nat
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x57a150e6
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00000000000000ff00000000f0000000f0000000f0000000f0cc000000cc000000cc000000ccaa000000aa000000aa000000aaff000000ff0000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 104 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3ff0f03c0fce03ce0db32dffc000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xab7ff6f4bd4fce17ce5db32dffeab9
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 24 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 24 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 5 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 5 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 5 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 5 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 3 0) :: stateWiresD n (ids >>> 3)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 3 0) :: stateWiresS n (ids >>> 3)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 2 0 (NN s)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_103 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_103 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffffffff000000000000000000000000ffffffff00000000, 32), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_103 == dom_103) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_103 goalM u ys) : RunD dom_103 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_103 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 1 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 5) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_103 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_103 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_103 roots_103 goal_103 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_103 goal_103 := by
    have h0 : isConstB dom_103 goal_103 = false := by decide +kernel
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

end S_103

theorem low_103 : Lower dom_103 roots_103 goal_103 6 := S_103.noCircuit

theorem low_118 : Lower dom_118 roots_118 goal_118 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x550055005500550000000000000000, 32, 96)] (by decide +kernel) (by decide +kernel) low_54

theorem low_111 : Lower dom_111 roots_111 goal_111 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xff000000ff000000ff000000ff00, 64, 72)] (by decide +kernel) (by decide +kernel) low_103

namespace S_119
def pairsG : List (Nat × Nat) := [(5, 69), (6, 22), (6, 38), (7, 23), (7, 39), (7, 71), (16, 48), (17, 49), (18, 22), (18, 50), (19, 23), (19, 51), (20, 22), (20, 52), (21, 23), (21, 53), (21, 85), (32, 48), (32, 96), (33, 49), (33, 97), (34, 38), (34, 50), (34, 98), (35, 39), (35, 51), (35, 99), (36, 38), (36, 52), (36, 100), (37, 39), (37, 53), (37, 101), (64, 96), (65, 69), (65, 97), (66, 98), (67, 71), (67, 99), (68, 69), (68, 100), (70, 71), (70, 86), (70, 102), (80, 112), (81, 85), (81, 113), (82, 86), (82, 114), (83, 87), (83, 115), (84, 85), (84, 86), (84, 116)]
def r1sG : List Nat := [5, 6, 6, 7, 7, 7, 16, 17, 18, 18, 19, 19, 20, 20, 21, 21, 21, 32, 32, 33, 33, 34, 34, 34, 35, 35, 35, 36, 36, 36, 37, 37, 37, 64, 65, 65, 66, 67, 67, 68, 68, 70, 70, 70, 80, 81, 81, 82, 82, 83, 83, 84, 84, 84]
def r2sG : List Nat := [69, 22, 38, 23, 39, 71, 48, 49, 22, 50, 23, 51, 22, 52, 23, 53, 85, 48, 96, 49, 97, 38, 50, 98, 39, 51, 99, 38, 52, 100, 39, 53, 101, 96, 69, 97, 98, 71, 99, 69, 100, 71, 86, 102, 112, 85, 113, 86, 114, 87, 115, 85, 86, 116]
def mpG : Nat := 0x3fffffffffffff
def pool6G : List Nat := [40772244477488, 38839511230048, 38840565129264, 37735702665008, 38514365706278, 38839746113632]
def xsM : List Nat := roots_119.map (· &&& dom_119)
def goalM : Nat := goal_119 &&& dom_119
def NN : Nat → Nat
  | 6 => 5
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0xfee325e5eda32f297751cc36623d3b8f4c026c32
  | 7, 0 => 0x66c2c4d1
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcc00cc00cc00cc00cc00cc00cc00ccc000c000c000c000c000c000c000c0ff00ff0000000000ff00ff00000000ff000000ff000000ff000000ff0000f000f000f000f000f000f000f000f0aa00aa00aa00aa00aa00aa00aa00aa330033003300330033003300330033ff00ff00ff00ff0000000000000000
  | 0, 1 => 0xf000f000f000f000f000f000f000f00000000ff00ff0000000000ff00ffff00ff00aa00aa00ff00ff00aa00aa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 6, 0, 0 => 0x5472a064372906854370654362065432106
  | 7, 0, 0 => 0x5437206
  | _, _, _ => 0
def stateW : Nat → Nat
  | 6 => 28
  | 7 => 28
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 120 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x1e39c01f803cf800e000000003e000007fff80003ff0000001ffc0e03e07e007c0fc6606dc719ccb9e1c63fe07fc307ffffe00000000
  | 0, 1 => 0x7f07e07fe0fc0fffff80007fffc6606dffffccb9
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x5e39c13f817cf928e204920553e95656ffffaab53ff400924bffcaeabe97e487d4fce62edc719ccb9a1c63ec07e8307fffff24950021
  | 0, 1 => 0x5505a06de0ac06a9a90000554aef7bffffffeefd
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 54 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 54 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 11 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 11 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 11 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 11 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 4 0) :: stateWiresD n (ids >>> 4)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 4 0) :: stateWiresS n (ids >>> 4)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 4 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 2
  | 6 => 6
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0x3d886d2420ca0b61
  | 6, 0 => 0xe1bfe3c0d3ddc97066c2c4d164980b29467828751c990bba
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x40101
  | 6, 0 => 0x800000000200008000080001
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_54 roots_54 5 s ws hint
  | 1 => checkCutEntry dom_118 roots_118 6 s ws hint
  | 2 => checkCutEntry dom_103 roots_103 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 19 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_119 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_54 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_118 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_103 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_119 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_119 goalM u ys) : RunD dom_119 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_119 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
private theorem z5 : ∀ i, 0 ≤ i → i < 0 → Z 5 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 5 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 5 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7 : ∀ i, 0 ≤ i → i < 1 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 7) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
  · exact fun i hi => z7 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_119 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_119 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_119 roots_119 goal_119 8 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_119 goal_119 := by
    have h0 : isConstB dom_119 goal_119 = false := by decide +kernel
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

end S_119

theorem low_119 : Lower dom_119 roots_119 goal_119 8 := S_119.noCircuit

namespace S_126
def pairsG : List (Nat × Nat) := [(6, 22), (6, 38), (8, 72), (10, 26), (10, 74), (12, 76), (14, 30), (14, 46), (14, 78), (16, 48), (18, 22), (18, 26), (18, 50), (20, 22), (20, 52), (24, 26), (24, 56), (24, 88), (28, 30), (28, 60), (28, 92), (32, 48), (32, 96), (34, 38), (34, 50), (34, 98), (36, 38), (36, 52), (36, 100), (40, 56), (40, 104), (42, 46), (42, 58), (42, 106), (44, 46), (44, 60), (44, 108), (64, 72), (64, 96), (66, 74), (66, 98), (68, 76), (68, 100), (70, 78), (70, 86), (70, 102), (80, 88), (80, 112), (82, 86), (82, 90), (82, 114), (84, 86), (84, 92), (84, 116)]
def r1sG : List Nat := [6, 6, 8, 10, 10, 12, 14, 14, 14, 16, 18, 18, 18, 20, 20, 24, 24, 24, 28, 28, 28, 32, 32, 34, 34, 34, 36, 36, 36, 40, 40, 42, 42, 42, 44, 44, 44, 64, 64, 66, 66, 68, 68, 70, 70, 70, 80, 80, 82, 82, 82, 84, 84, 84]
def r2sG : List Nat := [22, 38, 72, 26, 74, 76, 30, 46, 78, 48, 22, 26, 50, 22, 52, 26, 56, 88, 30, 60, 92, 48, 96, 38, 50, 98, 38, 52, 100, 56, 104, 46, 58, 106, 46, 60, 108, 72, 96, 74, 98, 76, 100, 78, 86, 102, 88, 112, 86, 90, 114, 86, 92, 116]
def mpG : Nat := 0x3fffffffffffff
def pool6G : List Nat := [77146439960672, 90281623308314, 90461308334102, 44083781703216, 90340816597088, 46240995094566, 48439112380454, 37735820565040]
def xsM : List Nat := roots_126.map (· &&& dom_126)
def goalM : Nat := goal_126 &&& dom_126
def NN : Nat → Nat
  | 4 => 1
  | 5 => 5
  | 6 => 50
  | 7 => 27
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x7d51e301
  | 5, 0 => 0xf8ec840df5f141639db80f1b7850d9234b01d97c
  | 6, 0 => 0xffb1a091f0f03785e81100f4e1b66decda632fedd53f521ed201c71ccfae9372cbfa0de6c3a137dec281967fb9965a73b8444e32b6213bcdb0b08befaffe837badb1ba19a419e3219db399e08f3913ab8c63d7168bcd310f8870eb768329b9df8163fbd67829dace779e058774da41bc718be26f6de5a70566e4770a5de9309559c88df75204903b4704b4fb45d0e994427ffe9d3e29456d365b98903632302c3238b51c2cc3c1982c0bc92f2b5bbd5028dd5a3c21c3e65816576d7d1361871f0f9e98f903b9f89f
  | 7, 0 => 0xffa47019fb022fceef1d8f74dd5a9d66d37497c9ce630649caad8994c9dcc0d1be7047f69ea5623e9629d1cc91edaff88ed503768a8e202877c76deb743552236cc792ab635d6ed160b05f565f44859745cf79b544996c48407e18383b20f4e12ebb9d35297cd64f183a16db
  | 8, 0 => 0x14e06d24
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaaaaaa00000000aaaaaaaa0000000154015401540154015401540154015402aaaaaaaaaaaaaaaa22200002222000055555555550055005555555555005500aaaaaaaa88880000aaaaaaaa8888000155540001555400015554000155540002020202020202020202020202020202055555555555555550000000000000000
  | 0, 1 => 0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0b5555414141414141555541414141414002a802a802a802a802a802a802a802a80005555000055550000555500005555aaaa000088880000aaaa00008888000141414141414141414141414141414142222222222222222222222222222222244440000444400004444000044440000
  | 0, 2 => 0x88888080888880808888808088888081555511111111111155551111111111128a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8d050404050504040505040405050404000000000aaaaaaaa00000000aaaaaaab110111011101110111011101110111008888888888888888888888888888888c4444444444400004444444444440000
  | 0, 3 => 0xa0a0a0a000000000a0a0a0a000000001555541415555414155554141555541428280000282800002828000028280000555555554444444455555555444444448888888800000000888888880000000010101010101010101010101010101012828282828280000282828282828000055554444555544445555444455554444
  | 0, 4 => 0xa080a080a080a080a080a080a080a08155555555555400015555555555540002aaa8000000000002aaa8000000000005555555555555555555500000000000000000000aa00aa0000000000aa00aa0155555401540154015555540154015402828282820202020282828282020202055555555505050505555555550505050
  | 0, 5 => 0xaaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa155555401555554015555540155555402aa22aa22aa22aa22aa22aa22aa22aa215151515151515151515151515151515aaa0aaa0aa00aa00aaa0aaa0aa00aa0000000000015401540000000001540156aa22aa22a802a802aa22aa22a802a8054545454545454545454545454545454
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x40c20405
  | 5, 0, 0 => 0x72c6040510308a240610708804060c708604060070861415
  | 6, 0, 0 => 0x41ca24c01801c2188040600708629701801d6086280600218a45301801c21954406007086509018008624f4c06007086292018010708a440600708629001801070893c0610708a24801c01ce086240600708904d01801c62413006
  | 6, 0, 1 => 0x22894e301801e208a240600218905301801c21a1240600708644f018080219f24060041c224101801de19d2406007086549018070218a6c060072c628901801c21896806007086649018008a24d4c06007606288018018a24c4c06
  | 6, 0, 2 => 0x708605101801c2aca240600708a26a01801ca24d30060070a928901801022894c06007086a0101801c218a245601c1c218101801c229134060070869c901809a518a24060070a418a25801c224f340600718a44c01801c624f3006
  | 6, 0, 3 => 0x708626c01831c218a2407
  | 7, 0, 0 => 0x1c294628901c760218a24071c218a7c901c00862894c061c2bc628901c010708a24061ee08628901c708628944071c218a24101c778218a24071c21a828901c7086289300770708628901c70862896c0700708624101870ad18a2407
  | 7, 0, 1 => 0x70862893c0700708a24d01801c6289300698708628901c01c218a44061c218a74901c70862894c0700708624f0187086289200710708628901e01c218a2407
  | 8, 0, 0 => 0x1c218a2406
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 34
  | 5 => 40
  | 6 => 46
  | 7 => 46
  | 8 => 40
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 127 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x7fff8000000001fe01f81fcffff80000070000001fffff81fc1c007fff807003fc000001ffe0000e0000000070ffffe000000000
  | 0, 1 => 0x1f078f8f8e787383e1c1c1c61e3ffff807f81f80c03fffffe001ff1c00000000700383e1c1c1c61e31ce60e0e00776c7000000001c00
  | 0, 2 => 0x1ce0000000770c7398383801ddbe3f9f1f1ff8f9f83800001c61c3ffff80007ffffc03803800001dbe319f1f1ff88907000383801c00
  | 0, 3 => 0x7070000003ffe1c1c1fffe3e00000007180007399fffe01ddb00000e0e0000007018383801c18e0007070718003ff983839fffdb
  | 0, 4 => 0xe0700070078ffc01ffffffe0000000000000003fffe000000000000000007e07f00001fe01f81fc00e0707000070f83e1ffffc61e3
  | 0, 5 => 0xe0f87ff07f87fffc01fe01ffffc1ce67f8e7e77fffc7fffffffe3c00007ff07e07f3fffe000007e0300007f8e7e07f3f3f9f9f9c7dfb
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x92957fffa54a0924abfe01f89fcffffcd4d5af5f76efffffffdbfebed57fffb7fb2ffd009293ffe4924e0121210970fffff252520134
  | 0, 1 => 0x1b078d8d8e6873dbe1dbdbd77e3b6d5007f81d80c02ff6d6c001b6be4024a4b7f92793e1c9c9c65e33ce61e1e12f76cf10010104bc49
  | 0, 2 => 0x3ce0161612f72efb98fafadffdbe7f9f3f3fd9f9f9380c8c9c65c36d6a80005ab5f4b38878484addbc319e1e1ed0890f31078784bccb
  | 0, 3 => 0x8090727221020bffe1dbdbfffebe4402020719106fbddfffedffdb10841e1e0042086018303009818e4d0727271930fff98fafbfffdb
  | 0, 4 => 0x64e8721270978fff55ffffffecb920024a4a54803ffffb7b7b5334492a80005a25f36cabfe93fdbfca4f0727231970fdbf5ffffd77e3
  | 0, 5 => 0xedfafff27fb7fffdabfe93ffffd7deeff9e7ef7ff6c7fb7b7bda3cc9bafff27f27f8910000000240159aeff9e7e67fbf3f9f9f9cfdfb
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 54 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 54 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 48 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 48 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 48 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 48 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 6 0) :: stateWiresD n (ids >>> 6)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 6 0) :: stateWiresS n (ids >>> 6)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 7 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 6 => 19
  | 7 => 18
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xfdfd1678faa842a3ae5a0ed7abe7c392a0e7e852988d61157b5b2cdd721a0e6b5d9d2bf655be0dc4556cd20e528f682a3acc991939e4b9012f228575233de51b1f376cbd14e06d240794ed70
  | 7, 0 => 0xce5d6c26c4b9451aafb03a38a95904f9a6db65159f0900429eb586be7d9312506b3ea21163fab46e4900c2cb34e3af232faee1db2cdfff612788069917d70c3014e06d24112cbf77
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0x18400000000000109080424400802020000100000900400802000000184880000006122000a100070800000040000002100
  | 7, 0 => 0x40000200000000000000000000000000000000000000000000001000008000000000000001
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_62 roots_62 7 s ws hint
  | 1 => checkCutEntry dom_118 roots_118 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 21 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_126 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_62 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_118 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_126 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_126 goalM u ys) : RunD dom_126 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_126 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 5 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 5 0 = true)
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
private theorem z6_48 : ∀ i, 48 ≤ i → i < 50 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 2 48 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 50 → Z 6 i = true := (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 27 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 11 16 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 27 → Z 7 i = true := (range_split z7_0 z7_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8 : ∀ i, 0 ≤ i → i < 1 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 8) : ∀ i < NN s, Z s i = true := by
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
def RootG (s : Nat) : Bool :=
  scr dom_126 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_126 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_126 roots_126 goal_126 9 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_126 goal_126 := by
    have h0 : isConstB dom_126 goal_126 = false := by decide +kernel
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

end S_126

theorem low_126 : Lower dom_126 roots_126 goal_126 9 := S_126.noCircuit

namespace S_127
def pairsG : List (Nat × Nat) := [(5, 69), (6, 22), (6, 38), (7, 23), (7, 39), (7, 71), (8, 72), (9, 73), (10, 26), (10, 74), (11, 27), (11, 75), (12, 76), (13, 77), (14, 30), (14, 46), (14, 78), (15, 31), (15, 47), (15, 79), (16, 48), (17, 49), (18, 22), (18, 26), (18, 50), (19, 23), (19, 27), (19, 51), (20, 22), (20, 52), (21, 23), (21, 53), (21, 85), (24, 26), (24, 56), (24, 88), (25, 27), (25, 57), (25, 89), (28, 30), (28, 60), (28, 92), (29, 31), (29, 61), (29, 93), (32, 48), (32, 96), (33, 49), (33, 97), (34, 38), (34, 50), (34, 98), (35, 39), (35, 51), (35, 99), (36, 38), (36, 52), (36, 100), (37, 39), (37, 53), (37, 101), (40, 56), (40, 104), (41, 57), (41, 105), (42, 46), (42, 58), (42, 106), (43, 47), (43, 59), (43, 107), (44, 46), (44, 60), (44, 108), (45, 47), (45, 61), (45, 109), (64, 72), (64, 96), (65, 69), (65, 73), (65, 97), (66, 74), (66, 98), (67, 71), (67, 75), (67, 99), (68, 69), (68, 76), (68, 100), (70, 71), (70, 78), (70, 86), (70, 102), (80, 88), (80, 112), (81, 85), (81, 89), (81, 113), (82, 86), (82, 90), (82, 114), (83, 87), (83, 91), (83, 115), (84, 85), (84, 86), (84, 92), (84, 116)]
def r1sG : List Nat := [5, 6, 6, 7, 7, 7, 8, 9, 10, 10, 11, 11, 12, 13, 14, 14, 14, 15, 15, 15, 16, 17, 18, 18, 18, 19, 19, 19, 20, 20, 21, 21, 21, 24, 24, 24, 25, 25, 25, 28, 28, 28, 29, 29, 29, 32, 32, 33, 33, 34, 34, 34, 35, 35, 35, 36, 36, 36, 37, 37, 37, 40, 40, 41, 41, 42, 42, 42, 43, 43, 43, 44, 44, 44, 45, 45, 45, 64, 64, 65, 65, 65, 66, 66, 67, 67, 67, 68, 68, 68, 70, 70, 70, 70, 80, 80, 81, 81, 81, 82, 82, 82, 83, 83, 83, 84, 84, 84, 84]
def r2sG : List Nat := [69, 22, 38, 23, 39, 71, 72, 73, 26, 74, 27, 75, 76, 77, 30, 46, 78, 31, 47, 79, 48, 49, 22, 26, 50, 23, 27, 51, 22, 52, 23, 53, 85, 26, 56, 88, 27, 57, 89, 30, 60, 92, 31, 61, 93, 48, 96, 49, 97, 38, 50, 98, 39, 51, 99, 38, 52, 100, 39, 53, 101, 56, 104, 57, 105, 46, 58, 106, 47, 59, 107, 46, 60, 108, 47, 61, 109, 72, 96, 69, 73, 97, 74, 98, 71, 75, 99, 69, 76, 100, 71, 78, 86, 102, 88, 112, 85, 89, 113, 86, 90, 114, 87, 91, 115, 85, 86, 92, 116]
def mpG : Nat := 0x1fffffffffffffffffffffffffff
def pool6G : List Nat := [49602831455792, 27845687252506, 91324613544005, 91445324570672, 77146456802656, 47404311523354, 77151891501094, 91444639773792, 49542935752742, 8053788121622, 90281623308314, 38839643949152, 92660381921302, 89253971895904, 91325065480218, 91444639969376, 47344818466854, 90461325171222, 91385195022362, 91385195022384, 21016689920026, 47404730959920, 46300001670960, 38564766030384, 90340596324144, 37735836883504]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 5 => 1
  | 6 => 59
  | 7 => 540
  | 8 => 460
  | 9 => 34
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x3b706b95
  | 6, 0 => 0xfbef67c5e85bed48e10368b7df6a06c3df5e20aedcc83c62d13bb807c7fd6196c405e489c2dc8df0c0b3d191b9937678b5821649b28a6410adf4fb33accf45bbac60ebdaab402089aa69c2c9a8301ef99ae91edd90bbc61a907e80cf8cf978fa8cdb9e198c8ecc9286d3ae3d7e5e775a789afcba76133a036dbab4bb6bba07705e29367e5d9b8e245c8fd48a5415ea405034dadd4f4e50ca4a219f0045466ca244908eb43f77e2873dde80933b2185ae39bcc432386e5ce637b7135133f78ecc2e1a52c22ddc194e2cabe1402b6f263f23a568231fd2b7cd182ff2730b90b3320863b3ff05b20abc045e2f75
  | 7, 0 => 0x2457c97323daaaca23492c2e2304fb0d22ee679722bed4601fb56d7a1fa8382e1f83d1e61ef00a5a1ed10b7d1d74b63d1c98c68b1c5e9a9f1bf5e10419a37236199fb99719610288195e111b1939f47c1931313f16d368d116aed34e161db57d143cdd421403dfce13f7d32513dda92213093ac912a578e8128ee42e1247350612373fbc119c0c821090d493107ee14510042c160f1eed950e9ae28d0e150fb00e02eb100b54e87e0b4507a70ac3c2f00a5b0a540a4c40080a35e04f09e815d909cf7e1109b6b717098f4acd089a90f107f0224907950f8f064b34ed057d9fd9045e2f750453a71603037fac0279389401e3fbdb0184448501520e1401041983
  | 7, 1 => 0x45553f8844ef18ca43eda43a43c02be1436df6ca432281ad428bfec1421a610e40cb0ceb3ff1c1783f8ec7693f0028873ec585cf3e4a5b243e09836d3d6763583cedf6a93ce3d1683c74cccf3c1464d73ad32eb03acbca7e39f0f12a38802866341521d83394978f32f95b23328d461d328181fc30e893b330e2f8b830166e862ff0b5442fb9dcdc2fa0901b2f9746aa2f3b37e52ea2529b2e5488252e491c762d3c4e342d2775cf2ce5ecbd2cc663a72c6000622c0181db2bf73dc12bebff812be8b1b12b4a4e4f2a6230c02a23f4e029c92c4f28e7344628a985ec289969d0287f38ec287b3a16276fbca3264663862597040025771f2b24fedb7124a7126b
  | 7, 2 => 0x68bb24ff68619d0b67f50e076770f1946732415f66fc8cd36566451d64aa09fe642cf16c63e67dd561d3d5a460fe66ef606721895fa1511e5f5e1f115e3f459e5d8b50955d7698795c75ba9f5c35d7a05a9269665a30249f5a03fad359b6305d596fcb625961a9555923a626585a78fd584432125760a7835638337355e5f96d556ef3b35517ad0b54c5c3a154bfd6c354bedd2253ba1c825392541d537ca56d5374d844530bb9fb52ab4345522f72ed502950cc50196fce4ff89ab04e50438c4daf738d4d6c88044ce7ac624cafc42b4c1affd44c0247bc4baf72cc4b02bea24a50ca29494dc8ea491384b7484b38dc48471d16472c79c2472b46ac46168c2a
  | 7, 3 => 0x884a06e7883da61f881f9cfd880948ff875bae16870e920186a4b7d684a2c00d845e76be8403a9ca83ed5757828287ca81bda5fe8110468180b06233809ab383804ce90d8029c8117fdbfd9b7f708b5d7ea358697e1cc0b37e0f91737dd54d407d475ee27d16a8c67cc6eb497c674eb07c35fc257c0287a979f6d08479bc33b47902e98c78804a3378756459783dceec78273e62758e3b43754e146e74ce077f73a8c54e7318b35072b15712721be5d971a4de5871483d0f70bbaed67093c980708c04e06e93a4626df680d76d3284296cf638bd6cb60a406c5f0b096c30ddd46b5f241d6b5c883c6b0090816ab67ff26a0c04bf69be3a4969745b9668fadfa0
  | 7, 4 => 0xa5df2d46a454e127a4350b25a3e62296a33e5c86a30fcab5a2c9a55ca2a3d085a28f9fb3a1d5c72da1d49452a1bba7cca1237ddaa06ef9f59ffe549f9ff356169feecef39f56dc099ecfa8da9ecbd6f69e0341399d6834e89d577f529d16fe069cda10aa9c1426b59b2e98569a8dcbac9a552cae9a3f7dfe999572f699890587997355f5984822e496e834c796bb73419687310e957fab219555839594f64d1293da54a1938998f792deda6191e919b99162ab099113a2ba90faa9729063591e901edd428fb24bf88f6d02cd8f20acde8e8f31768d852f9f8d289ce68ce1a0a78cd964bb8aa9e6148a89fb078a2888ea89c688a089bec81f895177728850a225
  | 7, 5 => 0xbdd298e1bd816734bd339cbebcf52ed7bcb8b0f6bcb49530bc346a2ebbe8989fbbc864ccbb144307baea46d7bae09674ba0d184db94cd0e8b8d0c4b4b87874a3b875425cb846c6edb8177a8cb7a1f54db78ff9c7b69bac16b6223002b5e996d6b5d52153b5b8f130b5663557b55bb435b5333062b487db9fb3e83fc9b374fb76b32dd002b30c7f63b2bd564eb20a6775b12eba5eb121f52cb01a02feafa095e0af6996b5af24759caedbb414ae8de99eacc4bd5cacbd1471aba21d90ab92c3c0ab739c09aa9420a4aa908ed3aa3945d7a9f54c86a9de97f6a9be5ca7a92095bfa8d2cb49a8701c16a84c7657a75597eda729fa1aa71f4004a6eefa16a66ecf14
  | 7, 6 => 0xd8c02ba6d7eff94dd729c89ad72631afd71006a7d61f5ae6d600ba5dd5d00441d486754ad40d082cd39f0defd323cbd4d2830f6cd275bea4d25b286bd240b5b8d1a91410d108534dd082c6b3d02833bacff07d63cfe00e55cfcce651cfc1de9bcf1008b0cf007eb0ce143b7dcd8d080bcd679067cd3f3d95cd210ddbcbedf5bbcbaf31f0cb9fec7acb761153cb37e1d1cb214f4fcad384d9ca468591ca0578e5c9e741a6c952a32ec94ce630c945605bc8807e8fc7943b5cc764a825c7183897c6e5d93ac61e73d1c56630fac5186684c47e3942c3a53f24c3246cf4c2c5603ac1ae50e5c1609695c11c134cc1046e64c0a7a70dbf83f7c1bf57f4fcbf40bc43
  | 7, 7 => 0xf494a606f46c81f8f3cdfd05f264f621f2554752f24d3e18f2426102f19ff405f0fd0ca1f05a6807f024e4b7eefdf988ee232b98edb5ee6dedb1d2a7ed8889f2eccceb03eca9b022ec3e3a6cebf9a96feb693e5bead742c7eab87239e9d6bf0ce9d2a346e988f496e984d8d0e735ee4ce731d286e6c96669e6c05901e69994e8e63e8b1ae63288d7e5abbc3ae592816be4ae07dde4603d67e3fe676ce3d9d697e3aa4360e2d72b5fe23cc773e062fcdbe02ea024dfc005fcdf2502f8df0f2d53dedfcd84de9e41e1de6297f7de532693de50faa1dd4a099fdd3d3700dd17d239dc83ecd8dc48edbadafe5c63da8f5cb3d969bdaed9540efed8fdc39bd8e3238c
  | 7, 8 => 0xffa11d82ff3a2508fe52d258fdc0814afd004cc2fc67ec09fc5978d2fbc92630fb48fb2efa88a085fa6d2ca9fa3c768df9b23920f9b12052f93cf710f8b26794f870220ef7fd7f57f7502fe2f6819ca5f5e99d22f5aa601df5636062f55cc17ef53ae9b1f4f61812f4e6690cf4cd8230
  | 8, 0 => 0x209f67771f1de2f31e4a28f41dedaf2f1d29cf891cf51ab41ca7503e1c92f1f71c726da01c21cf931b5837d81b23c1681ac0a6871a80a4a91a69146e1a5449f41a1f675619056fde1795e8971783eafc15ecdf7b1526407d14e4c63814d87607145fd9fd144d75e4143b447a13741cbf12afea60128c14af12856fbd12034bf411f56dd810cf47f7105fae6e100f19a0100673930fccaf800fa664460e0815b50dadfa5a0c5d09e50c0d30c80b0609310a4c4008098434f4091c8009089092cb0833f08107a8ecb8072f7f9a05dedabf04f6099304d926380449746d039fa6b5030285c302c61e3b0207384501203cb500af7f79006724390061b50300274461
  | 8, 1 => 0x4201285241a5e610416b83fa4129e34b41270551411db98440fbaa5140bb7374404bf1993fa2db913ecab33a3e95daab3dcd74d43d5b38783d4653de3cecc7523c47a3c83b20111c3a5d6d8d394fb8b438bf9366379bce513758d8c13665029135d682b234f2412834a6bbf3348ca9593415ef493271372f316461b03158e5f730f8a76830e2f8b830720d462eeb9d9e2ecb0af82e5ad0f42d85324f2d5eedfb2d4e2c012d3767d92d137bb42c54b4db2b1fd4852ae4618f2a9d954d2a134ad929cf964b2946da272877513827b71d7426516308264ef7d72617efd525eb3ab625050bbd24582c84237cdf752337f35b22a83ace22643afd20e76f1520d44a15
  | 8, 2 => 0x60de9ed75fe8db155f42f66a5f23f9495f09e6af5e76f40d5e46c38d5e2929975e10b92b5df314645cf92bd15cd9d4965c09abb45bd6234d5bc117205bbbe13e5b5f44915b104e755abc8ed05a3189ca59e3bf545968daf4595bcad859241ad358afec955790b90a5627727b5531749d53580fea52f4ce4052d7e4e852c743405288adbf5193eedc4fd860234f47666b4ef8d9b44d2c78994d1f0d0a4c976bcf4c5c6bea4b7de2204b68370a4b1a6c944a3e124249d14abc493fdda948f2133348c7664a48c49ed0479eb2bf4750e8494747e7a84729fcca4719203d469f0ce945c7f056454ab35b451304ac44fde1ff44a1f91243ce3f71431145a44210a9cf
  | 8, 3 => 0x805cdfa18028538a800a23d07f4e6f717eb1fcf27e64327c7e439ce07e29734e7dd54d407dbe67387d7af2fe7c35fc257c112c327bf5a68f7b6994847b4f81ea7b34b1e67adff66a7a7d51517a4dbe1a7a4a86af796de2c778bbf1df77a9b5ef7761408c7718055976f5200b75ae762f757c98e97579939174b531aa73ed845973c806ee739aba4d72f0848b723112c2709f29e0702538916ffb47d66fe334a96f9042026ddf9bf86dd35ccc6dc9ac696ccba2d86c6fb5386b6945db6aad1ab569f7689d686b79bd65c297b665a3f96a65386bc5650d0185648b31c7640b0b2162e4a8246256236e6252acaa61c4ca0961aab76f619d587e6176ff9361437d3a
  | 8, 4 => 0xa22ad984a1f93924a1227608a0580e3aa01ea3699fdffdca9f665d639ed6f20d9ea809f79e80c2f39e6b37349d88b8ae9d7dd3be9d5b548d9d4346a79cf57c319c8471599c2db8489c0fc3bf9af4a6149ac5a49b9aa275e79a24df759a1f04419a1ae87b99f3538199e605dd999d40fd988a940b971b78fa971576b396c7ac3d95a5e4029570bdbb94f64d129474a5f3943c37c093ef512a93ed392e92e0a5cc925f47ca924c0e44903fd50c9016997d8fd5b8278f2793da8e158a828dd25d7f8d7050208ca08ee28c5352438bf9ac1f8bd5dd3d8a2c30a9890870db869920c38679d8ee863e8dca84554d618379858d82912c53815e91d780f8674380761e00
  | 8, 5 => 0xd0a04b2ccf7e006acf2a06eacee4c0d7cdfdc547cd1d64afccb1442ecb9ed109cb510693caea6e3dcaa8a944c95ae30ec954b4f9c8fe0049c88e04d1c7b2b977c78ef939c665ab70c4c3a943c4852277c3c94e1ec28f7a3bc28895cfc23db30dc1c7c6d9c01f313fbffa6377be9151c1bceb6dddba7e2584ba6412eab8a6039ab87c35b6b873dd03b7f3667ab7304f88b6e81122b6ad522db63c66bbb3a73663b2eae545b270e6dfb1835a13b0ba412eafe962b7ae97cbcaae13f666ad59fbe6ac857047ab5143c1aaf8f363aaab0016aa2928b5a9dcb0daa8836763a7b45779a787170ba7451c10a6132c8fa53e5d47a4219285a390573ea2dc573ea249709b
  | 8, 6 => 0xf9cf5244f9a74440f8213c27f7e6fda7f79aa205f7705476f72e8184f5fca222f5d284e5f589f083f4d26aa8f3481209f2d80fa1f1551f9cefd70c9eefced22eefa22a00ef8f5aa1ef56e089ef463ff4ee4e9137ed407379ec7d476eeb9a0147eb693e5be945017fe87f2d23e8083267e6c9add1e6351d4ae60659a2e591dc4ae5439b84e4ee52bee4326305df333469deea97d0ded08536dd2d8388dd2676c2db9cc1d4db929384db1011a3da67937eda117184d980a4dad92f797bd76b586dd7575791d744e4e4d6324223d5a17579d57b2f68d56e1b5dd553ab03d513ef94d46d5c29d4289873d3917163d3803890d303e22ad300a4b9d2cc32a8d18f0176
  | 8, 7 => 0xff1600c5fe9888c1fe1aa226fdcbb131fcfd74c7fc53be82fc481500fbfa4a8afbd7cab9fbb7c077fa3b72c5f9eda84f
  | 9, 0 => 0xfbb07c3ff98822def7e6f7f4f4ea3e47f1b3c92fddcd7784d54d50f2cd3d5fe9cd087d4bc56e85b2c2f82f95b777c4cfb398956eb34acaf8b0f7c4aeac905a35aa83b7faaa179779867a875885e9baae7be7163e4d8b8bdc475dbbe84328eb0136c21e2330be63352efa42272a92cbe4227957f7120d0f3e11f2fca40ebf39420c51f0e90a79ceff
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xfff0fff0ffa0ffa0fff0fff0ffa0ffa0ccccccccccccccccccccccccccccccccffffffffffffffff0000000000000000ffffffffff00ff00ffffffffff00ff00ffffffffffffffffffff000000000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0cccccccccccc0000cccccccccccc0000aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
  | 0, 1 => 0xfffffffffff0fff0fffffffffff0fff0f0f0f0f0f0a0f0a0f0f0f0f0f0a0f0a033333333cccccccc33333333ccccccccffffffff00000000ffffcccc00000000ff00ff00ff00ff00ff00ff00ff00ff00cccc0000cccc0000cccc0000cccc0000ffffffff00000000ffffffff00000000ffff0000ffff0000ffff0000ffff0000
  | 0, 2 => 0xeeeeaaaaeeeeaaaaeeeeaaaaeeeeaaaaffffffffffffffffccccccccccccccccf0f0f0f0e0e0a0a0f0f0f0f0e0e0a0a0ffffffffffffffffffffffff00000000ffffffffff00ff00ffff0000ff000000ffffffff00000000ffff000000000000fca8fca8fca8fca8fca8fca8fca8fca8c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0
  | 0, 3 => 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ff0f0f0f00f0f0f0ff0f0f0f00000000000ff00ff0000000000ff00ffffe0ffa0ffe0ffa0ffe0ffa0ffe0ffa033333333333333333333333333333333ffffffffffaaffaa0000000000000000ffffffffffffffffcccccccccccc0000ffffffffffffffffffff0000ffff0000
  | 0, 4 => 0xccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0f0f0f0f00f0f0f0ff0f0f0f00f0f0f0fe0e0e0e0e0e0a0a0e0e0e0e0e0e0a0a0ffffffffffa0ffa0ffffffffffa0ffa0fff0fff0fff0fff0fff0fff0fff0fff0f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a00000ffff0000ffff0000ffff0000ffffffffffffffff0000ffffffffffff0000
  | 0, 5 => 0xffff000000000000ffff000000000000cccc3333cccc3333cccc3333cccc3333ffff0000cccc0000ffff0000cccc0000cccccccc00000000cccccccc000000000000000000000000fffffffffffffffff0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a000000000ffffffff00000000ffffffffffffcccc00000000ffffcccc00000000
  | 0, 6 => 0xffe0ffe0ffa0ffa0ffe0ffe0ffa0ffa0fff0ffa0ffa0ffa0fff0ffa0ffa0ffa0ffffffff00000000cccccccc00000000000f000f000f000f000f000f000f000ff0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c03c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3cf0f00f0ff0f00f0ff0f00f0ff0f00f0fffff00000000ffffffff00000000ffff
  | 0, 7 => 0xeeeeeeeeaaaaaaaaeeeeeeeeaaaaaaaaffffffffcccc0000ffffffffcccc0000ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0cccccccc33333333cccccccc33333333ffaaffaaffaaffaaffaaffaaffaaffaaccccc0c0ccccc0c0ccccc0c0ccccc0c0000f000f005f005f000f000f005f005fc3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3
  | 0, 8 => 0xfffffafaaaaaaaaafffffafaaaaaaaaac0c0c0c0f0f0f0f0c0c0c0c0f0f0f0f0afafafafafafafafafafafafafafafafcfcfcfcfcccccccccfcfcfcfccccccccff00ff00ff00ff00cc00cc00cc00cc00ffccffcc00000000ffccffcc00000000ffffffffaaaaaaaaffffffffaaaaaaaaffffffffccccccccffffffffcccccccc
  | 0, 9 => 0xffff0000cccc0000ffff0000cccc1111555511115555111155551111555500000000555555550000000055555555ffffffffffffff00ffffffffffffff00ffff0000ff000000ffff0000ff000000ffffc0c0ffff0000ffffc0c0ffff000033333333333300003333333333330000aaaaaaaaafafafafaaaaaaaaafafafaf
  | 0, 10 => 0xfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfc00550055005500550055005500550055fffff0f0fffff0f0fffff0f0fffff0f0f0f00000f0f00000f0f00000f0f00000ff0fff0fff00ff00ff0fff0fff00ff00eeeeeeeeeeaaeeaaeeeeeeeeeeaaeeaaffffaaaaaaaaaaaaffffaaaaaaaaaaaa00ff00ff00ff00ff00ff00ff00ff00ff
  | 0, 11 => 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f00000fff0fff0ff00ff00fff0fff0ff00ff00fafafafaaaaaaaaafafafafaaaaaaaaafcfcf0f0fcfcf0f0fcfcf0f0fcfcf0f0cc00cc00ff00ff00cc00cc00ff00ff00fffff0f0f0f0f0f0fffff0f0f0f0f0f0fffff0f000000000fffff0f000000000ffffffffffaaffaaffffffffffaaffaa
  | 0, 12 => 0xfcfcfcfca8a8a8a8fcfcfcfca8a8a8a8f0f0f0f0f0f0a0a0f0f0f0f0f0f0a0a0fffffffff0f0f0f0fffffffff0f0f0f0f0f0f0f000000000f0f0f0f000000000cfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcf0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c00000000ff00ff0000000000ff00ff000f0f0f0f0f0f0f0f3f3f3f3f3f3f3f3f
  | 0, 13 => 0xcccccccccccccccccccc0000cccc000033333030333330303333303033333030c0c0c0c0ccccccccc0c0c0c0ccccccccf0f0f0f0f000f000f0f0f0f0f000f000cccccccccccc8888cccccccccccc8888afafaaaaafafaaaaafafaaaaafafaaaaf3f3f3f3f0f0f0f0f3f3f3f3f0f0f0f0ffff0000ffcc0000ffff0000ffcc0000
  | 0, 14 => 0xffafffafffafffafffafffafffafffafccccccc0ccccccc0ccccccc0ccccccc0e0e0e0e0a0a0a0a0e0e0e0e0a0a0a0a0f000f000ff00ff00f000f000ff00ff00ffff333333333333ffff333333333333ffffffffffffffffcccc0000cccc0000ccccccccccccccccccc0ccc0ccc0ccc005050505555555550505050555555555
  | 0, 15 => 0xffccffccff00ff00ffccffccff00ff00fffcfffcff00ff00fffcfffcff00ff00e0e0a0a0e0e0a0a0e0e0a0a0e0e0a0a003030303030303030303030303030303f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f330303030303030303030303030303030ffeeffeeffaaffaaffeeffeeffaaffaaffffccccccccccccffffcccccccccccc
  | 1, 0 => 0xffffccccffffccccffffccccffffcccccccccfcfcccccfcfcccccfcfcccccfcfffff0000ffffffffffff0000ffffffff00000000ffff000000000000ffff0000ccccccccccccc0c0ccccccccccccc0c0ff000000ff00ff00ff000000ff00ff00ffffffffaaaaaaaaf0f0f0f0a0a0a0a0fffafffaffaaffaafffafffaffaaffaa
  | 1, 1 => 0xff00ff00ff00ff00ff000000ff000000ffffff00ff00ff00ffffff00ff00ff00ffffffffaaaaaaaafafafafaaaaaaaaa00003333000033330000333300003333ffccffccffccffccffccffccffccffccf0f0f0f0e0e0e0e0f0f0f0f0e0e0e0e0ffffffffffccffccffffffffffccffcccccccccccc00cc00cccccccccc00cc00
  | 1, 2 => 0xffeeffeeaaaaaaaaffeeffeeaaaaaaaa333333333333ffff333333333333ffff00000000000000003333ffff3333ffffffffffffff00ff00ffffff00ff00ff00aaaaafafaaaaafafaaaaafafaaaaafafccc8ccc8ccc8ccc8ccc8ccc8ccc8ccc8ff00ff00ff55ff55ff00ff00ff55ff5500000f0f0f0f0f0f00000f0f0f0f0f0f
  | 1, 3 => 0xbbbbbbbbaaaaaaaabbbbbbbbaaaaaaaafffff0f0fff0f0f0fffff0f0fff0f0f0ff33ff33ff00ff00ff33ff33ff00ff00eeeeeeeeeeeeaaaaeeeeeeeeeeeeaaaacccccccccccccc00cccccccccccccc00afafafafaaaaaaaaafafafafaaaaaaaaffff3333ffff3333ffff3333ffff333333330000333300003333000033330000
  | 1, 4 => 0x111111115555555511111111555555553f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3fffffffffaaaaaaaacccccccc8888888800000f0f00000f0f00000f0f00000f0fffffffffff00ff00fff0fff0ff00ff00aaaaaaaaaaaaaaaaaaaaffffaaaaffffffffffffffffffffc0c0c0c000000000ff00ff00ff00ff000f000f000f000f00
  | 1, 5 => 0xfffffff0ff00ff00fffffff0ff00ff00fffffffff0f0f0f0fffff0f0f0f0f0f0ff00ff00ff00ff00ff33ff33ff33ff33ffff0000ffff3333ffff0000ffff3333ffffffff33333333ffffffff333333333333333300000000333333330000000000003333333333330000333333333333fffafffaaaaaaaaafffafffaaaaaaaaa
  | 1, 6 => 0xffaaffaa00000000ffaaffaaffc0ffc0ff00ff00ffc0ffc0ff00ff00ffff0000eeee0000ffff0000eeee0000f0f0f0f0f0f0f0f0f3f3f3f3f3f3f3f3aaafaaafaaafaaafaaafaaafaaafaaaf00000000000000000000ffffffffffffffffffff00000000f0f0f0f000000000ffffffffffffffff00000000ffffffff
  | 1, 7 => 0xfffffffff0a0f0a0fffffffff0a0f0a0ffffffffafafafafffffffffafafafafff00ff00ff00ff0000000000ff00ff00eaeaeaeaaaaaaaaaeaeaeaeaaaaaaaaaffff0000fff00000ffff0000fff00000ffffffffaaaaaaaaeeeeeeeeaaaaaaaa000000000f0f0f0f000000000f0f0f0fff00ffffff00ff00ff00ffffff00ff00
  | 1, 8 => 0xffff0f0fffff0f0fffff0f0fffff0f0f0f0f00000f0f00000f0f00000f0f000000000000005500550000000000550055fefefefeaaaaaaaafefefefeaaaaaaaa0f0f0f0f0f0f0f0f0c0c0c0c0c0c0c0cffffffff00000000fffff0f000000000aeaeaeaeaeaeaeaeaeaeaeaeaeaeaeae000f000f00ff00ff000f000f00ff00ff
  | 1, 9 => 0xf0e0f0e0f0e0f0e0f0e0f0e0f0e0f0e0aaaaffffaaaaaaaaaaaaffffaaaaaaaaffffffffeeeeaaaaffffffffeeeeaaaafafafafafaaafaaafafafafafaaafaaafffff0f0aaaaa0a0fffff0f0aaaaa0a000000000505050500000000050505050ccccccccccc0ccc0ccccccccccc0ccc0ffffeeeeaaaaaaaaffffeeeeaaaaaaaa
  | 1, 10 => 0xccccccccccccccccccccc0c0ccccc0c0ffffffffccccccccffffccccccccccccfffffffffafafafafffffffffafafafafff0fff0aaa0aaa0fff0fff0aaa0aaa0ff00ff00ff00ff00ff00ffffff00fffff0f0a0a0a0a0a0a0f0f0a0a0a0a0a0a0ccccc0c0cccc0000ccccc0c0cccc0000fffffffffcfcfcfcfffffffffcfcfcfc
  | 1, 11 => 0xf0f0f0f000000000f0f0f0f00000000000000000000000000000000ffffffffccccccccffffffffccccccccffffffff00000000cccccccc00000000cccccccc00005555555555550000555555555555aaaaaaaaaaaaaaaabbbbbbbbbbbbbbbbffffffffeeeeeeeeffffffffeeeeeeeecccccccc88888888cccccccc88888888
  | 1, 12 => 0xffffffffaaaaaaaaffffaaaaaaaaaaaa00ff00ff00ff00ff00ff000000ff0000ccccccccccccffffccccccccccccffff0f0f0f0f5f5f5f5f0f0f0f0f5f5f5f5fffffffffffffffffffffccccffffccccf0f0f0f0f0f0f0f0f0f0c0c0f0f0c0c0ffffffffaaaaaaaaffff0000aaaa0000ffffffff0f0f0f0fffffffff0f0f0f0f
  | 1, 13 => 0xf0f0f0f000000000f0f0f0f00033003300ff00ff0033003300ff00ff0f0f0f0fffffffff0f0f0f0fffffffffaaaaaaaaaaaaaaaaaaaaaaaaffffffffffffc0c0ffffc0c0ffffc0c0ffffc0c0ffffffccff00ff00ffffffccff00ff0033333f3f33333f3f33333f3f33333f3f00ff00ff00ff00ff00cc00cc00cc00cc
  | 1, 14 => 0xfffffffffff0fff00000000000000000ffffffffff00ff00cccccccccc00cc00fffffffffffffffff0f0f0f0f0f0f0f0aaaaaaaaaaaaaaaaafafafafafafafafabababababababababababababababab0050005000500050005000500050005000000000333333330000000033333333f0f0f0f0fffffffff0f0f0f0ffffffff
  | 1, 15 => 0xcccfcccfcccfcccfcccfcccfcccfcccff0f0f0f0f0f0f0f0f0f0f0f0c0c0c0c0333f333f333f333f333f333f333f333f33303330333033303330333033303330ffffffffffffaaaaffffffffffffaaaaffff0000aaaa0000ffff0000aaaa0000ffffffffff00ff00ffccffccff00ff00cccccccccccccccccccccccccccc0000
  | 2, 0 => 0xf0f0f0f0f0f0f0f0f0f00000f0f00000000000000000ffff000000000000ffffffff0f0f0f0f0f0fffff0f0f0f0f0f0ff0f0f0f0f0f0f0f0f0c0f0c0f0c0f0c0fff0fff000000000fff0fff00000000033333333ffffffff33333333ffffffffffffccccffff0000ffffccccffff0000ffffaaaaffaaaaaaffffaaaaffaaaaaa
  | 2, 1 => 0xccccccccc0c0c0c0ccccccccc0c0c0c0ffffffccffffffccffffffccffffffccffffffffffffffff333333333333333300000000000000000000ffff0000ffffffffffffffffffffcccccccc00000000fffcfffcfffcfffcfffcfffcfffcfffc0000ffff000000000000ffff00000000ff33ff33ff33ff33ff33ff33ff33ff33
  | 2, 2 => 0xf0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0fffafffafffafffafffafffafffafffa00000000000000000f0f0f0f0f0f0f0fffffffffffffffffc0c0c0c0c0c0c0c0f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c0ffffffffffffffffff00ff00ff00ff00ff0fff0fff0fff0fff0fff0fff0fff0ff0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c0
  | 2, 3 => 0xffffffffffffccccffffffffffffccccfcfcfcfcccccccccfcfcfcfccccccccc00000000000000003333333333333333fffffffffffffffffffffffff0f0f0f0ffffffffffffffffffffffffff00ff00ffffff00ffffff00ffffff00ffffff000000f0f00000f0f00000f0f00000f0f0f0f0f0f0f0f0f0f0f0f0f0f000000000
  | 2, 4 => 0xfffffffffffffffffcfcfcfcfcfcfcfcfffffffffffffffff0f00000f0f00000ffffffaaffffffaaffffffaaffffffaaf0f0f0f0f0f00000f0f0f0f0f0f0000000330033003300330033003300330033fcfcccccfcfcccccfcfcccccfcfcccccfffffcfcfffffcfcfffffcfcfffffcfcfffff0f0ffff0000fffff0f0ffff0000
  | 2, 5 => 0xfffffff0fffffff0fffffff0fffffff0ccccccccccccccccc0c0c0c0c0c0c0c0fffffffff0f00000fffffffff0f00000ffffffffffffffffffccffccffccffccfcfcfcfc00000000fcfcfcfc00000000ffeeffeeffeeffeeffeeffeeffeeffee0000cccc0000cccc0000cccc0000ccccff00ff00ffffffffff00ff00ffffffff
  | 2, 6 => 0xfffffffffffffffffff0fff0fff0fff0fffffffffffffffff0f0f0f000000000cccccccccccccccccccccccc00000000ffffffffffffffffffffffffffff0000c0c0c0c000000000c0c0c0c000000000fffffffffffffffffffff0f0fffff0f0ffffffffffffffffffffffffaaaaaaaaffffffffffffffff0f0f0f0f0f0f0f0f
  | 2, 7 => 0xffffffffffffffffffffffffccccccccffffffffffffffffffffff00ffffff00fffffffffffff0f0fffffffffffff0f0ffffffffc0c0c0c0ffffffffc0c0c0c0fcfcfcfcf0f0f0f0fcfcfcfcf0f0f0f0
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x40180802005
  | 6, 0, 0 => 0x8008030101800c000482016060f8698000805818001e02b0001208010183a1a600024101c010180ac000202410020d869812180580832010038001218058082e16600024100b0a8180ac000a0202602030018001205808020002b000120805844200560003c1208070180ac000402c0400068158000c05808140002b0001208038080c056
  | 6, 0, 1 => 0x105e02008000ac000482c042e000158000416808580002b00056090401c0406600024100b1509c0ac000402c040614869800090402c4a0102b000102311018520560002410070106c0ac00020a0040a00015800090408c442702b000100b130180005600024100b128180ac001202410020301580009058080c210d300012231101842056
  | 6, 0, 2 => 0x2410230101834c000480c16020080180009038080c2102b0001208058e0000560002410070307c0ac00048206e020301580004040080c290d300012081b0080c056000b416021a8000ac000482044061a015800091682c660002b00012080580064056000241631030000ac001802c04060001580004048080c210d30000809040183e1a6
  | 6, 0, 3 => 0x48200e06080158000f0482004060d3000120805808361a60002410231106c0ac041f020041000015c00090408c1c0602b0001007010185205600024103d110180ac000402c043c00015800090408c763a02b00012080101872056
  | 7, 0, 0 => 0x130124b010180005700024940b010180005700024100b010009205700024100b0101890057000248e08058080c0570001012060007c42057000105008010180005700024100b0311800057000001208038080c056000241602031144205700024100b220003e05700104120801018860570001010420101800057001041602030845205700100500805808000570002416021f81842057
  | 7, 0, 1 => 0x241657080004205700010120801018ac05700024aa0b2a0e800057000241602030849a057000241053010180005700024100b011480c057000ac12510402c04067000240c000f940420570010412080580874057000241602030009e05700024100b010189c05700024100b0307c9a0570003c12081d8080c057000241002030003a0570002416000d87c4205700024760b0307c42057
  | 7, 0, 2 => 0x3cb009040080c0570002410060007cc205700024100b03000c0057000201602150185205700024100b2f8180005700024105e2e8080c05700020165d0101852057000241006218cc0005700024100b0106cac057000102818040080c00700024100b2e0400005700024103d1d8080c0570002004062d8005205700168100b030005205700010b20801018000570016012080580836057
  | 7, 0, 3 => 0x24100b031a83e057000ac120b030003e2170001082090400836057000201602031145205700100100b160003e05700024100b0b8183e0570002016021f8185205700024100b348003605700080240b010180005700010126801018000570002410231d9900c05700024100b338080c057001041208059980c057000245a0b030003e057001941664030004205700024100b31800c4057
  | 7, 0, 4 => 0x24100b01058de0070002410231d80836057000241602008004205700024100b01000dc0570010412080106ca00570002016000d87c52057001001602160004205700020760b0307c5205700024100b011b40005700024100305818001f700024102336018000570001010060007c52057000245a0b010580005700104120805808d605700024aa08118ec0c05700024100b008003e057
  | 7, 0, 5 => 0x241023010880c05700024100b011d40c0570002004740300052057000241002218003605700024e60805808000570002c04000d88452057000ec1602030845205700024100b011c82000700024100b011c4000570482016020c80400058001041208010183a057000200c000f9405205700024100b01018e0057000100406000845205700024100b0105c2c057000acb0090402c04067
  | 7, 0, 6 => 0xac0841048200406700024107e010180005700024100b011f40c05700024100b08000f805700024103b058087405700194105e3201800057001941208058a80c057000101208010e80005700024100b3d800f4057000241079058080c0570010412780402c04057000241077058080c057000080c002808452057000201657080005205700024105e010180005700024100b011d800057
  | 7, 0, 7 => 0x21416020300108057000ac1208118ec0406700024100b150182005700024100b0120c00057000ac8209040080c50700024fe020300042057000ac100b030003e2970002104020300052057000b41602030005205700024300b0100400057000ac82090402c041b70002410021d000a005700024100b012040c0570002410802f0080c05700024300b0105c0c05700024107f030003e057
  | 7, 0, 8 => 0x24a208058183e05700024100b468080c05700020060b0101800297000241602050011805700024108b012200005700104120805a280c057000101208031143e05700224120801220000570010412870580814057000805e0b010040005700020160200800520570002416061980042057000ac1602030004229700024100b01218000570002016020b81852057001041208058084e057
  | 7, 0, 9 => 0x24100b010192605700024103b0580924057000ac12080580874007000101208010880c05700024100b010380c05700194100b2e9900c05700080822f058080c0570010412082f0080c057000241091058080c057000108214040080c05700024100b03001200570002410062287ca0057001041208478080c0570001012081d8083605700104128e040080c05700024100b2286c3e057
  | 7, 0, 10 => 0x24100b010012c057000101278040080005700024300b0105814007000101208011480c05700024100b0111000057000241023058a80c0570002410020006c3a05700024103b010183a0571f024100b0104000058048601602030040005800024100b010180095700024100b031c8001f7000252808010180005700024100b01088360570003c120836018000570015416540300052057
  | 7, 0, 11 => 0x24100b012700c05700104125a0402c0c057000ac1208058188a1f700024100b0126c000570002410130101800057000201606198005205700024100b032683e0570002410793f8080c057000101208058080c1a700025320b010013005700020fe020300052057000107c080101800057001041002030a4c2057000241097058080c05700160080904008360570002410022184000057
  | 7, 0, 12 => 0xac1208010003650700024100b0101944057000501012058080c00700024100b010194200700024100b0307cac0570002410060007d40057000ac12081d82c041b700024100b010193e05700010129e040180005700024109d0101800057001601208058183e05700024100b151500c057000ac080904008001b7000ac0809040ec0406700100100b010fc58057001601208010183a057
  | 7, 0, 13 => 0xacb004048200406700024100b01001520570002410a8058080c05700024100b010194e05700024100b2b8014c057020241002050400005800024100b010194a0570001012870102800057000ac120801018001d70002416540300148057000241602031584205700144100b01018520570002410a30101800057000241080058080c05700160120b01018420570001012080109c00057
  | 7, 0, 14 => 0x24105e1d8080c05700010280801000360570001028081d8080c057000255c0805818000570010412080586c3e0570002410ad010180005700080082f0101800057000101002030005205700024108f0100036057000251c080100036057000201602031c80029700025580b010180005700024100b0100400057000108209040183e057002ac100b0100154057000ac12780402c04007
  | 7, 0, 15 => 0x24100b0101966057001041202031404205700024100b0101800b2700194100b58818000570002c0c000f8845205700010100203001600570010412080595c20057000255e08010180005700104120b0106c420570002410231d8183e05700024107f010fc0c0570010412080307ca0057000108209010184205700024100b0127002057000805e0b010003605700024105e0100036057
  | 7, 1, 0 => 0xf8100b010b000057000001208118880c05600160100b0101852057001600814040080c05700025700203000420570002004000d8a4c2057000201602030a56e0570002410b60101800057000ac1208058084e0070010412b5058080c057001005a0b010b000057000241007058080c057000501002030003a05700024463b010184205700024100b5a01800057000241006218003e057
  | 7, 1, 1 => 0x101208010a80c057000ac82090402c0c1f70001012082e8080c057000ac128e040080c00700104122d058080c05700024b40805800360570001012bb010180005700024107f010180005700024100b1d0003e05700104120801018c205700010125a040180005700024100b012e80c0570002016020315852057000ac128705808140070002016640300172057001948208059900c057
  | 7, 1, 2 => 0x101208010fc0c057002fc1208058080c05700104120805808020571f024300b0101800058000ac8209058080c21700024105d01018a0057002f81208058183e0570010082080580858057000200406000a57a05700024100b010a8360570002410231d8084e05700024100b012f00c057000ac402f058080c007000ac12082f0080c0070002416021d0004205700024100b2e80836057
  | 7, 1, 3 => 0x24100b0111436057000258e0b030018c057000241007010a80c05700024100b010198a057000101208010188a05700104100b0106c5205700024100b620080c0570010412080182c0406700024100b010fc36057000101208010380c05700024100b030018605700308100b010180005700024100b033043e0570001082080101852057000241002030018005700024100215018a0057
  | 7, 1, 4 => 0x24103b0586c3e0570002416020333842057003341208058080c05700024100b660080c057000259608058080c05700024100b010199405700024100203114a00570001012080006c3e0570001012081d8183e05700020463b010185205700024100b0132400057001601208058080c1a7000ac10020300052617000259008058080c05700104100203140520570002410021f818a0057
  | 7, 1, 5 => 0xac1208059740406700194b20805818000570002410060007c3a05700024100b0106c9a05700024760b0106c420570001012082b8400005700024100b110183e0570002410000d87ca0057000101208010189a057000ac125a0402c0c0070001012020006c4205700010123b01018420570002416062287c420570002004062180052057001041255059500c05700100107f010b000057
  | 7, 1, 6 => 0x241053030003e0570002016021d00052057001600809040183e05700024105708000a00570010412083f8080c05700024100b013480c05700024100b0134400057000241002031409a0570002416021101842057000ac1208058085406700340120805840000570002404000d94042057000801203058080c0070001012080126c0005700024103b05b3c0c05700024103b0595c20057
  | 7, 1, 7 => 0x1600809010184205700194100b320003605700194103b059900c05700024100b01019340570010412080581866057000ac8208058080c297000ac1208058087e06700024100b0127c3605700030100b010180005700024109d0100036057020243002030280005800010ca0832018000570002410d4058080c0570002410d3010180005700024f008058003e057000240406000843a057
  | 7, 1, 8 => 0x24100b050cc000570002016026e801b8057000ac120805800361f7000ac12081d82c0c1f700024100b01019b6057000245a0b010003605700024100b01019b4057000ac080904018001f700364120805809b005700194106403000a005700024100b0135c0005700010122d01018000570002410020006cc2057000ac1208058080c45700025ac080580800057003541208058a80c057
  | 7, 1, 9 => 0xac1208058080c4d700024103b05808020570002016062287c520570002410e1058080c057000ac120b0100036217000ac123b058080c21700024500b010280005700024100b0105c3605700100103b058085805700380100b03001be0570001012080100400057000ac1208030003e507000ac08090101800217000108008010b0000570001012080105c0c05700010100203001bc057
  | 7, 1, 10 => 0x241602138004205700024100b01019c805700025c60b0102800057000250e0b050003e05700024100b348180005700020760b0106c5205700024100200800a005700024100305808001b700024100b7101800057000ac120203000a021700100100216000a00570001010020006c52057000ac12080595c2000700010103b0101852057000101208018080c00700024100b138003e057
  | 7, 1, 11 => 0x24aa0b2a0003605700024100b01001d2057000200406000a43a057000acca08059900c00700024100203001d00570001012552a0180005700024108f030003e057000251c08030003e05700020160211018520570002004000d9405205700025ce08058080c0570002410231d81820057001041208058080c72700024100203001cc057000201606230005205700024100b0139400057
  | 7, 1, 12 => 0x194100b03001da0570001028020300042057000000809040080c1a6001041208038080c05700024100b01019d8057000ac122d058080c007001e0100b010005205700104120b0307c42057001600808010185205700025d60b0102800057000241077058183e05700025d4080101800057000805e0b030003e05700024105e030003e057001941208058e800057000102808030003e057
  | 7, 1, 13 => 0x200c000f8a4c20570002410231dbd40c05700024100b01019e8057000ac1208058080200700024107f010003605700024107f1d8080c05700024100b01019e6057000ac80080580858007000ac1208058082e06700024100b01019e4057001001208058cc000570002410b8010180005700020160216001e20570002016f003001de05700024100203001dc05700024bc020300042057
  | 7, 1, 14 => 0x24102301018ac057003ec12fa058080c0570002410f90101800057000080c00108a4c205700024100b010e800057001601208118080c05700024100b013e00005700024100b1980036057000ac100b010003629700024103b0581866057000ac103b058080c297000101208030cc00057000ac0808010180029700024103b01018680570001012080101800f77000241002033d800057
  | 7, 1, 15 => 0x21c16020500052057001600809040080c1a7000101300040080c057000ac1255059500c007000101251040080c057000245a0b010400005700024100b2e8183e05700024100b013fc00057000101208010198a0570002016021380052057000245a0b010b00005700024100b7f0180005700024100b01001fa05700024100619800a0057000ac100203000a029700024100b01001f8057
  | 7, 2, 0 => 0x260a08058180005700100100b010d400057000241023058e80005700024100b0101982057000245e0b010040005700024165d0101842057000101208660080c05700024100b8201800057000101103010180005700100100b01002040570001012080132400057000201602368005205700026020b010280005700024a2080580836057002f81208058080c05700024100b150183e057
  | 7, 2, 1 => 0x24100b011c8001b700024100b1101820057000ac12083f8080c00700020bc02030005205700010120801018e400700024100b010199c057000bc1602030020c05700104100b0307c5205700024100b1f8183e0570002416021501842057000211e0203000520570023810020300052057
  | 8, 0, 0 => 0x24110805808001b02c00000090402c042203015c00000482004000d9400ae00048201602838180005800024100203000526102c0001208058080c3a00016000090402cae02080000b00002020160203000520580000012081d82c041b02b8001208058080c0046016000090402c04dd030000b000048201602030016005800000080904008001b02b8008209438201602030160000002024103b010180ae000482004060007ca0058
  | 8, 0, 1 => 0x24100b010021a1b02c0001208058080c008601600000049e0100b010000ae0002024102f010180005800021160b01018002902c0001208058080c0053016000002c0101208010180ae00328201602320180005800024100b0101a160002c00012088502c040600016000090402c0406440000b0000482c0406000861205800000120801018001d02b80012081182c0c100001600041048201602033600b00004820160203001b8058
  | 8, 0, 2 => 0x10120801018001b02c0008009040080c0028016000090402c0406878000b00020824100b0101842058000ac1208058080c000fc00080090402c04000d816000090402c0406002e40b00020024103b058080c05800024105e011900c0002c000ca41048201602030160000805808c806000a40b00015824100b010181400800024102f05808001b02c00012180402c04160300200004200241002030000b00004c38100b0101800058
  | 8, 0, 3 => 0x24100203000365002c0001208058080c006f81600041048201602030400b00070024100b030003e05800024100b01018003402c000002b0482016020006dc000015824103b058080ce0004820460b7a8180005800024103b058080c1b02c00082090402c04061601600009044441602030000b000048201602880180005800024107f058080c0002c00082090402c040614816000550402c0406000a40b000000ac0809040080c007
  | 8, 0, 4 => 0x24f008058080c0002c000125505808a80600016000090402c040a080000b000000250e0b010280005700104120805808540602c000120805808580a00016000090402c04068a0000b000200250e08058080005800024111205808001b02c00040090402c0c000f81600000048201602138000ae0004a64100b010003605800024100b0144c0c0002c000080904448040600016000090402c0406002a80b000000ac12080101800507
  | 8, 0, 5 => 0x402f058080c0002b800000904178040600015c0000020501002030000ae00001041208058183e057000ac80090402c040600400012080595c0c000f816000094382016020006c0b000000251c08010180005700024100b2e808c80602c0001287040ec1602030160004104860100b010180b00015824102f058080c00800024100b0101800f102c00008094382004060001600009041fc0406160000b0001002416020300042058
  | 8, 0, 6 => 0x1041208058080c4d02c000ca092a820160600016000090402c0406198000b0000402c0406000a5080580002411161d82c040602c0001208058080c0052016000090402c0406004540b00015824100b01018001b800024100b2e0080c0002c000ca090402cc8060001600000208241602030840ae00208241023058080c05800024165701018002102c001b2410482016020301600009438200406001400b00020824100b7a8080c058
  | 8, 0, 7 => 0x10120801018002102c00080090402c042c00016000650482016020006c0b00004820160203001bc058000250e0b01018140002c000ca09040ec160203016000090402cc6060007c0b00007824100b010180005800024100b01000369802c00040090c02c04060001600004328241002030000b0000482016028c0180005800000100203000526102b80012080580a2e0600016000090402c0406378000b0000482016020309c00058
  | 8, 0, 8 => 0x10120801018200002c0004008058080c0014816000090402c04000d8a40b00004820760b010185205800024100b01018010602c000560943820160203002000090402c0c000f9880b000020241002030b00005800000125a0402c0c0002b800ca09040080c0028016000410482016022a0180b000020241002030005205800024100b01000362102c00080090402c041000016000090400c1602030000b00044824100b0101800058
  | 8, 0, 9 => 0x24100b03028001f02c00082090402c0416030160011c048201602030000b00004820040608000a00580046c1208058080c0002c00082098d02016020301600009040080c2c001400b0000482c0406000863205800000120805808540602b800120801018005014816000090402c04100006c0b00004820760b010182005800024103d058080c0002c00000090402cba0203015c00090402c042c0006c0b00004820760b0101858058
  | 8, 0, 10 => 0x24aa081182c0c0002c00056650482016020300200009058080c000f8840b00004860100b01000360580002430081d82c040602c0000004048200c000f815c000420824100b010180b000020241002032200005800050120b01018002102c00008090c02004060001600000048201602031140ae0004820460b3201800058000008208058080c2902b80028090402c0c000f816000000482016021f8180ae000402cae020300052058
  | 8, 0, 11 => 0x47c1208058080c0002c000000904018001f28015c00090402e3c02030000b0000001012020300042057000101208118080c0002c000120805bd404000d8160002b048201602030004300004820760b7a8080c05800024300801018005002c0001208058080c003e016000090402c0406004740b000048201602030021205800000120805800361f02b8000809043d4040600016000090402c0416050000b00000024103b058183e057
  | 8, 0, 12 => 0x104120805808c80602c00012c70402c0c000f8160004104821160b010180b000000240406001404205700024100b0b018660002c00056090402c04060800200009900201602030000b00000024100b2b84000057000ac1208058080c2c00400012087a8080c002801600000048201602031340ae000002416020006c4205700024102305808001b02c00012080580962060001600000048ec1602030840ae0015824100b0101800298
  | 8, 0, 13 => 0x24100b030003ec602c0008009058080c0010816000090402c0406390000b0000482016022a0003605800024100b0100036aa02c00082092a820160203016000090440c1602030000b0000482016029201800058000101208011500c0002c00080090402c0c000f816000090c02c0406050000b00000194100b320180005700024100b01018012302c000120805c8804060001600009040bc16060007c0b00004c84100b0101800058
  | 8, 0, 14 => 0x24160203000362102c0001325040ec16020301600000200201602160000ae0000024100b0105c0c05700026340805808001b02c000100b01018001f14816000090402c04061a8000b000020263408010180005800050100b01018002902c00080090402c04160001600008058080c0a000a40b000000ac120805818001f7003801208058080c0002c000120805818001b0f816000090402c0406004080b000000245a0b0101800057
  | 8, 0, 15 => 0x245008058080c0002c00000081d82c040614815c000004820060b0101800e00044a01602030005205800024100b01058001b02c00012081d82c041603016000090402e4e02030000b000048201602930180005800000080801018002902b80012088902c0c000f816000090402cae06080000b00000024100b0100400057000101208010580c0002c00012082102c040600016000001582416020300042e00158241023058080c008
  | 8, 1, 0 => 0x24100b958080c0002c00012590402c04060001600004048209602030000b00004a1c16020300042058000ac120805808a8060040001208950ec16020301600000049541654030000ae0004b8c100b010180005800010120805808001b02c00012870402c0c000f81600000040080c00280a40ae0004c48160203000420580002410020b018005002c001f6410482016020301600009058080c0010ca40b0000002016020006c52057
  | 8, 1, 1 => 0x24100b01018020002c000b004048201602030160000004820fe02030000ae00020241002320180005800080120805808020002c00056098d020160203002000400402c0406160000b00004821160b010003605800025d608058080c0002c0008008058080c001481600004048211602030000b000048201602030003a058000205e0b01018002902c0011204048200406000160001404860100b01018010000781012080101800058
  | 8, 1, 2 => 0x16082090402c040602c0001208058080d2e000160011b020241002030000b00004820046403000a0058004b41208058080c0002c00008092a820040600016000650482016060007c0b00000024100b030cc00057000005608058080c0014b80012089602c04060001600008058080c000d8a40b0006a9041208058080c05800024100b0118c0c0002c00098090402c040600016000090402c04640006c0b00004820760b011900c058
  | 8, 1, 3 => 0x22240b01018002902c00012080581858000f816000092a8200406001400b0000482016060007c52058000ac08090402c0406004000ca09058080c0010816000090402c046c030000b000048201602031143e05800024100b01018006202c000404104820160203016000090402c0406004640b00055824100b01018000580002016020300052ef02c000120805818001f10816000092a82016020006c0b00004954103b058080c058
  | 8, 1, 4 => 0xac12084582c040600400013010402c04060001600009040082c06218000b0004382016020300052058004c482090402c040602c000120b0101820001081600041048201657010180b0000482c0406160004205800024100b03002601f02c000100b780080c001481600009058080c00108a40b00000024a208058080c05700024100b03040001f02c0001208059ec04060001600009978201602030000b0090c02016020304000059
  | 8, 1, 5 => 0x241108058080c0002c0001208058080c007681600009990201602030000b0000482016f5030003e058000ac12550402c040600400012082f02c040600016000040a0201602030000b000428201602030005205800024300805818001f02c00012089402c04060001600009040481602030000b00015824100b011900c008000001208058080c720038008209043e8160203016000090402c0406001e80b0000482016020b04000058
  | 8, 1, 6 => 0x24100b030003edf02c000100b0101858001481600134048201602030000b00000024100b01018ac05700024111105818001f02c000005804820160203015c00090402c0406998000b000048201602030021a05800020160203000422902c0001223058080c001081600009638201602030000b00032820160203000520580002416f501018002102c000000905818001f10815c00090408c16060007c0b0000486016020300042058
  | 8, 1, 7 => 0x24100b0101800ef02c0004009040080c0028016000410482016020307c0b0000402c04dd030005205800020160203001602902c00082140482016020301600041048201602030280b00010024100b01000360580008012081d82c040602c0001208059500c000f81600009044dc1602030000b0000482016029b018000580016012081d82c040602c00040040482004060001600008058080c10000a40b000048201602034d400058
  | 8, 1, 8 => 0x60100b01018002902c001a0090402c0406000160000020824100b0106c0ae00048201657010003605800100122d058080c0002c000100b0101800296e01600009040ec1657010180b00004954100b010e80005800024100b9c0080c0002c00012180423c04060001600000021041208010180ae0004a64100b010180005800026340805818001f02c00008090415c040600016000090402c0406004a40b00004820460b0109c00058
  | 8, 1, 9 => 0xac40090402c04060040000809058080c00108160004c020241002030000b00002024100b030003e05800000160203000422902b8001023058080c001481600004048200406000740b0000482c041603000420580002016f501018002902c00000090408c760203015c003e048201602030000b0000482016f00101800058000008209040080c5002b80012082b8080c0028016000000402c0c000f8a40ae00048201616030003e058
  | 8, 1, 10 => 0x1041208058080c1b02c00272090402c0406000160000805808a806000a40b00015824100b2b8080c008000263418058080c0002c00156090402c04000d8160000404820046c030000b00004821160b030003e05800000120805808740002b800ca090402c0c1000016000090402c043f030b00b000201041208058080c058000250a08058080c0002c000121805808a80600016000092d0201602030000b00020824102f058080c058
  | 8, 1, 11 => 0x24100b01028001b02c0000809040080c000f81600020048bc1602030000b000208241112058080c058000102809040080c0002c0023408058080c001481600004048200406050000b00004954100b030003e058000267608058080c0002c000120b011900c0010816000090422c16020b0000b00004820167b0100036058004e81208058080c0002c000128b058080c001081600000159041208058080ce00048201664030003e058
  | 8, 1, 12 => 0x24100b01018013002c00000090402c0c450f815c0014048200406001400b0000482016020006cf4058004f01208058080c0002c000ca090402dea0600016000090402c04000d87c0b00004820760b010183e0580002016020b018002902c0001255058080c0010816000140482016020006c0b0000a024103b058080c058
  | 9, 0, 0 => 0x1041208058080c057048201657010180005810024100b010180005804954100b0101800058048201602320180005804821160b010180005802024100b010180005800020160203000520570482016020b0180005804c68100b01018000580482016022a01800058000241602030004205704820460b01018000580482016f5010180005800024100b030003e05704860100b0101800058
  | 9, 0, 1 => 0x482016020300052058048201602030004205832824100b010180005804a1c100b010180005804822240b0101800058000ac1208058080c007048201602030003605820024100b0101800058048205e0b010180005800024100203000a005700024100b010003605700024103b058080c0570001012080101800057048201602030003e0580a024100b01018000580482016020302800058
  | 9, 0, 2 => 0x482016020304000058048201602030b000058
  | 10, 0, 0 => 0x24100b0101800057
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 49
  | 6 => 67
  | 7 => 76
  | 8 => 85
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
  | 0, 0 => 0xfffffc00fffe007fffc87e0f1f001f801f800003f3f3cfbfffffffc000000000000000000000000001ffffffffffe000fffc0ffffffff00000000000000000007800fe007e007e007e07c03fc0fc3f0000000fc00fc00001f8000001c700739c719c719c71ce2e2cb9
  | 0, 1 => 0xf001fc00ffffffffffff807ffff800000007e007e007e07003fc0e43f078f83f03ff03c0001f9f9e7c0000000007e007e00000000000000000000ffff0000fff0007ffe007e000000000000000003f00000000000003fffffffc00000000001fffc000000000001ffffff00000
  | 0, 2 => 0xff8039ce38ce38ce38e7f7165cffffffff81f801f800003f3f3cf800000003f003f003803801c4073fffffffffffffffe000000000000000000000000000fff00000000000000000000000000000000000038000e03ffc38e03f039c1ffe720003c00000000000000000fc03e
  | 0, 3 => 0xffe03ff03ff03ff03f07f807e07800fe0001ff81fffe07c03fc0fffffffffc00000000003ffe0007e00000001ffffc001fffc00ffff9f03e1c1ffc0ffc0fffff8181860871c01ce00000000000000000003fffffffc0fc00fc00001f800001fffffffe00000001ffffff00000
  | 0, 4 => 0x1e00003f000000000007e79f07ff01fffe007e0001f83fc03f000000000380038003803801c407200000001fffffffffffc00ffff9f001fc00fffffc00ffff807ffff800000007e0070007e07003fc0e40007fffffffffffc000001ffffffffc0001ffffffffffffff00000
  | 0, 5 => 0x7e00e0ffe07fe0780003f00c3043f000000000000000001f8000000000000007e007e00000000000000000000fffffffffffffffffff800000007e007e007007003880e7fffffffc00000003ffffffffffe0000000007e007e000000000000
  | 0, 6 => 0xffffe000fffe007fffc800000007ffff0007fff003fffe4000000000fc00fc0000000000001ffc07fe000007fe0000ff00000f001fc00000000000000007e01f7fe00ff07ff87ff87e07ff00fc07c0000ffc0ffc0ffff03e0001f800003fffe00000000000000fffff
  | 0, 7 => 0xe38039ce3fce3fce38e717165c87e000007fffffff80003f00000000078003fffc0003ffc001ffffde07c383e07e007e1ffff03030c10e38039cffffe38cfffe717fffc87e0f0000000000000003f3f00fbfffffffc00000ffc0007fe0000c007fc03e001e001e07e003fc0fe
  | 0, 8 => 0xe38039cff8cff8ce38e717165cf800fe00000000007e07c03fc0fc3ff80fff8fff8fff8ff9ffc5ff21f83c7c007fe07fe0000fcfcf3e0000000003f000000000007e780000000007fff81f800000000000038e00e73ffffffff8e39c5c59721f83c7c1fffffffe0000fcfcf3e
  | 0, 9 => 0x1e3e0ffffffff0000007e79f7803fe318e398e398e38c0474d1bc71ff18c0000000071c63a3a68dfffc0001fffffffffffffffffc00000000000000000fff000000007fff0000000000007fffffc00003c0f80003f03ff03ffffe06000001ffc07ffc719c719c7fcffe2ff9
  | 0, 10 => 0xffc1ffe0fff0fff0fc0ffe7ff9ff8e3fe3180000e398000c740001bfffff003f003f003fffffffe07fe000000000000001f81f000000000000000ffff03fffff0007ffe0071c01ce71fe71fe71c738bfbee438e00e738e338e338e39c5c5973fffffffe0001fffe001fff0003f
  | 0, 11 => 0xf001fc00fc00fc00fc0f8000000000000007ffffe007ff8003fff0038e00e73fe33fe338e39c5c5973ff83f801f801f801f81ffcff03f0000000003f00000fff0007ffe07800fe007e007e007e07c03fc0fc00000003f003f000000000000001c700739fffffffffffce2ffff9
  | 0, 12 => 0xe000380fff0fff0e00e707161cf80000007e007e007e07c03880e7c007f003fffffffff03e01fe07e00000001f801f800000000000000fffe3ff03ff03ff03f07ffe7ff07e001f001f801f800003f003c000000000000000003ffc001fff801ffc07ffffffffffffffff03fc1
  | 0, 13 => 0xfc1e3e00000000000007e00000781f0e007e007e007fffc0c0c0043f078f80000000000001f9f9e7c00000001f801f801f80000ff0000fc0038003f003f000007e7061c07ff01ce71c671c671ff3ff8b2e7c007f003f03ff03ff03e01fe07e1f80000000000001ffe0fc00000
  | 0, 14 => 0xffe03ffffffe3fffffe7fffffc87e0f00001f8000000003f3f3cf80000000380038003803801c407200000001f8000001ffe000fffc0f03e1c1ffc0ffc0fffff8181860ffffffff8000000000003f0000003f078f800fc00000000001f9e7de38ff8c600e600e638e31d1d346
  | 0, 15 => 0xffff03f0fff0007ffe0000000007ffffff87ff8003fff000000000380038003803801c4072007c003e001e001e07e003000c0f03ffc1ffc0ffc0fffff81ff87ff8000e007e007e007e07c000c00438e00e73ffff8ff3fff9c5ffff21f83c7c007e007e00000fcfcf3e
  | 1, 0 => 0xffffe3e003f003f0fffffffe79f07e0f1ff81ff81ff80003f3f3ffbfffffffc00000003ffffffffffffffc000000000001ffffff000000fc1e00003f003f000007e7e01f00000000000000007ff8003fff0038e00e73f003f003803801c40721c700739ffffff19fffce2ffff9
  | 1, 1 => 0xfff00000000000000007fff80007ff8003fff0038e00e73fe33fe338e39c5c59720000383ff81ff81e000000030c10fc1e3e0ffff03f0fff07e7ffff0000f0007e007e007007003f80fc3f078f83ffffffffffc1f9ffffc0000000007e007e0000000fcf00
  | 1, 2 => 0xe38039cffffe3fce38e717165cf81ffffffe07fe07ffffc0fffffc00000003fffffffffffe07ffffe00000001fffe0001ffe000fffc00e3803ffe3ffe3ffe38e71717fc8700f1c001f801c00000383f3cfbc71ff18ffffc0003ffc63bfff8c1ffc07fe07fe07fe07e0ff00fc0
  | 1, 3 => 0xe38039cff8fff8fe38e717165cf800fe007e007e007fffc03fc0fc00000003fffff03fffc001fff801ff00739c7f9c7f9c71cfee2cb90fc0000003f003f000007e7e780071c01ce71fff1fff1c738b8b2e7fff8707ff03ff03ffffffe06183e07c000000000001ffff0300000
  | 1, 4 => 0xf1c7fc631c031c031c718e8e9a37fff0fffffffffffffffffc0ff0438e00e700fc00fc00001c1c1870000007fe07fe07fe00000000fc000000000fffffc00fff0007ffe0071c01ce7ffffffff1c738bffffffffffffc00000000000000000000000000007fe000007e00000fc0
  | 1, 5 => 0xfffffc00fff0007ffe07800fe007e007e007e07c03fc0fc00000003fffff03ffffe07fff83fffc383e00000001ffffff030c1f03e1c1fffffffffffff8181860800000007e07fe07800000000003c0f8707ff03ff03ffffe06061821c700739ffffff19c71ce2e2cb9
  | 1, 6 => 0xe38039c00000000fffe717fffc800000007fff80007ff8003fff003fe00000000000038e39fc00001e003f801f81ff81fffff03ff0ff0ffe03ffe38ce3ffe38e7ff165c800000007ffffffffffffffffffc00000003f003f00000000000001fffffffe00000001fffffffffff
  | 1, 7 => 0xfffffffffc0e007f81c87ff01fffffffffff1ff3ff8bfe40000000000000003ffc001fff801c700739c719c719c71ce2e2cb9f000000000000000ffff8000000071c01ce71fe71fe71c738b8b2e43ff80ffc000000000fc1fe01f8000000001ffffffffffe000fffc0
  | 1, 8 => 0xfffe03ff03ff03ffffffff807e007ff00000000000001f83fc00003c71ff18c0000000000063a0000c1c700739fff9fff9c71ce2e2cb90ffe03ff03f003f000007e00780000000007e007e000000000000003fe00ff38ff38ff38e39fdc5f73fffffffe000007fe001fff0003f
  | 1, 9 => 0x1e000fc00e000fc0e007f81f871c01ce7ffffffff1c738b8b2e43fe00e73ffffffff8e39fdc59721c700739ff19ff19ff1ce2ffcb90e380000fc00fc00e38e717101cf800fe00000000000e00c0074018000780000fc00fc0000001f9e7c1c700739c7f9c7f9c71ce2e2cb9
  | 1, 10 => 0xfc1e3e00000000000007e7e01f07e0f1f001f801f800003f3f3cfbf8e7fe73fffffffffe3fc5ff97e00000001fffff801c71c00e2cb900000000fffffffffff0007ffff80000000700070007007003880e43f000000000000000001f800001ff83ffc1fffffffff81ffcfff3f
  | 1, 11 => 0x3ff03ff0000000000000000000000000007ffffffffffffffffffc0fc00fc3ffffffffffe1f83c7c0000000000000fcfcf3ef1c7fc631c731c731c718e8e9a3071c01ce7fc7ffc7fffff8f8f3e43fe78ff3ffffffff8e39fdfdf7e1c00070007e007e00000e0e0c38
  | 1, 12 => 0xe38039ce38ce38ce38e717165cffffffff800000000007ffc000003f07fffc0fc00fc00001f9ffffffffffffe07fe07fe3fe3ff1dfc6ffffffff03f003f0fffffffe79f7800fe00000000007e07c03f00f838e00e70000000038e39c4000001ffc07fffffffffe07e0ff00fc0
  | 1, 13 => 0xf001fc0000000000fc0f807f81fffffffff80007e078007ffc000fffffffffc0ffc0fffffffffffffe1c700739c719c719fffffffffffffffe00000000000fffffffe01f000000007fff81f87ff8003fff03c0f87ffffffffffffffe0607f83fffffffe000007e00000fc0003e
  | 1, 14 => 0xf001fc0000000000000000000000000000001f801f80000003f3c03fffffffff003f003f03e01fe07e1c700739c7ffc7ffc7fcffe2ff90e3e039fe38fe38fe3fe71f167cf800fe0000000e000000c000001bc0f8707c00000003fffe0606183fffffffff801f801fffffffffff
  | 1, 15 => 0xfffe3ff03f003ff00007ffe79f7800fe007e007e000000003f00fbfff87ffff03ffffffffffe06183e0003801f81ff801ffff00030c1fffe039cfffffffffffffff165c871c00000000000071c73880000000000003fffc0fc3ffc001fff801f83c7c007e007e00000fc00000
  | 2, 0 => 0xf001fc0000000000fc0f80000000000ffff800000000000003ffffc3ff80ffc0ffc0ffc0fc1fe01f81e003f801f8000001f80000ff03e00000000fffffc00000000000007ffffffffe07fe07fffffffffffffff800000fc00fc3fffffe000001c700739c719c719fffce2e2cb9
  | 2, 1 => 0x1e00003f003f00000007e01f7ffff1f07fff81f87ffffffffffbfffffffff03ff03ffffe060618200000001fffffffe000000fffffffffffff03f003f0000000000007fe0fff07ffffff87fffff3ffffc00000003fffffffc00000000001e07c383ffffff81fffff03fffc1
  | 2, 2 => 0x1e000fc000000fc00007f81f7f1cffce7fffffc67ffff8bffffc000000000ffc0ffc0fc1fe01f81fffffffe00000000000000fc03ef001e00000000000fc0f807e01f7fffffffffff80007ff8003fff003ff80ffffffc0fffffc1fffff800003c001f801f800000000fc03e
  | 2, 3 => 0xffffe3e0fffffffffffffffe79f07e0f1f07ff87ff800003f3f3cf800000003f03ff03ffffe0606183fffffffffffffffff81f00ff03ffffffffffffffffffff0007ffe07fff00007fff80007fffffffff000007f003f003f000000001fe07fe003f801f801f80000000000000
  | 2, 4 => 0xfffffffffff0fff0fc0ffe7ff9fffffffff800000007e07c0000003fff80e73ffff8e33ffffffffff3e0000001f801f801f81f0000000f03e1c1f0000fc0f000f8180000ffe0f1f001f801f87e07ff3f3cfbffffff83ffc3ffc3ffffffffe7ffffc0001f801f801ffffff00000
  | 2, 5 => 0xfffffc00fffffc00fffffffffff87e0f1f0000000000000003f00fbc0000003fffffffff03e0000001fffffffffffe07e1ffe0fcffffe00000000fff0fff00000000000007fcf1fe7ffff1fe7fff3fbffffc00078f800fc00fc0000001f9e7dfffffffffffe0001fffffffffff
  | 2, 6 => 0xfffffffffffffc00ffff807fffffffffffffe007e000000000000003f078f800fc00fc000000000001ffffffffffffffffffffff000000000000000000000000000000007ffffffffe007e007fffffffc0ffffffffffffffffff8e39c5c5973fffffffe07fe07fe07e0ff00fc0
  | 2, 7 => 0x1fffffffffffffffe0000fcfcf3effffffffffff0000fffffffffe07ffffe007fffffffffffffffc0fc00078003fffffffc000001f807de003f801ffe1ffe1f81f00ff03f
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xd69b7dadfffffc90ffff347fffe97e0f1f013f813f812497f3f3cfbfffffffe492a492a492001275c39b6eb6f7ffffffffffeadbfffd4ffffffffdb6fdb6fdb6d49c9d70f924fe427e487e487e07c93fc0fcbf0609009fc09fc0924bf8d8a3c3c704f39c719c719c71ce2e2cb9
  | 0, 1 => 0xfffffffffffffffffffffffffffe904be427e487e487e07883fc0f69b93c6cb603f603db6dedf69e55124a24a5fffffffe924a934801444924929ffff0000fff0247ffe017e040000090009012497f09142a2494494bfffffffd24952690029fffd0000924a924bffffff2450a
  | 0, 2 => 0x3ff8a79ce3ace3ace79eff736ddffffffffdbfd5bfd5b6d7f3ffffec926d213f243f243b03e49dc07fffffffffffffffffb6da93dbaf5cdb75b7bdb6fdb6ffff56ddbfe0449289296db7edb7a492a4c000017a21be93ffc38e03f279d1ffe724483c10049204920480524fc03e
  | 0, 3 => 0xdb6037b036f036f03f06d807e03db6776b01b781b7da956dedc0acc922921000000000002a4800056edb5db5bffffc101fffd6cffffbd03e1c1fd80fd80fdb6d0181860efdfbfffc925492549240024eb87fffffffedfeadfeadb6bf9fffffffffffffb6dfb6dfffffffb7feb
  | 0, 4 => 0x26c1e1a027f024902492b67e79f42498894fe487e48256a92123f50c926921392439243903a49dc07fbf7efffffffffffffffefbffffdf6dbfdadfffffc90ffffb67ffffa90436427e4870407e07083fc0e40005fffedb6adb68000001b75ebffff24a5ffffffffffffff6c51e
  | 0, 5 => 0x89240000492549254925498000017e04e0fc895489512497f09d72ebf92000124952495b6dffe48a14120204804fe04fe000009048014000000006db56db56db7ffb628f49049a427e487e487407883a80f5db6bb6b400000002db6ad96ffd7124a0480dfeadfea924a9348014
  | 0, 6 => 0x569b6dadffffe490fffe347fffeeb4d36d6fffff4407fff9a3fffe62494494adfeadfe800012090028124804a4000006de00009300000f249fc84b490b490b40a927f81feec40fb26db06db06c4eb600fc07c9220ded2929292bf03e48495951248db5a924a924a924a9393ae1
  | 0, 7 => 0x1f3927dce7fce7fce38e797565ed7f2c9297fffffffb6dbffdb14799b4fa6a7fffc9243ffcad9ffffcb2361c9a4fe04fe12490904b0d55eba6fbdffffe38cfffe757fffc97e0f04012d812d812497f3f14f8a592094800000dbc00032e0000444efc136493e493e4ec527fc0fe
  | 0, 8 => 0x9f3d379cffbdffbdebaf79f565eb924f642124812485a05493fc0fc7ef89fff8fbf8fbf8ff9f7c5ff25fcbc7e44ffe4ffe4b65fffcf3e44924929b7fa0000b6d0247ffe0048081207fff93f82490241200527cf4df7bffffffffaebde7d597b5fcbe7e5fffffffedb6ffffcf3e
  | 0, 9 => 0x173f2b6dab6da0000006c51a6003ac318e298e298c3080464911830b2084000000005142182a685ffffb6f7fffffffffffffffffdecdb6000049254925fff56d922807fffc00036dab6daffffffdb147b40f8404b603f603f6db406000003d744f7bc719c719c7bceae2ff9
  | 0, 10 => 0xffc9ffe4fff0fff0fc9ffe7ff9fd0a2c82100000e398000c540001bfffff213f6d7f6d7fffffffea7fe491000090009001f81f242400a4db64b7bffff036ffff06dfffe00fdcb3fe73fe73fe73cf3ebfbef67cf09e73aeb7aeb7aebde7c597376db6dac0001fffe001fb70003f
  | 0, 11 => 0xf249fc84fc90fc90fc0f927f81fe249ac94fffffe487ffa923fff5278e4de73fe73fe73ae3dc5d597bff93f909fb61fb61f93ffcff53f4492492927f00000b6d0247ffe07db6fe427edafedafe97edffc0fe24944003f6d7f6d524952690029bf7efffffffffffffffefbffffd
  | 0, 12 => 0x9f0937c4fff0fff0e88f787561ef924da427e487e487e07c93b80ffedb7fb5bfffffffff4bf6ffe07f00022001f921f920900a00480142ff7e3fb27ff27ff27f2fffe7ff06c001b001b001b0004836003c01124924a400000002db40916ff801b6c06f696de96de97eadb00fc0
  | 0, 13 => 0x2fc1e3e0036003602492fe5a795681f0e026c02ec02edb680c0c0049b07868092409240924ad9f9e7d8002b001f921f921f80a00ff0142fc1a3c027f027f02492fe7669f0fdf13ce71d6f1d6f1ff3ef8b6e7c9b7f25bf27ff27ff4be4ffe07fdfed0000924a924bffefff2450a
  | 0, 14 => 0x5fbe6fffffffe3effffe7dffffc97e0f0d013f812d812497f3f3cf84824921392439243803841d407a89249253f9200001fda048fffc0d93e1c1fd92fd92fdb6d4981860ffffffffc9b549b55b6d7f2dffacbf078f809fc09b40924ad9f9e7cc38d90c600c600c628e11d15342
  | 0, 15 => 0x4d934b69ffff27f0fff06c7ffea66c9adb4fffffff87ffab63fff50c922921382038203903a49cc076006c0036001e001e06c003000c0f27ffc9ffc9ffc9fff6f93ff87fe8040e026c006c006c068000c0057eedbff7ffff9ff3fff9f5ffffb5fcbc7c0dfeadfeadb6ffffcf3e
  | 1, 0 => 0xffffe3e06ff56ff5fffffffe79f17e0f1fd93fd13fd12497f3f3ffbfffbb6b524952497ffffff6ffd6edb50000000000016db56c2450a2fc1e2c027f027f02492fe7e29f22492494a49280007ff8122dff027cf4df7bfb6bfb6ba83c41d517bbd76ff7bffffff39fffeeaffffd
  | 1, 1 => 0x44924929db6f0000fff0245bfe066db2494ffffa492fffab6ffff027cf4df7bff7bff7bae3dc5d597a0000383f20152014000000030c16fd3ebe9ffff27f0fff2fe7ffff5924fa427e487e487607c93f80ffbfdfefefffffffffffdfffffffc1b0286c04fe04fe04920d8fcf14
  | 1, 2 => 0x1f3927dcffffe7fcebae797565ee81f3edfec07ec07edb680e4eb8400000001b255b255249406900299b6eb6f7ffffb6dfffeadbfffc01e3827ffe3cee3cee38e717177c9760f1d013f813c812497b3f3cf9934b24a7fffc0003ffc299fff84092406f60494049405a04800fc0
  | 1, 3 => 0x9e3c379efb8ffb8febaf71f165cfffffe427edafedaffffffffd4ff12d964efffff603fffd497fff807ff34fb9cff9cff9cf3dfeeedbf2fc1c36027f027f02492fe7e78f0f9e13ef71f7f1f7f1d73cf8b2e7fffa707f64bf64bffffffe4eb97a07c0000900a900bb6da0300000
  | 1, 4 => 0xe0c6d823180318031c71868a9a16edf0fbfedb7edb7edfeb6c0ff067cf4df7adfeadfea8a29e1d597a000006f60494049400000000ac0cdb75b7bfffffedafff5247ffea0f1c13ce73ce73ce71c738bab2f7fffffffedb6adb6a492001b75ea8924925326de000127e04893fc0
  | 1, 5 => 0xcdb75929fffffdb5fff56dfffea7db6ff6b7ffffffffe97edffc0fd124924a7fffd2017ffd497fff81fffd181a924a924bffffff275cbd93f1e5fffffffffdb6d49a586ac01208096c07ec07a49280c000014068707e402a402a492000061833c726f39ffffff39d75ee2eacbd
  | 1, 6 => 0x569a6dad00000000b6da345bff4a249a494ffff92487ff8123fff52fff2000124952497befffe48a15e493f909f92bf92bfa5f27ff03f1f3c27dee38ce3efe38e79f165c800000001248124812495b1b147a2494494bfb6bfb6920140090029ffffffff249524956db56cb7feb
  | 1, 7 => 0xdb2d7ed6fffffffffd2f59ff81ecfdf9bfffffffffff5ffbefabff5124924a649280002db40916ff803c724f39cf39cf39c71ce2eacbdfffe800049254925ffffff922854f9e9bef7bff7bff71c73cbab2f4124804a4000000000b409001f808926b6f7ffff6db5ffe048fffd4
  | 1, 8 => 0xfffe837b4b6f4b6fffffff927e506db00000092809281f836c014008102000000000000000208000053e726fb9fff9fff9d71ef2eacbd0db6037b036a036a02d06c007e0449289297fffffffa492a4d200507ee09ff38fb38fb38e79f5c5f7276d94dac000006de0015b70002b
  | 1, 9 => 0x7249ec84fc90e490fc0e927f81f8f1c9bef7bef7bef71c738bab2f6fff6df7bffffffffbeffffddb7fbc72ff39ff39ff39ff1ee2ffcbd9f3d3484fdb5fdb5ebaf79f521eb0206400000000000a0041054008bf078f809fc09fc0924bf9f9e7d3e7a4fb9dffbdffbd75ef3eacbd
  | 1, 10 => 0x2fc1e3e027f027f02492fe7e79f57f2f9f97fffffffb6dbffff3cfbfdf7ff7bfffffffffebfefff97f2c326b19fffff921d75e60eacbd44924929ffff2490fff0247ffea49041242744074407407883880e4bf06000096c096c0924bf8d8a3dffdbffedfffffffffb7ffffff3f
  | 1, 11 => 0x9240252036f036f01204980000000000000000000012495b091429ff6fbfb49fc09fc2db6bf9ffffe4d81c3400000000049256cb4f2a60c3d863145214521450860e9a30f1c13ce75c6f5c6f5d7b8f8b2e6fff7dffbffffffffbefffffdf7e1e0247804fe04fe04104f0e8c3c
  | 1, 12 => 0x9f3d37defbeffbefebaf79f165cddb6db6b00006db78007edc000acbf07bfb49fc09fc0924bf9ffffedbed96f606de06de2fe1df15fc2ffffffffffffffffffffffffffff924fe427e487e487e07c93fc0fe7cf4df7b6dbf6dbfaebde7459531b6e26f7fffffffe97eadb48fd4
  | 1, 13 => 0x7248ec8400000000b40a925b815d9365a4b00006c078007c9c000adfffbbffc0dbc0dbedfebff6ffd63c704f39c719c719cf3deee6dbbffffe0806db56db5fffffffe29f66dba5b4ffffb7fafffab6ffff5340f87dff693f693f6db4060758376db6dac00016ff40015b40003f
  | 1, 14 => 0xffffffff924a924a92480049d70e6dbadbddbfd5bfd5b68363fff53fffffffffb6bfb6bf93e49ff5fe3c704f39c75bc75bc77cfbe2db91e3e279fe38fe38fe3ee71f167cd020c80000000e080000c1000019406830340000000249200006183edb7fb5bf921f921fdbf6cfffff
  | 1, 15 => 0x2fe5e3f227f027ff2492fffe79f7924fe427e487e487e07c93fc0ff64f8797f603f6dbf6db52606183a034381bb01fb001b6da00030c1ffffb7defffffffffffffff76dfcf9e00002492a492f5d7bcc8102336dd6deffffedfebffc1b1fffa85f83c7c04fe04fe04925fcfcf3e
  | 2, 0 => 0xf249fc84d800d800fc0f925b815800036d68000000000000024eb8636d80ded2dbd2dbd2fd5b601f81e493f909f9216921f81524ff03f80011000fffffc904925002400a7b7f7edfec07ec07ffffdbedffaffffe0901bfd5bfd7fffffed8a3dbf7c4f39d75bd75bfffefbe6db9
  | 2, 1 => 0x2b41e2c027f027f02402da7e01f7ffff5f4ffffb7fafffffffffffbffffffff693f693f6db407275c2000000004920492000000048014ffffffffb7fab7fa9248486dd7affedfff6fffffff87fffff3ffffc0004494adb6adb6800000090029a97cba7fffffb01ffffa4bfffc1
  | 2, 2 => 0x6241e880fc902490fc02927f81f7f7dffdeffffffce7ffffbbffffc000000000494049406c1b600a01ffffffff6db56db56c9524ffafff249e0806c906c90fc0f927e01f7fffffffffffc9257ffc123fff8536d92deffffc0dbfffc1b7fff814483e101f921f920d80f24fc03e
  | 2, 3 => 0xfffff3f2fffffffffffffffe79f57e0f9f07ff87ff8364bff3f3cf8000000012015201524940600001fffffffffffffffffedfb7ffafffffffffffffffffffffd6dffffaffff6494ffffa492ffffffffff280005f212d242d240000001b606be493f909f921f921b01a00db035
  | 2, 4 => 0xfffffffffffafffafedffe7ffffffffffffed256d257f27c92debaffffbbef7ffffaeb7ffffffffff7e4932001f921f921f81f246c01e902c14160000d80f000d0180000ffe4f1f037f837f87e4fff3f3cfbffffff93ffd7ffd7ffffffffe7fffff2001fb6bfb6bffffff6c51e
  | 2, 5 => 0xfffffdadfffffdb5fffffffffff97e0f1f0136813681201493f28fbedb6494bfffffffff4bf6ed803dffffffffffff6ff5fff5fcfffff89011240fff0fff04805482400a3ffdf7fefffff3fe7fff7fbffffc00058f809b409b40000001b1468edb5db5bfffe0001fff56cfffeb
  | 2, 6 => 0xfffffffffffffedaffffb67ffffffffffffff6d7f6d6d268036ebd4bf078f809fc09fc0000121b1469fffffffffffffffffffffffffff00010000249024900000002400a7fffffffffffffffffffffffffffffffffffffffffffefbde7f7dfbffffffff26df26df27f0db93fe1
  | 2, 7 => 0x1fffffffffffffffffffffffffffffffffffffffdb6fffffffffff5ffffff6b7fffffffffffffffd4fead97cb4bfffffffdb49f6ff807df693fd89ffe1ffe1f81fb4ff03f
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 109 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 109 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 317 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 317 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 317 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 317 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 11 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 1
  | 6 => 33
  | 7 => 603
  | 8 => 559
  | 9 => 28
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xb60679c6
  | 6, 0 => 0xfc1730e0f90ed13ed849950bd7e52953c8f59730b89c1280abd4c264a3f0ae65999788e29531390d7bb0db34793cfea776434fab6bfb7ae75ddce08f5a8baab059377fb05564a88354d08c5b52ddb7ae4c36945b4a53f7a9463969a03e7a368f34e79eb6343670693304c47d30d2264f3018247a17cae22f15bbfb5b0937657f04f1758e
  | 7, 0 => 0x1cadccc41c1b4f211be46c4e1bb5f8361b8667f21abab8251aa030a61a7698891a0cfc0419011df918b820461874ded0185335d2181c0ca316f7ca76166030cc165ad6cc16266467157ca56d1403919013f3707213cdcef5132f3bae12dfbd1b120d0f3e118e29a21164664f115b71501105c6a51101aadf10d0e741105fae6e102bbd8d0fa664460f944e600dac57240d2eb4f20c51f0e90bdd0f760ba052fb0b30cb8d0b20270b0a8682730898c72f0891d3ec0782d2930758499e0703f3cf067b72fa06702c4b05b9a591052e909a04c274a204bc7839046c56c703804ce3037b898702d6b59702af43b6028558c90217f6ea01701e9d00e3454100957acb
  | 7, 1 => 0x37ffac033757743e36e9b4de36068d9535d2ac5933a2557d3315346132c56a423229cf8a31cb1f323164e7e830be633530ba657c300cc5472f497c342f3605002f30353c2ee83a8a2e36586b2e2d98992de1a7bd2d5eedfb2c9534402c76e7bc2c0bc31d2adb17f529e348752993a3d42931c029291c117928ab26072899f5ac2879f2b528727a44282954b6274327e326d0251b2650a4c82604191425efbf8325b64e9e259806bc251ff9a0248f15d723eb44e0237cdf7523634854231151c222cbbd57227764612210902221811b9d21418647208cfc252086e9f0206c5824205b4efb202c095d2014f6c61ff036351f6fbf621f1c20dd1dd37b561cbc460c
  | 7, 2 => 0x5a25d20559fde2ca5821f3d657896fd057850145575d120a5728af1f57105f8757070c4f56b5173b56996fef5627727b55d15a3454663b8f5463fdb55452cfc05442c475536a91e251f6d40751a1f3b550ffbcde505c8c7950163bdf4ea8df604deb255e4d9065bf4d7ce0cc4d3e1ed84d21f0954ce3b64c4cdeec904c87408b4c5c6bea4b4b224f4ad4bf8d4abd17144a0ef67449fd1e3349dd75b7498c6bec4935f307483e998a477cf75947575b0e46c10f3d468b8dc1462bb23745c7f056459003fa446036eb42d1484942281bed4128b8583f0ca2f23e2400eb3e0109173de036ca3dcd74d43d6d90453bb55a9d3b8dcaae3b7ba0d23a0ea200395d73d2
  | 7, 3 => 0x76547652760e66017570c6d27567283f7550630f753cd87c7538e7a8746f14e673ed845973bfa58873b93c3b731551ac72e6cfca72b66a1272562a0c71e38252710571fe70ff8aad70efec4270abd6ca703e3a6a6e295eb96e1543e86e13b0096da2c4976cf2899a6c269d1a6b9c4fa86b40a50a6a8fa54c69fc764669c052b06889e0736602c52a64e7d4c564e4a61b6401096263f6989a63e0daa362d1bbfe62ccf2c462c30789625000bf60ad96c6604625b95fe378585fc99ec35f57bf115f4173ee5ef28c9d5e1597525e0501665ddd122b5d448e255d2738d75c51bbdd5c4423e25bc1c96e5b3fd6e45ae63bb05aa9b1995a7198165a459efd5a3f1ea5
  | 7, 4 => 0x8ef38f198ed7b53c8e2cdb3d8e0bc07a8d3765298d2f65d38c5bedf68b7705418abe55c88a6c67b389a8159288de689b87ef607b874670d2867a875884b329a0848f9194847892e4846045eb8422344c841b5931841b1ca4840254fe8395fa128338b34d82f8a7a78159c9f08141899c8133026c8114bdd58110734f8090e31c808509f2806297bd8024634b800a23d07f570ff07ebd748f7e1641fe7e09bf007e0913087d2cd0197cff4c067cf9946c7ca89b037c8e66227c23a1f97c09507f7bf5e21c7b6057077b4e07a07b2246947afe2c257ad9c9cf7a38b05679fe75a079a807f8798842d378af36c178433c91779641dd77210dc97713c9a1770b5dba
  | 7, 5 => 0xaafa63baaa1d5a1ca9c19100a92d13a9a8c8c70fa8227b78a7df69cca7c9bb1ca758cfaaa6b6a45ca6a991daa637c91aa5efcd55a5b7b460a56f79faa4dddfcfa445b05fa2d4b0bba20951b7a17419bfa169b9cba13bc2729f7181e09f365de99ef5815a9ee8402f9e9ddfd89dede79d9dbfc3e49d94ea5e9d693aad9d46d0fb9d1992669c54b09a9b92527f9af4199e9a63a1d99a1f044199d39a8b99ce928c99a96ef69987449c995eda82994f0535993a630598f181bf9810e8aa97bb0c7997acbdb196e4dc7b96999245967786b69531e0ab93dbdd189329b46892581d02914badec913b0c58913362cd9114064c90e1406c905fae469021a2cd8f5a87fa
  | 7, 6 => 0xc1e6d52bc18604b2c0ad224fc059dc97c04b1454c047c27ec03691f8c02c3bb7bf46046bbe8be309be57f228bda6d551bd67066dbd3adb21bcaeb2babc9c0c5fbc6486b8bb060491b9b0e6b0b966b376b9042b79b9012b50b89f86c5b89cd3d3b89a4bd5b88be143b7ae08a2b7abe818b78e6097b777c4cfb7599c14b745e89db57b861fb50de9bfb4b43738b39a1a57b398956eb37188f5b34acaf8b346dab9b324b0d3b2e6f780b2df2d80b2b73e45b295de18b11e3baab0f7c4aeb0b58761b04626c0b044a1abafe962b7afc067caaf52cb6aae5f719fae2abbd7adcaebecadadf519ac82173dac65e7a8ac5f7615ac5bd2c7ac3a708aac2d1129abf24759
  | 7, 7 => 0xdb126aabdaf1cd85dae8fa02dac79d07da78801eda4c7188d9ec8cf9d9c529f5d9521e35d8ab8c6dd8726130d7c9d0fdd74fbb92d74b9fccd723b091d6cf9d79d633f60ad60abbadd4d75b0cd46a395dd42cda16d3c5372bd3bf3db6d3a10dfcd3492a64d3407cefd2f06e18d28a48fcd2270463d1d9204fd17678aed168923cd04f9d58d045cd86cffc8818cfb91ec9cf765337cf741425cdf784aecde4a846cd97494dcd88a925cd3d5fe9cd184e09cc669e25caf6788dc9f06b21c9dbe0cfc9c5cd65c8844109c7846e85c6db6c58c6b0a363c6ac3bd8c639282cc62dc337c46b04dbc465a25dc444f3fac403b7dac35774aec2cd0c77c28f7a3bc1ef4465
  | 7, 8 => 0xf75ce064f72cb833f6f0e634f64e45d9f5ef83e5f5c285e8f4bc0fa4f48dc47df44badfaf3f424f1f3e65ab9f3cf99bdf3cd8e67f34eb325f31cbe89f25056e8f1cc1a80f16413b5f10f8f43f0efa983ef679a45ee5ea42fee573222ed1a1a08ed0991efecdf4bdaecd6a87fec953893ebff2a3aeb5b6847ead446bdeac088c8ea993233e9dfdecfe7911db5e73c13c8e6750898e668c321e618b202e5d3c32de4b06ecde485ba91e42b15fce3a2571ce363b19de2bad37ce24d3f82e0f8803fe0cbc117e0c3e70ddda7b50cdd777b33dd1950dedd09461fdc9f5b07dc8abbcedc71d6f2dc185a64dbef145fdbbbd8b2db8b9fa6db8b2296db89aee9db57c61a
  | 7, 9 => 0xffef333fffa51c9eff68985bff53530cff1faa50fed01455fe9888c1fe427481fcef2995fc4d29bffc2f4395fc09642efb48ea22fb3c0fc5faa06856fa76bac0fa06cc4ff9fde3c6f9ceb346f95093e6f905cab7f90298b2f8e8983af8e60afef8d54773f85763bff7aedcd5
  | 8, 0 => 0x19cec221191da05118f6971718d98dac18d249fc17beeb92179e9253168f19c1165c071915c9f8f413e03d4013d5d6711398ef5013172ba7127e084312621fea1203cd3d11aa665d1133706110fb98ac102bbd8d0fd78a7a0f3ad1d20f0eb80d0ebc67fb0e6e27760dcb36fc0d82bce40c773f860bfe0a830b2a663c0ab35a530a944c7d0a7c280e0a7b81a90a6e173a0a4627ff0a39349c0a332f510a2c15650a1fa6d6090539cd07db97c8074f616d074f518406f8520306e1b524069910f8068a0226053879fc04c06354048b09aa0455b23902b2e7c002aad2c5029f3d0302364b0c01dbcf080163536b012c9525011ae94c00ddf2a30028e6e6000a0205
  | 8, 1 => 0x36b8da2f36703f89360b263135758c3a353ad8eb351f4ba5351f28e73517af45340a2dc333fa8a6f3380ffa7326090e2321af59831cd2cc231a90883315793512efb36e42ee480802e8161812e5e87332e33970b2dc2dfc42d8fa4172be090c12b7606152b61d0852adb030f2a7f57d22a709c152a4383fa29c1469029bd37e2299e18fb298a64c9292cd5a028f77bf628e43b1e28c93b4a27de871227dc96a02770017727335ae82651bd622629e4ba2603f20d25cf8ed2254a64ef24ebbc0224b741472406283b23771c9922cbe4a5224ab559216a7a5e20fe59dd20413c611fa9e4991f6c42e51f598dcd1d6cc1251c4f9d401b7a5e6c1afe2ed51ab270b8
  | 8, 2 => 0x54faa4b654b439e854acda40547a381d5464510053af9a6d536d36bc52d9dbb35259d3f651e8ca485169f3c25148bef55146eedb4f3dc68f4f23b3f54ddd2f934d654bd94c3413564c197ce34beff0934bda97b44b8bd0864982a83a4881287348729a8747aa86504732c7a1460f732745c4a49d455186bb4518904744bce07c44542e9c4424224d43ef3faf41bedf3841579f7d41063c8740c24e17404f1c0b3ff68f7c3f96d4a93f3c68383ea9d6383e70b6583e27bcf73d421e443ceb48163c82caf53c72e43a3c5548163c1a0eb13b7a38d33b6203c23ac240543ab903833a93fdb63a3de66b39def1f938e1339038b59803378e462f37839df3375cae67
  | 8, 3 => 0x706ee5426ff842d26fdeeb236fbcfbd86f7703606ecdba586e9f6f316def1a866d7021b16ce1db266c7230226c3fb0cc6c2af9786be59fe46bd100ab6ba28d8669f4777369a020e96990f250698745fb694327da689a8b9367c38335670c27f966f0219066a00faf668492776673a3f36633c4bb65a9e554658d4dec6589e6d064fe0ced63e0daa3632f3cb5632cf89862ec7d2c623d59bb61ef8f4561ba2ea6615cecf96123ef47611f4c9560e28372608c27d85fdbcaf95faa0f485f9c88fb5f0070025ec4e5225d9313835d220a4f5ccd19515c99a7b05b642e405ab1743c5a659f515a126cd75843cc1457071c3856f6dacc56d70d6f56cab36256bc14ea
  | 8, 4 => 0x891d8b7388f3d1a288d9bf08887fc317878f7c00873abcfc862c0e7885a5fba6848e7339847d64f584515c6283f51b8583a7510f8338b34d81825f168160916381544ac5814eb243813494a080bf2f298059a252800163fe7fd0a08c7f3218677ee18e567e66cd0b7e29b6107e22d36f7e1902957ddf8e827caee35a7be224367bc5fc4b7b71e4607b0410d47a915ed17a73dcc579fcbc3979eed83c79eac4a4789c2ad678684b4e781bbe88775fe21d77039448769239d87656ba3b7610422375a338447546e97a744b2fc67433b9e77432ac4a74202eff73f2d57473d65445731551ac72973ea3722f1a6071e3484c712eded37124643070efec42709007b3
  | 8, 5 => 0xa7a52599a7325707a69ea38aa637c91aa5e1048ba583c668a54897d8a4df4548a4c972f6a3d2fef5a3bc95ada2bcd0bba2856c09a250b03aa1798e48a0cdf1f59fe86e8d9f7083209e7fde839d99e6009d74f3089d1eedb49c702a6a9a6fb15599601a5b99563c299953801d98a02c339856c76d980b978697a08bf0973ed5bb96bfd52d95dafd7595cf9faa92eddded92e93b1e92b76c1d9292db5692251e76916cbbed90bdf752904481bd8f7e68f48ed83cbc8e8a72468dbb17a38d8d8c8c8d6196138cf9d90f8cf5db518cac0e998c7642ed8c564a1f8c376bfc8c2c63ac8b313f378af104c38aecbbcc8abc432d8a80765f8a59084f8a31c07589b41fc0
  | 8, 6 => 0xc50d2899c4fea445c4724e40c401c7bcc397ce49c35c2706c31a71ffc25b793ec24a4dcbc1c961a3c1a17268c1162fb5c0b1d38bc0847af0beaa9bedbe46a967be447e4cbda79e73bd29a123bc61b383bc493651bbe65413bb73ec4ebb314856baf6b536bac7e909ba5dd02cba193071ba0fad65b94a71c2b917cd8fb91526ddb8fca74cb8d96746b7bcff6cb6b87180b6a9a102b5f3d32ab36f1e86b359fd8cb3294770b2de2e72b29d1a79b1b9b89cb12b8a76afe6373aafb0dd90af18598aaec60e88adb40031ada8e087ac905a35ac0707d9ac03c689abd1ae2faba938e9aba72f48ab8343f3aa8f5ebaa9663719a930dd6fa9167427a854886da8249728
  | 8, 7 => 0xe90c618ae7b46f4be7919837e7484ecae6b6c017e646e807e5b9d19ce5b3348ae548998ee4f1973be48b24f7e3e7eb29e3db6be9e39c45fae2b31bb3e2699555e1daa23be1b418c1e052c65fe02ff8c6dffc3c88dff6d8e6dfdf8bdfdfae7212df7e4a35df632782df39d17bdf2178c2dd5b6bc8dd4e61d9dcdb46dbdcae7700db22e5a3da3e4308da3bba91d8bf007fd8a058a1d85ec19bd7202886d64c5e49d6069045d4950c5cd4029aa7d258d557d220727dd170931fd12c9509d0a58c92cf2bfc21cd8669b3cd087d4bccf611f9cb56f0a8cb4cccc0cb4a5d35c93813c2c8abfc00c8056c20c74fc98cc749d4ecc701aeafc6961c3bc5abd254c541960c
  | 8, 8 => 0xff4ee851fea82cddfdae81a5fcd07d12fb8c9ad2fb7f6cb6faea3f8cfa8ae9a3fa15893bf98187cef9305a69f7e6f7f4f6ba45b7f6b1a46cf65a6128f6201f8df50052a3f4ea3e47f4d53b27f4a87c20f3e99500f2d2750bf2cdd8a2f1c13b9ff16dda4df110d2ecf0fd7c3cf0fa02bdf0cb414af0ca0198f0c94cbff09436cef031a44bf02010b5ee9ef714ee43f5cfee287bffed4cb68ced235708ec49cb77ec02065ceb6e52dfe9ece1f0e9c11186e9b0e5b2e98d012ee955a311
  | 9, 0 => 0xdec9a6b6dac79d07d292fa8ecbc2a3a1be137c31b2f317faa31aba40a11191f49222e770904481bd7b9511f56aa615616992b6f763e0daa35c4f4d0e5c19f364586cdc5d3f2081f13dd5d1c13d421e44343d60ba31caa44b2eaf124019d9378515d5932113753dcd12859ef00542e9eb
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x4251d30040400
  | 6, 0 => 0x600000004244080084a3260180001cc4044030000000ca2024080000000424408000010a20100000000000000100000002122040000000000004000010a09100000000000410100000c010a400000000042440800001080710000109464c030000000002122040000085018800000000000000000c0101093000000000000002000000000000400002128a9000009c05440300000000000000200000004244080000000000008011d300403000000000212204000008505880000000002008080040654c0300
  | 6, 1 => 0x21402200
  | 7, 0 => 0x80000000424400000002c091000000000000004000000000000000000060588000000132801000000000006102000000000000a0000000000000000000000000800006050c200000000001c20800000002104000000000000010000000000002000000b01440000000000184100000000000020000000000002000000001420400000000000000000000000010000000000006000000008020400000000284100000014829000000006909200000000000000400000000000080000000010810000000000002
  | 7, 1 => 0x8a80440000000120388000000000000020000060085200000000900c4000000012054800000010a031000000040440200000008aa1240000000000284100000000090810000005905200000000000000400000000284000000000090820000004806200000000000000a00000004044100000000040820000061081200000000000000400000000000080000000000010000000000005000000301c4000000000000004000000000002000000000e102000002c02a40000000120588000000000000010000000000005
  | 7, 2 => 0xa0000006254800000032a84900000000001210400000ca9804000000041018800000000001081000001000a200000000000000400001894308000000000030810000065402200000000000000800000002104100000000848810000000000005000000000000400000000384100000004201000000000000000000000901c40000001150288000000000000020000000000005000004281c400000000000000000000000b08200000300c120000000202124000000000000018000000000000000000000a104
  | 7, 3 => 0xa0000000000000000000000000000002601220000000031aa4000000000028410000000005081000000010110400000000000000000180214800000000c0710000000048022000000000000000000000004840800000000000200000000021020000000024200000000000000800000000000280000038952000000000000006000000000001400000008488100000310c5200000002081c40000000000384080000000050810000000000002000008621a4000000099410800000022a8490000000600c5200
  | 7, 4 => 0x208200000000e0288000000000050800000004841200000000000000c0000000000018000000000002800000001210200000000000040000000000014000003484900000000000000600000000000040000184434800000000000002000000000000500000030144000000002028800000000000002000000000000000000000242080000085048800000000000002800006150c20000000012124000000000048410000000009082000000584020000000071aa4000000000000000000000000000800000000e104
  | 7, 5 => 0x102c4000000002038800000000c051000000001905200000000b212400000000e424800000032a6010000000620d5200000006280440000000000000140000000030820000000006100000000901c40000000c5424800000001c091000000000000002000000300440000000000000140000232601000000001909200000002c82440000000000000080000024031000000001812200000000020220800001814308000000000000010000000000006000000000000a000000000001400000244a9000000000000001
  | 7, 6 => 0x104414800000018060900000000000e10400000000802040000000000018000000000000000001540a20000000000000000000000000010000030062900000006008520000000002122040000000018410000000000003000000000e10200000000000020000055008800000000000002800000580a2000000007014400000000e414800000000000000000001550920000000208804000000000008408000000004082000003140a200000000000c208000000021440000000348490000000048d5200
  | 7, 7 => 0x10820800000124248000000082201000000045406200000000c00c4000000000000010000000009082000006010d200000000000000a00000000000140000000000028000000012100000000010820800001004048000000000000028000000000005000000000000600000000000140000130091000000031416200000000002c208000010c4348000000180849000000026504200000008aa1240000000000484080000318809000000000084104000000000000400001894308000000024051000000021440200
  | 7, 8 => 0x70804000000000000018000013009100000000000000500000000000040000000018408000000405100000001044020000000000242040000000000008000000080882000000000000400000000000080000012028800000000000000000000000000300000828244000000000210410000000000003000004540e200000004c024400000000042440800000b201100000000000000400000000000080000000058410000002401100000006550c200000000121240000000000000180000000420820000000000002
  | 7, 9 => 0x600001803148000000000000000000000000006000000002420800000994008000000000000028000000085102000000000c20000000000000000000000000000000000000001000000000c2040000181430800000000000000000006550c200000000000000c00000000384080000000000000000000000000000002c02a4000000000000008000002a201000000000012104000000000c200000018543080000000000508100000310c5200000000d21240000000000000000000000000020000000000006
  | 7, 10 => 0x3014400000000e424800000000001081000000550920000000c010a4000000000100408000022a09100000000010910200000000000040000115424800000000000003000000000000200000030044000000000424408000000000001000000580a20000000000000000000000404410000000c849000000000000001000000000000c00000020588000000000808820000016015200000000000000400000164248000000000000028000000000000000002c02440000000000000000000000000028000000000002
  | 7, 11 => 0x8220a400000000001841000000004008100000000c8102000000000000200001953008000000218869000000026504200000008aa124000000000000010000008082900000000000000000000000000080000000000010000000000001000000000000200000c4a18400000000e028800000000000002800000540a200000000021220400000411008000000000050810000004840200000000101c40000000000000000000180609000000000006104000000000000800000150088000000000000000000000000005
  | 7, 12 => 0x6281c40000000000384100000130091000000006909200000000102c4000000000000010000000000000000002601220000000000000000000000008408000000c0b100000000180e2000000000024208000018c4048000000034849000000000000002000000021220400000000000100000000000028000031406200000000001420800000000000100000000050820000000101104000000020220800000000000080000000090810000000000000000000002420400000000000000000000000008000000109102
  | 7, 13 => 0x42804400000001202880000000320910000000000000040000000000002000000001841000000000000000000049092000000042a1240000000000000140000000070820000004802200000002a81c4000000195430800000030a861000000000012100000000000c2040000012424800000030a86100000006010d20000000000000000000104414800000000000000000000000a104000000b01c40000000000000000000200809000000015406200000000000000800000160288000000000000000000000000004
  | 7, 14 => 0x3212400000000002840800000000000200000008952000000000000004000000000001800000000000000000000000060000020804400000000002841000000040b10000000424952000000000004204000004142480000000b2011000000026015200000000021220400000001004080000000000030000036412200000000000000200000120288000000188629000000000000000000002c02a40000000000000040000000000020000000000000000000000000c0000012008800000000084880000000000a104
  | 7, 15 => 0x411008000000000030820000000000000000006aa12400000000000000c00000000b0820000000006102000000020220800000020388000000000000030000000000000000002c02a4000000012058800000002407100000000180a200000000000c204000000e4248000000000000000000000000005000000918a40000000000000080000000090820000000000006000008c98040000000000000100000004031000000000000002000004ca0040000000000000140000082051000000004806200
  | 7, 16 => 0xca80c40000000004044100000000000008000010416200000000d0804000000000000014000000000001000000000e102000008220a400000000004841000000000308000000600c5200000000000000a0000000000010000000000000000003540a200000002c804400000000000000000000000b082000000000000500000011aa4000000000048410000000000003000000380a200000000902c40000000121548000000000070810000000000006000004282c40000000000000140000000000000000000000004
  | 7, 17 => 0x90044000000000008408000032a861000000001815200000000102440000000000000040000024849000000000016104000000000c2040000000000014000000000000800000000000000000000000080000012424800000030086900000000580e20000000c2202400000010040480000000000000280000000000000000060212400000019504880000000000000100000654c0200000004c8244000000000000004000000405100000000181620000000c2a1240000000000000000000318809000000000000005
  | 7, 18 => 0xc4314800000000000000000000080a200000000000000c00000c01008000000004829000000000006100000000021220400000000000000000000000030000041509200000000a81c40000000000000000000024051000000000012102000000000000a0000000038408000000000000000000281220000000c21824000000000018408000000084881000000090920000000000000040000000000018000000009082000000180e200
  | 8, 0 => 0xa00000000000140000000070800000000016100000000001c200000000000840000000008008000000000851000000000024208000000000000c000000000001800000000210000000000000000000000154400000000000002000000000e100000000001420000000000000000000000030800000000006100000000000000a00000003544000000000010800000000101100000000000000a00000000384000000000000010000000104100000000002420800000000184000000000860800000000109100
  | 8, 1 => 0xa000000000001400000000a8800000000109100000000001c20000000000384080000000000010000000000006000000000000a00000000000080000000000010000000000005000000022a200000000001840000000004a8800000000000006000000000c2040000000028400000000000002000000000000400000000000080000000404400000000000000000000000e100000000000000a00000000000040000000010800000000006100000000002c20000000000484080000000848800000000012100
  | 8, 2 => 0xa00000000000000000000090800000000012100000000000000800000000000140000000848800000000101104000000002c2000000000054400000000000002800000000a1000000000000004000000000000800000000908000000000000000000000000008000000001840000000000308000000000c9100000000000420000000004544000000000600800000000085100000000021220000000000484000000000050800000000000004000000002c200000000000840000000006088000000000c4100
  | 8, 3 => 0x200200000000004840800000000000100000000000000000000000000000000040441000000000b0800000000012100000000002c2000000000354400000000000001000000000a102000000001c2000000000000000000000060080000000000000400000002122000000000414400000000001081000000000a1000000000000004000000000000800000000000200000001091020000000192200000000000000800000006a8800000000002100000000002420000000000544000000000070800000000040100
  | 8, 4 => 0xc00000000584000000000010800000000000005000000000000a0000000000000000000000000800000000e100000000000000800000004104000000000000028000000000002000000001c20400000004244000000000050800000000105100000000000000800000000000080000000808800000000000004000000000000a00000002044000000000408800000000000002000000000c20000000000484000000000860800000000040100000000000c20400000000000100000000090800000000000000
  | 8, 5 => 0xc2080000000304400000000000002000000000a100000000020220800000000384000000000000020000000000004000000000000800000000000140000000000010000000101104000000001c20000000000384000000000428800000000000000000000000000800000002544000000000208800000000055100000000000000400000000184000000000030800000000000006000000002420000000003544000000000000010000000055100000000018a20000000000000180000000000000000000000000
  | 8, 6 => 0x10000000002100000000021220000000000184100000000000020000000000002000000000000800000001004080000000070800000000000000000000021220000000004044100000000620800000000000004000000002420000000004344000000000000000000000012102000000000000800000004304000000000030800000000000004000000000000800000000000100000000000028000000002100000000000000800000004044100000000000028000000000002
  | 8, 7 => 0x20020000000000484000000000000000000000015100000000000000a000000004840000000000b082000000001210000000000142040000000000010000000000002800000000e100000000002a2000000000000014000000007080000000000000500000000000040000000038410000000001081000000000610200000000000040000000414400000000064880000000000a100000000021220400000000000180000000030800000000000000000000002420400000000000100000000010800000000000004
  | 8, 8 => 0x800000000000140000000030800000000000002000000000000800000000000100000000070800000000109100000000000000400000000000140000000000010000000000004000000020a20000000000000180000000000010000000000006000000012a20000000000000080000000000020000000006100000000000000400000004344000000000848800000000000002000000002420000000001004000000000000000000000000006000000000000a00000000000140000000000020000000000004
  | 8, 9 => 0x18a20000000000384000000000428800000000016104000000022a200000000001840800000000000200000000551000000000208200000000000000000000000000000000000061040000000000008000000001840000000000308200000000d510000000000000080000000000004000000000002000000000e100000000010220000000000000000000000090800000000016100000000000000800000000184100000000000020000000041100000000000000800000000000000000000000010000000016104
  | 8, 10 => 0x8000000000000400000000000000000000851000000000000000000000002840800000000000200000000000040000000014200000000000840000000000b08000000000d5100000000000420400000000000080000000000020000000002100000000000000000000000184100000000000028000000000004000000000000a000000000000000000008488100000000000020000000000008000000004840000000008488000000000c5100000000000000a00000000000100000000000010000000040100
  | 8, 11 => 0x24200000000005840000000000b0820000000000000000000002a20000000004244000000000000020000000000005000000000c20000000004244080000000000028000000115100000000000000400000003004000000000648800000000000006000000008220000000000484000000000000010000000016104000000000000400000000284000000000070810000000000004000000018820000000000000080000000000010000000012100000000000000400000000584100000000808820000000000002
  | 8, 12 => 0x400000000000100000000848800000000000004000000021220400000000184000000000070820000000000004000000000000c000000000000800000004208200000000000020000000000004000000002840000000000508000000000000000000000000000000000002841000000008488000000000061000000000004200000000002840000000000108000000000000030000000024204000000000001000000000000280000001091000000000212200000000000001400000000b0800000000002100
  | 8, 13 => 0x60000000008408000000062880000000000e100000000002420800000003044000000000208800000000000005000000000c20400000000584000000000070800000000000002000000001c2080000000000014000000000000000000000610000000002082000000000404400000000005081000000000000400000000000040000000018400000000000002000000010c100000000001420800000000000100000000010800000000055100000000010220000000000084080000000868800000000000004
  | 8, 14 => 0x8000000001840000000000508200000000000060000000000008000000000000800000000508200000000000020000000182200000000000000800000000b0800000000040100000000002420800000000000140000000000028000000000005000000001420000000002544000000000010800000000000000000000000000a000000000840000000000000080000000000020000000212200000000003840800000000000300000000000050000000212200000000000000000000000b0800000000002100
  | 8, 15 => 0x14200000000045440000000000308100000000c010000000000242040000000018400000000005080000000000a10400000000000040000000058400000000005082000000000000200000000142040000000000010000000009080000000000e10400000000042000000000000010000000009080000000000000400000000042040000000038410000000000002000000000000200000000000040000000048410000000084880000000000000500000002122040000000000008000000007082000000000a104
  | 8, 16 => 0xa0000000018410000000007080000000000000000000000142000000000100400000000001080000000010d1000000000200200000000025440000000000000000000000c4100000000018a20000000000000140000000000010000000002100000000000000a0000000424400000000009080000000000000600000000000040000000424400000000007081000000000e100000000002420000000000384000000000070820000000105100000000000c20000000000000140000000000020000000085100
  | 8, 17 => 0x1400000000908200000000000060000000082200000000004841000000000b0800000000000005000000000000600000000000100000000000030000000000004000000002420000000000000100000000050800000000000004
  | 9, 0 => 0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000080000000000000000000000004000000000000800000000000100000000000020000000000002000000000000000000000000000000000000020000000000004
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 11 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_126 roots_126 9 s ws hint
  | 1 => checkCutEntry dom_118 roots_118 6 s ws hint
  | 2 => checkCutEntry dom_62 roots_62 7 s ws hint
  | 3 => checkCutEntry dom_54 roots_54 5 s ws hint
  | 4 => checkCutEntry dom_119 roots_119 8 s ws hint
  | 5 => checkCutEntry dom_111 roots_111 7 s ws hint
  | 6 => checkCutEntry dom_103 roots_103 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 51 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_118 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_62 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_54 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_119 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_111 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_103 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_127 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_127 goalM u ys) : RunD dom_127 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_127 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 1 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 0 = true)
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
private theorem z6_48 : ∀ i, 48 ≤ i → i < 59 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 11 48 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 59 → Z 6 i = true := (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48))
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
private theorem z7_448 : ∀ i, 448 ≤ i → i < 464 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 448 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_464 : ∀ i, 464 ≤ i → i < 480 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 464 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_480 : ∀ i, 480 ≤ i → i < 496 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 480 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_496 : ∀ i, 496 ≤ i → i < 512 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 496 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_512 : ∀ i, 512 ≤ i → i < 528 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 512 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_528 : ∀ i, 528 ≤ i → i < 540 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 12 528 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 540 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48)) (range_split (range_split z7_64 z7_80) (range_split z7_96 z7_112))) (range_split (range_split (range_split z7_128 z7_144) (range_split z7_160 z7_176)) (range_split (range_split z7_192 z7_208) (range_split z7_224 (range_split z7_240 z7_256))))) (range_split (range_split (range_split (range_split z7_272 z7_288) (range_split z7_304 z7_320)) (range_split (range_split z7_336 z7_352) (range_split z7_368 z7_384))) (range_split (range_split (range_split z7_400 z7_416) (range_split z7_432 z7_448)) (range_split (range_split z7_464 z7_480) (range_split z7_496 (range_split z7_512 z7_528))))))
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
private theorem z8_304 : ∀ i, 304 ≤ i → i < 320 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 304 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_320 : ∀ i, 320 ≤ i → i < 336 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_336 : ∀ i, 336 ≤ i → i < 352 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_352 : ∀ i, 352 ≤ i → i < 368 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 352 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_368 : ∀ i, 368 ≤ i → i < 384 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 368 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_384 : ∀ i, 384 ≤ i → i < 400 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_400 : ∀ i, 400 ≤ i → i < 416 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 400 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_416 : ∀ i, 416 ≤ i → i < 432 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 416 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_432 : ∀ i, 432 ≤ i → i < 448 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_448 : ∀ i, 448 ≤ i → i < 460 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 12 448 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 460 → Z 8 i = true := (range_split (range_split (range_split (range_split z8_0 (range_split z8_16 z8_32)) (range_split (range_split z8_48 z8_64) (range_split z8_80 z8_96))) (range_split (range_split z8_112 (range_split z8_128 z8_144)) (range_split (range_split z8_160 z8_176) (range_split z8_192 z8_208)))) (range_split (range_split (range_split z8_224 (range_split z8_240 z8_256)) (range_split (range_split z8_272 z8_288) (range_split z8_304 z8_320))) (range_split (range_split (range_split z8_336 z8_352) (range_split z8_368 z8_384)) (range_split (range_split z8_400 z8_416) (range_split z8_432 z8_448)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 32 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_32 : ∀ i, 32 ≤ i → i < 34 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 2 32 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 34 → Z 9 i = true := (range_split z9_0 (range_split z9_16 z9_32))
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

def target (x : Fin 7 → Bool) : Bool := (340282366920900985010525797384269594624 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 1]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [4, 8]⟩, ⟨.and, [4, 1]⟩, ⟨.or, [6, 10]⟩, ⟨.or, [0, 10]⟩, ⟨.and, [2, 12]⟩, ⟨.or, [3, 13]⟩, ⟨.and, [11, 14]⟩, ⟨.or, [5, 15]⟩, ⟨.and, [9, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_100506__k11_aux

theorem PEqualNP.Outside.V_meta_100506__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920900985010525797384269594624 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920900985010525797384269594624 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_100506__k11_aux.upper, PEqualNP.Outside.V_meta_100506__k11_aux.lower⟩
