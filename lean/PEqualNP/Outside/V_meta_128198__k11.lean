import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_128198__k11_aux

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

def dom_7 : Nat := 0xff
def goal_7 : Nat := 0x7676767676767676767676767676767676767676767676767676767676767676
def roots_7 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0]

def dom_26 : Nat := 0x5050505
def goal_26 : Nat := 0x33ccffcc33ccffcc33ccffcc33ccffcc33ccffcc33ccffcc33ccffcc33ccffcc
def roots_26 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_35 : Nat := 0xf0000000f
def goal_35 : Nat := 0xeeeeeeee66666666eeeeeeee66666666eeeeeeee66666666eeeeeeee66666666
def roots_35 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 5 0]

def dom_11 : Nat := 0xf0f
def goal_11 : Nat := 0x7766776677667766776677667766776677667766776677667766776677667766
def roots_11 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0]

def dom_27 : Nat := 0xf0f0f0f
def goal_27 : Nat := 0x3366776633667766336677663366776633667766336677663366776633667766
def roots_27 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_39 : Nat := 0xff000000ff
def goal_39 : Nat := 0xfefefefe76767676fefefefe76767676fefefefe76767676fefefefe76767676
def roots_39 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0]

def dom_51 : Nat := 0xf000f000f000f
def goal_51 : Nat := 0x4444eeee666666664444eeee666666664444eeee666666664444eeee66666666
def roots_51 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_58 : Nat := 0x505050505050505
def goal_58 : Nat := 0xccffcc33ccffcc00ccffcc33ccffcc00ccffcc33ccffcc00ccffcc33ccffcc
def roots_58 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_43 : Nat := 0xf0f00000f0f
def goal_43 : Nat := 0xffeeffee77667766ffeeffee77667766ffeeffee77667766ffeeffee77667766
def roots_43 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_59 : Nat := 0xf0f0f0f0f0f0f0f
def goal_59 : Nat := 0x44ffee336677660044ffee336677660044ffee336677660044ffee33667766
def roots_59 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0x54fffe337677760054fffe337677760054fffe337677760054fffe33767776
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_7
def pairsG : List (Nat × Nat) := [(0, 1), (0, 2), (0, 4), (3, 1), (3, 2), (7, 5), (7, 6)]
def r1sG : List Nat := [0, 0, 0, 3, 3, 7, 7]
def r2sG : List Nat := [1, 2, 4, 1, 2, 5, 6]
def mpG : Nat := 0x7f
def pool6G : List Nat := [7726763671809]
def xsM : List Nat := roots_7.map (· &&& dom_7)
def goalM : Nat := goal_7 &&& dom_7
def NN : Nat → Nat
  | 3 => 4
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xd4bda944c2044c78842da32b1283130f
  | 4, 0 => 0xd4bda944
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xfaf033ccaa0f
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x889d44e166883
  | 4, 0, 0 => 0x1113
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 13
  | 4 => 13
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 8 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3c600fe3c1f
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x36e45b4949b
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 7 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 7 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 6 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 6 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 6 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 6 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 4 0 (NN s)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_7 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_7 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0x2222222222222222222222222222222222222222222222222222222222222222, 1)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_7 == dom_7) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_7 goalM u ys) : RunD dom_7 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_7 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 4 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 4 0 = true)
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
  scr dom_7 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_7 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_7 roots_7 goal_7 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_7 goal_7 := by
    have h0 : isConstB dom_7 goal_7 = false := by decide +kernel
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

end S_7

theorem low_7 : Lower dom_7 roots_7 goal_7 5 := S_7.noCircuit

namespace S_26
def pairsG : List (Nat × Nat) := [(0, 2), (0, 8), (26, 10), (16, 18), (16, 24), (26, 18), (26, 24)]
def r1sG : List Nat := [0, 0, 26, 16, 16, 26, 26]
def r2sG : List Nat := [2, 8, 10, 18, 24, 18, 24]
def mpG : Nat := 0x7f
def pool6G : List Nat := [28699407811074]
def xsM : List Nat := roots_26.map (· &&& dom_26)
def goalM : Nat := goal_26 &&& dom_26
def NN : Nat → Nat
  | 3 => 4
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xe6e92260a96d08a6889112a078668e32
  | 4, 0 => 0x78668e32
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x282d000000202020341400028002804040404
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x229980d166883
  | 4, 0, 0 => 0x883
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 13
  | 4 => 13
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 27 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x1e437f3264
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3d0a5e2b2d
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 7 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 7 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 6 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 6 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 6 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 6 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 4 0 (NN s)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_26 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_26 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_26 == dom_26) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_26 goalM u ys) : RunD dom_26 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_26 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 4 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 4 0 = true)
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
  scr dom_26 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_26 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_26 roots_26 goal_26 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_26 goal_26 := by
    have h0 : isConstB dom_26 goal_26 = false := by decide +kernel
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

end S_26

theorem low_26 : Lower dom_26 roots_26 goal_26 5 := S_26.noCircuit

namespace S_35
def pairsG : List (Nat × Nat) := [(0, 1), (0, 2), (3, 1), (3, 2), (3, 35), (32, 33), (32, 34)]
def r1sG : List Nat := [0, 0, 3, 3, 3, 32, 32]
def r2sG : List Nat := [1, 2, 1, 2, 35, 33, 34]
def mpG : Nat := 0x7f
def pool6G : List Nat := [3311470182657]
def xsM : List Nat := roots_35.map (· &&& dom_35)
def goalM : Nat := goal_35 &&& dom_35
def NN : Nat → Nat
  | 3 => 4
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xa04898756062d9d436d64f1e1f74f149
  | 4, 0 => 0xa0489875
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xc00000000f00000000300000003c0000000ca0000000a00000000f
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x889aa4e166883
  | 4, 0, 0 => 0x1113
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 13
  | 4 => 13
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 36 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x60c670e1f
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x28704b69a8f
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 7 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 7 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 6 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 6 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 6 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 6 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 4 0 (NN s)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_35 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_35 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0x2222222222222222222222222222222222222222222222222222222222222222, 1)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_35 == dom_35) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_35 goalM u ys) : RunD dom_35 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_35 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 4 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 4 0 = true)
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
  scr dom_35 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_35 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_35 roots_35 goal_35 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_35 goal_35 := by
    have h0 : isConstB dom_35 goal_35 = false := by decide +kernel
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

end S_35

theorem low_35 : Lower dom_35 roots_35 goal_35 5 := S_35.noCircuit

def isoMv_11 : List (Nat × Nat) := [(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]
theorem low_11 : Lower dom_11 roots_11 goal_11 5 :=
  lower_iso isoMv_11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_7

namespace S_27
def pairsG : List (Nat × Nat) := [(0, 1), (0, 2), (0, 8), (3, 1), (3, 2), (11, 9), (11, 10), (26, 10), (16, 17), (16, 18), (16, 24), (19, 17), (19, 18), (26, 18), (26, 24), (27, 25)]
def r1sG : List Nat := [0, 0, 0, 3, 3, 11, 11, 26, 16, 16, 16, 19, 19, 26, 26, 27]
def r2sG : List Nat := [1, 2, 8, 1, 2, 9, 10, 10, 17, 18, 24, 17, 18, 18, 24, 25]
def mpG : Nat := 0xffff
def pool6G : List Nat := [29803231117569]
def xsM : List Nat := roots_27.map (· &&& dom_27)
def goalM : Nat := goal_27 &&& dom_27
def NN : Nat → Nat
  | 2 => 2
  | 3 => 2
  | 4 => 6
  | 5 => 6
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xa04273fa3f10ef80
  | 3, 0 => 0xbcae59be5b7cd544
  | 4, 0 => 0xd720a190cb9141e865f1de7153f91fdd09e861d304c059f7
  | 5, 0 => 0xfe59022b9dfa85c57ca810b76a5fbd6e551e2d114dec4760
  | 6, 0 => 0x9d277db1
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f000ff0f0303f000f00f000300a0a0a0a3030303f0a0b0ac0c0c0c
  | 0, 1 => 0xf000ff0f0000f0c0f0cc000c00
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x122102
  | 3, 0, 0 => 0x43234033
  | 4, 0, 0 => 0x703b4a32b465324a98347503465034
  | 5, 0, 0 => 0xa5324a50325a503b50a03b4a95035a50835
  | 6, 0, 0 => 0xa5034
  | _, _, _ => 0
def stateW : Nat → Nat
  | 2 => 12
  | 3 => 16
  | 4 => 20
  | 5 => 24
  | 6 => 20
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 28 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xff9fff87e0e0e08098780707f8f8f8f8
  | 0, 1 => 0x1f1fff80f8f8e0e0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xff1bff2dc4e4c4248929cd2dcd2d32d2
  | 0, 1 => 0x3b1bff00f6f600c0
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 16 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 16 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 12 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 12 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 12 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 12 then wireAt i else 0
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
  | 4 => 16
  | 5 => 19
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xf27bfa63d8d7dd0cc977260e9d277db19bd897729ad1e5af99175d7386753f2083be0b9f74592a755c3427f91935ddc717b7505c07df52b506d8a0f2051e18b6
  | 5, 0 => 0xe0c836d4dfc18511de06fcd5c60a764cb685cbe29d824dfa9d277db17ce430df6a603d985ca6efbe3aa712f839a0613537e5d8f9256ff9442543baa61a9db4f61327a5fb0650cdc405d02eb9
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x2100851010000106101061000a101
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 20 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x2cea95163440
  | 5, 0 => 0x19bcded9e6f67b6
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_26 roots_26 5 s ws hint
  | 1 => checkCutEntry dom_11 roots_11 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 3 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_27 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_26 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_11 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_27 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_27 goalM u ys) : RunD dom_27 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_27 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 2 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 2 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 6 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 6 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 6 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 6 0 = true)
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
  scr dom_27 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_27 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_27 roots_27 goal_27 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_27 goal_27 := by
    have h0 : isConstB dom_27 goal_27 = false := by decide +kernel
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

end S_27

theorem low_27 : Lower dom_27 roots_27 goal_27 7 := S_27.noCircuit

theorem low_39 : Lower dom_39 roots_39 goal_39 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf0000000f0, 0, 4)] (by decide +kernel) (by decide +kernel) low_35

namespace S_51
def pairsG : List (Nat × Nat) := [(0, 1), (0, 2), (3, 1), (3, 2), (3, 35), (16, 17), (16, 18), (19, 17), (49, 17), (19, 18), (32, 33), (32, 34), (49, 33), (51, 35), (48, 50), (51, 50)]
def r1sG : List Nat := [0, 0, 3, 3, 3, 16, 16, 19, 49, 19, 32, 32, 49, 51, 48, 51]
def r2sG : List Nat := [1, 2, 1, 2, 35, 17, 18, 17, 17, 18, 33, 34, 33, 35, 50, 50]
def mpG : Nat := 0xffff
def pool6G : List Nat := [56294992052481]
def xsM : List Nat := roots_51.map (· &&& dom_51)
def goalM : Nat := goal_51 &&& dom_51
def NN : Nat → Nat
  | 4 => 19
  | 5 => 13
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xd57ca0a7c68e4ed4c5df4773bb6dfca6b2508c7eb18ccb36983bd00a97fb2e1095e2481f919da5498a71200f7316d6a06d8279ea53d06fe250add61541107ce12ce8441f29f3e54e23965c87
  | 5, 0 => 0xe49a92e5dbda296ecc3cd03aa20b34f19e9958d19e4f78d67edf20c857b2db942e5ade292368236318e3986409463f3009277e36
  | 6, 0 => 0x29c5ac2a
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x3000300030003f0000000f000f00000000f000fa000a000a000af000f00000000f0005000f0005c000c000c000c5000500050005
  | 0, 1 => 0xa000af000f00050005e000e000e000e8000800080008e000e000c000c50005000f000fa000a00000000f0000000f0000
  | 0, 2 => 0xe000e00000000f000f000a000af000f000c000cc000c00000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x1a16449202948a20441a00747202444048f47202041982441a1ac442c8944048a4411274410e54304854188244188204
  | 4, 0, 1 => 0x40520444c244404054
  | 5, 0, 0 => 0x111a0245020244a01012150680900a01a08741a03022c8680914680918a343424500d01020d01225468090aa3404875
  | 6, 0, 0 => 0x1a0244
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 24
  | 5 => 29
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 52 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x5d63f3ff02ffb39cfd00ffe3a29c4c63
  | 0, 1 => 0x29cfd63b39ca29cb39c4effb100f3e0
  | 0, 2 => 0xb100ff9cff9ca000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x15a5c3ef03ef35b5fc10cbeaea5aca4a
  | 0, 1 => 0x1a5fe5affff2010fe5acbef3410c3e0
  | 0, 2 => 0xfc10fdb5fe5ae810
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 16 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 16 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 20 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 20 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 20 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 20 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 5 0) :: stateWiresD n (ids >>> 5)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 5 0) :: stateWiresS n (ids >>> 5)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 6 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 19
  | 5 => 11
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xfd265194f4282c9de93708cee48ad369b6e75c00ad55f646abe3b9dd9251d7796e05d360564b80b04b11d4504ac3dd843bb626923b26845029c5ac2a2677d96b1f36c27516da80370d830ce7
  | 5, 0 => 0xdc4a32a19c3a668198af604077ee626874635c274b5405dd4ae3d7b6459eb59a4213af5929c5ac2a26366b08
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x841000210080100000000a10006100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 20 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0xd821591270a688
  | 5, 0 => 0x92492492
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_35 roots_35 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 3 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_51 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_35 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_51 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_51 goalM u ys) : RunD dom_51 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_51 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 19 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 3 16 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 19 → Z 4 i = true := (range_split z4_0 z4_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 13 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 13 0 = true)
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
  scr dom_51 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_51 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_51 roots_51 goal_51 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_51 goal_51 := by
    have h0 : isConstB dom_51 goal_51 = false := by decide +kernel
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

end S_51

theorem low_51 : Lower dom_51 roots_51 goal_51 7 := S_51.noCircuit

theorem low_58 : Lower dom_58 roots_58 goal_58 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x505050500000000, 24, 56)] (by decide +kernel) (by decide +kernel) low_26

def isoMv_43 : List (Nat × Nat) := [(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]
theorem low_43 : Lower dom_43 roots_43 goal_43 6 :=
  lower_iso isoMv_43 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_39

namespace S_59
def pairsG : List (Nat × Nat) := [(0, 1), (0, 2), (0, 8), (3, 1), (3, 2), (3, 35), (11, 9), (11, 10), (26, 10), (11, 43), (16, 17), (16, 18), (16, 24), (19, 17), (49, 17), (19, 18), (26, 18), (26, 24), (56, 24), (27, 25), (57, 25), (32, 33), (32, 34), (32, 40), (49, 33), (51, 35), (56, 40), (57, 41), (58, 42), (59, 43), (48, 50), (51, 50), (58, 50)]
def r1sG : List Nat := [0, 0, 0, 3, 3, 3, 11, 11, 26, 11, 16, 16, 16, 19, 49, 19, 26, 26, 56, 27, 57, 32, 32, 32, 49, 51, 56, 57, 58, 59, 48, 51, 58]
def r2sG : List Nat := [1, 2, 8, 1, 2, 35, 9, 10, 10, 43, 17, 18, 24, 17, 17, 18, 18, 24, 24, 25, 25, 33, 34, 40, 33, 35, 40, 41, 42, 43, 50, 50, 50]
def mpG : Nat := 0x1ffffffff
def pool6G : List Nat := [65125579030785]
def xsM : List Nat := roots_59.map (· &&& dom_59)
def goalM : Nat := goal_59 &&& dom_59
def NN : Nat → Nat
  | 4 => 43
  | 5 => 524
  | 6 => 862
  | 7 => 255
  | 8 => 23
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xfd50e534f31f47e1ecf3b952eccff1c7eb7e3294e81e0f6ede6998d0d4c9874cbc57c278bb6513c8b81e1a0eb61ef066b1494682aa3f3021a24d6bc0a18670c89b70c39c983c3ac4982d21558e57c8cd89b60b5a78d9644d73b9e36a716924fd7021271c6c3bacd26b70ce3c6516ce265ca67610596463c1565e09f851f120aa5030f58e4f6b230a4f5df1133a945c113a70ebf52fec8e862d618b692c2c187b23a4bab31b1f200b191016c4
  | 5, 0 => 0x18ad95441868d71418649d08186400851837bf6c1829f31a18251c8b17f726d017f1411c1783cae4177a3e3f1586e04b14b9c0bf14ac74b413d7eb601382dfff131569c712ef3eaa1266466c122bc54b11c6e29e1160c44310763bb70fff2b5f0ff92a3e0fdf52880fda7bf90fbb76210f67d8e00f6302510e945d130e00a1180d79f72c0cfbefcb0c8b1a5f0b1a5a8a0aca48cc09fe4acd09de46fb09de11b709dc04fa08c5676f08928fd5078c684d07283ac206f7557b06ada57b05f106f405c1327b05672cc304e50b5704bc57ab0495ef14048ca72a0426e89e0424358503e46a2703a56a2002bd46e802b6be69024c026b01eeb3a0014c49210071de43
  | 5, 1 => 0x358b616734d66d6c345f779033b4a30632fc8a7b31ddcfcd311ab29730be6dec30a7f7a12ef2bbf72ed6b0932ed29d192ebb0ad02e2e873d2df829ae2dbdb06f2d355c8f2d0c5c352c30095b2ba190392ade17bb2ad9412c2aca8e3e29dc9d9e297df84e27e2e43827dbddb22794a457277d0b0e271f8c4f2703718826fcc07c26086dd72603974825d19ee525630f4d2556f806253302ff2500938e24c354db23e8ae7723b245ca2373db4a235afbed22f158b2221f5aa521dce188214375d92135967d2059a4d31fcb90de1d98020d1d4add011d4606721d012ff31c8628611bf534511b7ef29e1b3f35031ac899b61a5c8a2f19f05a7e193babf8191016c4
  | 5, 2 => 0x58fda0bc5823747557d4b19056cefdd3565ba1e756207b3554d22cdd544c65c6537dd215535af14d52f21bb65214789551ed40ca51ea61185139b43c510d8b90501e999f4f6891984f5e96a54f2d2c7e4f1965554ee71cfd4e9c150c4e332b754ce1788a4bd16da74b1344044add740648b4f0bc4898614847a640c146a325d6467f6b8545b1a7b14586913d45825f7f4452e93d43a85031434cb97142f69a2242d055c04232dbc642273ca4415627ee4147ddc040230c713fec94e23f8207b23f41f3253efa745b3e9b20b73e770f8d3e1db2853df6086e3c7233dc3c659e643bdd0d003b8013553b14195c39c576d33984d1b1388be142362a508035c88df3
  | 5, 3 => 0x7bfc4f597b99f5c87b08b2f77a7e28507a6ae83d7a467e2179fdbad2778e40047683894475a2dd0d75a047fc754c2218751ae2a3743577ca73ccd82173c80192731eab4072fab7e172ddd15c7225a9bf71addf60714f3938714145b7705d18b1704288986ff0b2a16e8425a96dae87966ca15ddc6c2781cf6acf39d16ab5f1f66ab1241c6a5d5bd869ae7bc5698a83ac6796317e672246296700164266e992c16698394666513983664d23446587b1f4649bfab06392bff46349d854632549bc61670c9160f731a86031ef1f5ede0c0b5ebbf7565dbed4485d31dabe5cca211e5c19f5f75bff0a965bfa34075bc7c98c5bc50b625ade325359bdeb0d5982160d
  | 5, 4 => 0x9a64b7509a5fbc629a1516479a05dd43993cdc3298b886039856cadc9764aa559729956f970986f396bff234967ed0209604300f95d62fee9516e5ea95120f5b934e51a19304d2949233dd0f91df1ca89129e4c89087b6fa9058d82290559c038e9ffe1c8e417a818e2f28b08dbef4008d4a75628cd058438c33368a8c01d3f88b2c14488ab3d7c38a369e2689764c398901be7b8900ba2288bf2a0488adf51a8851b3cc87ab5b7187a684e28751798186dd499086641f4b866065fc86321d8385deddb884c9e117849d6f15841d242a832a985e8309d6178238ad3982015bcf81f9ba7a81ed04d781e82e4881090ac47e66ad9d7e646b9c7cca7d7c7c1c1734
  | 5, 5 => 0xb85f676cb7df5b58b7b168bab7799cccb70aa7aab6cbc3f9b3ae718cb38aaf79b34c1c3eb314eb49b2bb693fb2631f7ab26012d2b1f12296b1ec4c07b19a155bb19414d3b164697db0c90cb5b06101c1affdd7a1af538366af4eacd7aeb06a86ad348aa5ad09196bac19a21eab80abefa9776cf0a74b81f8a5d70979a5d13df0a5a8333ba535270aa4956703a4568309a42d9094a3ea4700a31f468aa3124aaea2fc90cda2aa20a4a244a026a1fd20bfa1a18f55a19eb31ca175875ea11020d2a0e18c5ba0b022349f9f67889ed1f5da9e1bddab9dd476c09d2649df9d2300ef9d21ec309caf8c629c350fab9c0be2779bf3f3bc9bc6b1279b9468cf9b70c39c
  | 5, 6 => 0xd74f9fb7d744aa82d71b1414d6adb01bd58add31d4962a07d3097e0fd279f5d3d1ac0a86d179a51dd1772ce9d1054acfd1007440d0e8e7d3d0df655fd0716e2bd06dc084cea7064cce803170cc8f1d24cc3555cecbf02763ca26a961c9b5d3f5c8cb6083c85ae89bc7e357efc7c2251cc72a9f8ec7298acfc668085bc6658efdc5ccc3cdc5bd496bc550ff7dc54c5e82c4746411c402ace9c3de512ec3c8efe5c330d516c3108c62c30c2e0cc2fa363fc16c48f4c0e1523fc0832e53bfa31973bf54d18dbea75994bd716084bc936ea7bb9a4057bb775d2abb72869bbb6dd76dbaa804e9ba8508b0ba01a7ccb9943194b981f610b966cb47b89e98abb888739c
  | 5, 7 => 0xf9e1d677f9ce14b4f9b6653df8da19fff8cf7e42f86c0897f720e2fbf52b45f6f45b78e6f4184262f3ebb1dbf2f99154f2540d21f223f341f1e696e9f1d8c3c9f17066b3f12adc51f11e3007f0a6cb25f01ae4f4eff938cbef7972f9ef576c76ef5295e7ef3dd67feed2c783ee66cd8aee4bfeeeede3b835ed182b01ec55326debe7ad06ea2b7afde9d395b1e92b2b80e82b9a85e81089abe7120322e6efee6de67874c5e65b2bfce5b37c8be2ffad77e28d0865e28aaa97e1a09820e1813b6be01c1248ded070afdebdc8d0de54724cde4913b2de3f5774ddb500b3dd1d5d4edd020db5dca606dcdc36cd79dbe0ed8cd978bfe1d95b2205d8af1fcad7c05570
  | 5, 8 => 0xff106b4cfedc19a9fe80e184fe0663f2fd72ac35fd4790a6fd1909bcfd0535fdfbeb1576faf8f4effab68c9bfa2e04d9
  | 6, 0 => 0x15c67bfb15560e071524e27914dd00e3146df2b714691c281440a44b13e1e8cd13d9b161134e83c4124ef9f6124e5c661230c03911e183be11cc8e37118953db1117a4031113eb581112cd74109d1cc610848eec107d266a0f92c8ef0ebc3a320eac57730e924f590e7f4e9b0e572a460d9ff5990d8d2e140d595f530d37a9a00d327f610c41fa1f0c3d23900b8ddc340b3acfd20abdb1d80a91ce750a4f965b0a21b2010a0ed7b90a0a754a09e2202309c2408808ebf7d208d23aaf06ada57b05d4d86f059807420551f826053ff4f804d4520b04618c3e03e01d62038420d20327629f02b6be690294f83d01f6454201bbb1ff014a1dd7010424bb005be59c
  | 6, 1 => 0x271f8c4f271ab5c026cba46526b43f0926af687a269efcc72658a77f25ea48ac259d59b72518b7492500938e24a5054e2431a96223c5c6802367cd802328e33723181aae22fa574822abc02421bff5e321bb1f5421b99f9d21013bc4207e6375206cfb8b20576c8a2035e75e1ff21fe41f7fe7f21f30f4751ef3b3ce1ed941491ec37e3d1eb258871e9259a21e8d83131d9cf4b11d70b7a61d5c6bec1d3543331d012ff31cf39efd1c2b91e01bffb3f01bfaf8f51b9345891b74ee211b25cea61b0edbf71a9cc4fc1a97ee6d1a74fa571a1f8be819f0e4f619de084b192b552818da662218d0f23418469cef1832f9c4182f5a9a1746c2af16f75cbe15ccc0cc
  | 6, 2 => 0x3e48b9c53db6d7b23d8a7e9e3d8952543d63839a3d223f5f3d1fc4d43d1d08663ce8ec653cb40ec83caa79a53c55fb053c2bb8c83b303f923a70954b3a65af6939e3e82b39ce784a39ad80d4389496bb37f6128937f02343374c325e374717d83678605a359822ed353b3e69350faa3434d5a15433c8943e3396f5bd332a7f1f32ff06fb32e6bf9c329a2e7431a80ded304eb64730146a7a2fd9cc532f0479462eed953e2ed6b0932e8c7e662e4d6e412dec53182cf0728d2cd0167b2c9b4f842ba2c2622b5d14a12b0bc35a2ae0f4322adffb522aa15e862a91b36c29e43b7329771a272959bc7728fd76b8281d0f6f27af993727905a7527882bf827816a08
  | 6, 3 => 0x507fbe90507ae801506ec6e6506806c9501d4c7a5000fdb34ffc27244f71fcbc4f5e96a54ee71cfd4e2d804f4de0f03c4d92854a4cdd79ff4cdbb2ce4c6505174c6215484c2c72734c0a56644bec47d64bbefc3b4b7e46c84b2ab4b24b25f2fc4abd3e7a4aa888d14a78d4c149e0933549878691493dea1848f1e29248d073e048b9f726486d7fa7482e020b4812293a47c8a56447bac8e747b56ecb47401065472e27cb471dcf6b46d06b6c462120fb4586913d44cf829843a85031434decc543306c314303ad6642e51f034259243d41f2b24a4181dcde41663a04414c79f7411f3e6f40e3c692408481e23fdbfbbe3f9ebccc3f95b07a3f7028553ec76f31
  | 6, 4 => 0x5ede0c0b5ed4fa5a5e8ecf905e3673335e326b695e0d4bc15df439375dc28d0b5dc0a5215d9b55405d404ae25d079d835cf7d03f5cca211e5c97c29a5be3ad045b85ae605b836c5f5b794efd5b361aaa5b08402e5ade58fd5ab9b0615a7ab85e5a6eed885a3a40425a2ff33f5a1c09195a093e05599bc7cd5913a4aa58e06fef58550ce0583b280657e81ba457e81b3157a937375788c580576afdaa576a8ab25740aed3573cfb2e56acd101568b887c560120ba55de4e64559943a4557525f455685cdc544c78bc5447a22d5402d66253547831535455375305155752f21bb652daea2452d4f05d52b701de529efff9514e6cb350f1bb7450b95ac15094a61f
  | 6, 5 => 0x707b5190707312527042889870270211700841176fd2d0f36f43ce7a6eecf4856e76d6a36e5a87dc6e553c8d6e2441e56d484a056d1a475d6d0f4baa6cb1906a6c9dab936c3a7a656c14712e6c131de46ba5a7ac6b26dd0e6ae2f22c6ab63ec16a6d37696a5d5bd86a18fb8869e39a5d69c41e3a69902f93690212fa68b5455b6872a02167bb090266e98495669ed06c668c46c966878c346687703a667079e86635d6ce65f7640e6587b1f46578a331650b2cf964fdc56c64ecc98964b71dab63b3b5ef63aaa43e63508bcf6303636d626757bd623b2fef6233790d61d22e4b6186d271606827d55fddea125f5524415f48742a5f0c324c5efc45c85ef1b2fd
  | 6, 6 => 0x823c0f118225c3c88221c22b81ecc77b818e49718130fb4080c3c22a801cb57b7fe956937fe38c407f7aec977f7616087e8912dd7e6bca487e6600e87e0ef7797ddfcf827c8eb9107c1c17347c03ec477bf4df697be68fba7b6127ac7b3c0d3e7b360c1d7b32f6e17af858007ae63b8d7a9628b97a511c1779babc89799dbe5f79202cf978ff942178a3b3ab7826856477f98e5677c2245f77beef8377b90f2c774eaa58760343f4751af3967518e6d974e512a574dc8c607456b7067361c401731b10697317d14d72ff9194725bed0971fa0dc271f0fc1171ba33bc71addf60719455f5716ee3db714cbd84712441c8711590ac70eb220a70ce731b70bb6c2f
  | 6, 7 => 0x9588391f9560084d9524ff31951aa72494f292159497983a948e53489462ba9d944cfcf793cbbcd9936e16ed9338f292933760fb92ce6ccd927046749239a25b91e6ed579179771f91715b769092f2bc9054c1e3903d756d901295a08fff02ad8f6d99ee8f58c91d8ed918198dc92af98d3d30338c744d608c2f180a8c01d3f88b8e71108b6eb3528b6c71518b42871b8b22dd288b1e06998ad8582e8ad510e38a975eb08a96d33e8a76490089ceed6c8996c1818995157d898578358917c269884b3ab0883e11d2882d64ee87fbd7d687a84ae3877dd2958745a78086ae57a286a23d8c867c16e28678605c85ccaa0184e5d0f28442188583f3f8f183522d7f
  | 6, 8 => 0xa9d88a6fa9b3f16ca94d7985a9450e6ca932ea4da8680696a8430b18a7a6549fa72c52f1a6739f0ba61cb440a60b8ae6a576a76fa53a9580a50258b2a4c1b390a42f900ba3e7da8ba3e303fca36d9922a312becba2aa20a4a2a54a15a1c8e1caa178a9e5a10b33ada0c84346a082ad08a07d4f9aa07b4c54a0134f4b9fa2c8f09f4be43c9f007a3d9e97ad4e9e3d16699dd476c09dcfa0319d9f07469d66a6939d4a8a389d45b3a99d4433f29d3fa14d9ccc103a9c5794769c1f488e9be46bea9b7e4eb39b0fa9be9a64b7509a6273a9994e7791994c3590990630b9987ac0ab98739ed0975e1a3c968ddf079653187f9607701d95e4b29c95dfbc93958d0fae
  | 6, 9 => 0xbdfa0956bde482a3bdcc1a04bdaedf40bd54a05cbd4829d1bd0f59a3bcf141aabce1ce48bbf11a4cbb066b54ba02d736b9e556a2b92ec065b91f1de1b913e6a9b8ee492bb87176ffb81e5a69b7d428e0b6d6d500b6b88f14b6b3b885b690e62fb63d7b65b62c944eb627fae1b627bdbfb61a55e5b5b89507b49efd4fb43e3cc5b3b99276b34c1c3eb33fba71b334bc0cb2e322a0b1e007b5b17ddaa4b1591820b0c9d09db0c56063b0a88797b091a38fb06bbdeab06035a9b0249487afef603daefed914aee0181aae341e43ae16ef78adec85d2ad6f30f1ad32a242ac961488abf6d5b3abf4661aab8a8bc5ab3fec30ab2c082aaabee991aa7ed504aa7d7eaf
  | 6, 10 => 0xcf36939bcf26247bcedbb03fced6d9b0cecf0dfdcd4b8f6acd430eaccd225519cc965a53cc4a31becc303492cc0d623ccb49dafecb37a47dcaf02a97ca4a10ecca1aedeac9ace7e6c96cb3b5c967dd26c9530818c951fe45c91f74fac8d99479c85d4f38c756d7d6c73bec75c73715e6c72a9f8ec72311b3c701ed41c6d5942dc6d3aed9c67390e9c6681df5c5cddd7ac5aa7e8dc5a11094c589b53bc50c237ac4faccecc4f235f2c47b5521c45c9427c4472eebc329394fc319ef88c29d1b22c24164b4c16c48f4c14110b2c139becbc06b7d82c041011fc00f0ebcbffb0bf5bff9fabcbfddce8dbfc8c3cabefa30b4bef48c7ebed8811abe677f8ebdfaae7b
  | 6, 11 => 0xe0f80baee095c14ee07908abe0679121e01b62bfdfe30ab0dfe1b766dfd679badfb5ac10df182a23df09ba00df0656dbdf04e371dee45933de98e0a3de1d426cde1ab33bddf761f2ddaa9eb3dd5835e3dd53badddceac13fdcac4e7fdc9d171edc5dbeb2dc2d8da2dc1ae5c0dbde4e93dbc0176adba1b3fadb4acbd3da669169da5625b6d9f91b31d95b2205d9564b76d8cadf37d8966b95d83bbce2d6ba81aed64d0b76d6440d53d635f13fd5a23982d59ca082d5770f4ad51d509fd50a11cad4eb5da4d4b0696dd4962a07d45d1269d3f53553d3f4055ad3ca6918d2d3135dd2a393dcd2557792d23cf821d1bbcd2dd0faf1a8d0514e22cfd8dc8fcf4dad23
  | 6, 12 => 0xf3950a62f3387e0ff2d4bbe0f2b8d6b8f223f341f1bdb5b0f17066b3f16eff62f15b8343f006c2f6efc85036efc4e80aefb47e92efa8af33ef498f59eeec5856eedfdc92eed2c783ee762d9ced758f18ed386197ed369c59ed182b01eceec67beccaeb5fecc45cd5ec10d047ebf51ee6ebb26d4ceba196f5eb8c7f3deb87a8aeeb7e8e9ceb57be99ea899a93ea16ae72e9a14d7be9733117e91b4221e9123070e829219ae8283fe8e8255088e8200fe9e8075f5be778ff23e711370ae5cdca2fe5a7ca1ce54eb28fe5457644e46d66c5e45d3440e45355bde44043abe3f24c45e3671ea8e3529604e3374a6fe2cb21e3e2457025e22964c1e181f863e1813b6b
  | 6, 13 => 0xffea3b20fe947567fe32bd06fe302834fdd207b7fda1cc95fd58e846fd5411b7fcd1e059fccc447dfc141f36fbe2aa0dfaf6a147fad1cafffa6f5757f8daae39f8d513adf8158896f810b207f637d331f61500dbf5dea34cf589827bf55e3373f5155268f4f0bd3bf4bda032f49f2e25f43d9c01f43a2d60
  | 7, 0 => 0x3794ccb334996d143483af6e3416765831a80ded31591f8f2f4793972dd9fd012d67b4132c72e1272c4877812b7939922b0bc35a29dfe9032837c6d327a96b3425f3c55f2476f5f6245bffc021c98ad12169762d21649f9e2094c3431f67255c1f65d2121ef85bda1dfc70dc1c2b91e01bc5544f1a053ebc19da406218da662217d2f667163fe2eb15ba0beb15862d3b134e83c41230c0391227ae880fd568ce0eb3e30d0e5af45c0e310d2b0deeed580d6ebd470cc750e90bd6e5ff0bbf8ee70b865eda093102920921fd800911589f090c821008ebf7d207e169e406a72c5f0657c985058c315d0489176f0458878d029e0a340259b6e90239403800591830
  | 7, 1 => 0x795292f677597b31766ca3b67493c4e0734caeea727426a76d7f33c86d558b646d380ad06b26dd0e69e39a5d6993399b696d0a136895ca256890f3966790f0f3670c46a4669ed06c64a55690641c84cb63526a75634d93e663191220629c355a613f3a00608556705edd3ff35e119dbf5dd032dd5cf4d2525bafac8c5af908cd5a1cbe715a1c091958550ce056c9611c56c48a8d54a8fd2553660379518fca9751272aee5122545f5096e820505612b14faa48a44bc13e3c49a5ccad495a244b47e1077644c40fa44442ab3143e5a6ea4117d9d83e9b48293e7591563e70bac73de9876c3d5622633cd82c633c55fb053bc27ef03a63065a385ec8e537b9a1d8
  | 7, 2 => 0xbf94ae4dbf8fd7bebf67a6ecbefa30b4be913716bb78fa15ba1a343fb9cc79abb9a07a9fb735e428b6097297b5495204b45d1aefb1857134adb9122bad958a07ac2d6267abc163c1a967b509a7d41196a60b8ae6a576a76fa477e773a332f468a30732c0a25b8bc3a1738f4da15648f7a10c80aea01711039e27559d9d6962a09d1f6fec9bc0aa16997946b996a54a32961dd6119552906e93cbbcd9925c6e2e92590b099257979f91eb94d190a66f0b903d756d8fff02ad8f8041d08f12cb988ef468288d65df398cfcd7c28cf801338be91fc38b8e7110883e11d28747e9818616d16282fcbece81729c49809e43987f60166a7d6da2187bd9fea57bb00366
  | 7, 3 => 0xff7f26a1ff11b069fe78a72afe6c860cfdd207b7fd804ef7f87a1212f87470a8f76bf9e9f6a95330f637d331f61500dbf5abd86bf1098be0f0dd32ccf06fbc94efa8af33ee82f3c0ee6432c6ec490353ead40492eab7ce76eab2f7e7ea1dd9a0ea01995be987dfbbe8c92918e7ec2142e4fac21be444800be3671ea8e2ff063ee22964c1e021f484de07883cddc13115dd53badddd36efa1dceac13fdcc9ce55dc502ae6d9921e6cd7f7b97cd7bb76b2d5fe7452d50c53cbd3d117a3d23793b9d0c36bd4cf7e460ecdef792acdeaa29bcc7e0956cba80f32cb321019ca6f9eefca1aedeac9193029c72c658fc6c04e3ec1c86a5bc1a9de74c0b515ec
  | 8, 0 => 0xff13f26aebb17d13e4fac21bdf9b2bafdd329d31cf7e460ebc640ccdbc5f363ebb341e12b5f0be62a967b5099d544d899374a8b29113e54390a66f0b7d6da2187407ca1a6ecbae435bafac8c3d562263104786800f0260ba0d6ebd47
  | 9, 0 => 0xf0260ba
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0f0f00000505f000f000f000f00c0c0c0c0c0c0c0ca0a05050a0a0505f0f0f0f00000000f0f00000f0f0000f0a0b0a0f0a0b0a303030303030303
  | 0, 1 => 0x90909090909090900f000f000f000ff0e0f0e0f0e0f0ec0808080c080808f0a00000f0a0000b0a0b0a0b0a0b0a00000000f0f0f0f005000500050005
  | 0, 2 => 0xc090c090c090c09f0f0f0f00000707f0f0f0f00000404f0a00050f0a0005a0a0a0a0a0a0a0af0f0f0f04040404f0a0f0a0f0a0f0a0000f0f00000f0f
  | 0, 3 => 0xc0c08080c0c080800000000b0b0b0bb0b0b0b0b0b0b0b30203020302030200000000f0f0a0ac0c03030c0c0303f0f00050f0f0005f0a0a0a0f0a0a0a
  | 0, 4 => 0xf0f000004040000f0f0f0f00050505f0f0f0f00000303f0a0f0f00000505f0a0f0a0f0a0b0a505050505050505005040500050405f0a0f0a04000400
  | 0, 5 => 0xf080f080f080f08f0f0f0f0a0a0a0af000f0c0f000f0cf0e0f0e00000000f0f0f0f0c0c0303f0a0b0a00000000f0a0f0a00000500306030603060306
  | 0, 6 => 0xf0f0f0f00040004f0f04040f0f0404f0f0f0f03030303f0f00000c0c0000f0f00000f0f000ff0f0e0e00000000f000f0a0f000f0a0000f0a00000f0a
  | 0, 7 => 0xf0f0a0a0f0f0a0af0a0f0e0f0a0f0ef0f00000f030000808080808080808101010101010101f0a0f0a00000000f020f020f020f02f0a0f080f0a0f08
  | 0, 8 => 0xf0f0f0f0c0c0808000040400000404404040404040404f0f0f0c0000000000000000f0a0f0af0f0f0f00050005307030703070307e0e0e0e0e0e0e0e
  | 0, 9 => 0xf0f0f0a0f0f0f0a0000f0f00000c0cf0f08080f0f0808f0f0c0c00000000f0f03030f0f0303000050500000505c080c080c080c08f0f00040f0f0004
  | 0, 10 => 0xf0b00000f0b0000c0c00000c0c0000000030300000303a0a0b0b0a0a0b0b80d080d080d080da080a080a080a08f0e00000f0e0000e0e0a0a0e0e0a0a
  | 0, 11 => 0xf0f00000f00f0b0f0b0000000000000000f0f0f0af0f0f0f0c0c0000303000003030000001000100010001f0f0c0c0f0f0c0c0050f0f00050f0f
  | 0, 12 => 0x700070007000700000000f0f0e0ef0f00000f0000000000a0a00000a0af0c0f0c0f0c0f0cf0f00000f0c0000a0b0a0b0a0b0a0bf0f0f0f04040000
  | 0, 13 => 0xf000f0e0f000f0eb0b0b0b00000000f0f0f0f00050000f000b000f000b00f0f0a0a00000000f0f00000f0f0303f000f000f000300f0f00000f0f0005
  | 0, 14 => 0xf0f0f0a00000000f0a03020f0a0302303070703030707a0a08080a0a0808f0f0a0a0f000a00005000000050000f0003000f000300f0f0f0f0b0b0b0b
  | 0, 15 => 0xf030f030f030f0300000000f0e0f0ef0a08080f0a0808f0f00010f0f0001f0f0f0f0c0c0c0cf0f00000f0a0000f0f0f0f00010001f0f0f0f00000005
  | 1, 0 => 0xf0003000f00030000f0f00000f0af0f00000f0f000c202020202020202f0f0e0e0f0f0e0ea0e0a0e0a0e0a0ea0a00000a0a0000f0c0a080f0c0a08
  | 1, 1 => 0xf0f0c0ce0e00000e0e0000f0f0b0b0f0f0b0bf000f040f000f040000f0e00000f0e00f0005000f0005f0f0f0f0f0f0a0a00d000d000d000d
  | 1, 2 => 0xa0a0a0a0b0b0b0bf0a0f020f0a0f02000000500000005f0f0b0b00000000f0f0f080f0f0f08f0800000f080000f0f00000f0f0101f0a0f0a0c080c08
  | 1, 3 => 0xf0f0f0c500050005000500c0d0c0d0c0d0c0d0040004000400040000f0f00000e0e003000300030003f0f0f0e0f0f0f0e505040405050404
  | 1, 4 => 0x5050500050505f0f00000f0f0003000000000000505f0f0f0f000001010000f0f00000f0cf0f0f0f00000003f0f0a0a0c0c0808a0f0a0a0a0f0a0a
  | 1, 5 => 0xf0b0f0b0f0b0f0b000070700000707c0c0c0c0c0c0808b0b0a0a0b0b0a0a101050501010505f0f00000e0e0000a0a0a0a0a0f0a0f504050405040504
  | 1, 6 => 0xf0f0f0f0f000f00f0e0f0a0f0e0f0af0f0f0f0f0a0f0af0f0f0f0f0c0f0c0000000000500050000000000f000ff0f01010f0f0101a020a020a020a02
  | 1, 7 => 0x303f0f0f000f0f0f00f0a0f000f0a0f00f0f0f030f0f0f03f0f0f0f0f0e0f0ef0f0f0f0f0f0000d0d0c0c0d0d0c0cf0e0c0c0f0e0c0c
  | 1, 8 => 0x30303030000c0c00000c0cc0c0c0c0c080c08f0f0f0c0f0f0f0c0000e0e00000e0ef0f0f0f0e0e0e0e303020203030202f000f050f000f05
  | 1, 9 => 0xf0f0f0f0f0f0f0af0f00030f0f0003c0c0c0c0c000c00c0c0c0c0c0c0c00e0e0e0e0e000e0000000000000000f000010100000101f0f0f0f0f030f03
  | 1, 10 => 0x300000003f0a0c080f0a0c08e0e0e0e0e0a0e0af0f0f0f01010101303030303000300b0b03030b0b0303f0f0f0f0c080c08f0f0f0f0f0f0303
  | 1, 11 => 0xf0f0c080f0f0c08c0c0c080c0c0c08f0c0f080f0c0f08a0a02020a0a0202f0f0f0f0f0f0c0c0000000000c000cf010f010f010f01505000005050000
  | 1, 12 => 0xe0e0c0c0e0e0c0cf040f040f040f04404000004040000a0a0e0e0a0a0e0ec0c0d0d0c0c0d0df0f02020f0f0202f0f0f0f0f0f0f00f0f0f0f00030003
  | 1, 13 => 0xf0f0f0f0f0f0f0c000000001010101000000000030003f0f0f0f0f0f0e0e3030303030f030ff0f0c0c0f0f0c00b0b00000b0b0000c0c0e0e0c0c0e0e
  | 1, 14 => 0x101030301010303c0c0c0c0c0f0c0ff000f000f030f03f0f0c0c0f000c00f000f030f000f03
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x30b1d1c40211001b403111a13403191805403021713416021105415021105403140513412110510403020f0e4030d0b0c4030b0a004020105094070205084070605044030201004
  | 4, 0, 1 => 0x12110b05412021100425061a13402241105403022300407021105403061a2240205081b403060f104030200214020100094021120054071105104030604004030d0b1f40211051e4
  | 4, 0, 2 => 0x2b061a13402012a00407110b05412020508402112905407021100403020d0c403021328412271105426110b0540211001e4
  | 5, 0, 0 => 0x113a0b1300503390513105033805131053702060513503360211055353406130052506130010503330605225320205130e50302111d1c50331051330503022f1300503110b050c52e030b0508503022d130050d2c0b05135
  | 5, 0, 1 => 0x440206130050b061300095020613004354219110513503020d111f503020d1341507021106055030211401f5073f021105503023e051353a061300105030b2f05135033d061300503023c3b0e50702060513503020113005
  | 5, 0, 2 => 0x11130010095030d0b49135120205220e50348110513503020d180550b0605134350302391d00547030211055000211051b44202053c08542020522085030211054650311053c305031105223053702051308503020545085
  | 5, 0, 3 => 0x42110b05135035111053c5033413000e50351110522503022f50055034f0b053c5034f0b05225033411130050305130e4e5031105134e511051310435034d02110054c4b0605135070211054a54202111300513000e10095
  | 5, 0, 4 => 0x20d491309503592f56135030d0513585035711130050319053c08503190522085030211054a51202061300503065622555420605131050302110554503021105535034d110b055030613003050302055208500030201004
  | 5, 0, 5 => 0x3023c0008503022200085113a05133056002060522542051308105030605225f5030211051d5025e1113005021105135d55c02051308500030605044020613001e503510613005034b11135b5030b05135a503191113005
  | 5, 0, 6 => 0x3051367105060513300950206051366503650513085030b053c085030b052208503110010645193a0605135030263492250302182f055022c051308512270605135036206052250311053c1055c02062200503021105615
  | 5, 0, 7 => 0x211051d6e5033f110010519110513095193a05130856d02051308503026c130053f6b0211005036a060522503190b051350365062200503110b1300551113a0513503026913005250206130052506561355503681105135
  | 5, 0, 8 => 0x30211057550363491310503110b051f503021174005030d0b1300503730211055023a1300085031905137254c02062200503130008105027113000950302111f005700302110554c020513085036f05131053f02113a005
  | 5, 0, 9 => 0x30211491d57b03630b13542020605135037a111300503403c0e1050333060513503110b05745033f020d49579020605135066e130010578021105135770206130053a0b05130850302760513502633a4913503021150005
  | 5, 0, 10 => 0x302117d0550302060f3b54202051308503021118005030271052250311051330505130810095037c11051350211051f09525590656135032d05221052e031100105423f021105502113a1d00503111d0010512021105455
  | 5, 0, 11 => 0x2e03020d49503027f131c5020605137e503340622005030605224e5033f19110550302110064503061a135550334051308507020613005031906051350339130010506220010095120205130e50d0b0513095034d0205085
  | 5, 0, 12 => 0x4c4b0613005034b06225b503026f05135033f02110052e420211055030205820850311130058503190513085035911567455c0211053c55c021105225073f06058150311054510503063c3b1050302801105503630b05225
  | 5, 0, 13 => 0x22c0613005030b0513085030211004a503021d840e5038302111f503311300105031105521052c511105135070605814a503050810645120605221050302130008500120211054250205130e5030d180b05525021105135
  | 5, 0, 14 => 0x3051387105033f0d0b055070302110550359061a1350302111d0053f023a050854c0205220e5033f0508105036a0605135633a0b0513503110b054a5030b06220053f6b02050852e0319110550311051386503850605135
  | 5, 0, 15 => 0x3028c051350302381300503025005085031105138b5034d11055650305138a105030205740858903021100503110b051d5030213008852c1105131050302051f08503022d052250322000e10503113c0010503112200105
  | 5, 1, 0 => 0x30263901350211051d095020613008f53a0b0613005035956130850383068e3c502111d6e0050302061d1c5038d021105503020d493c503020d49225037a0513085021106051b53f0211051b50211054a09503023913005
  | 5, 1, 1 => 0x393920513503021805085113a1300105421906051352e030d0b055350302111d5070205130e5030d514913507021105135420211053c54202110522505220e10095039106051352e0305081053702110513570030211005
  | 5, 1, 2 => 0x42190513085110b051343542020613005033f060504503023113005034806051350302050864503330613005110b1300095030b051395502111300435030605223059402061300503027613005033405220e5032f0513105
  | 5, 1, 3 => 0x33f02050850348051308503021105985030206050f50359385613503051358085020d3a49135030d4913105020605221e5420b060513503510605225030211059750302961300506051310435031911053c503191105225
  | 5, 1, 4 => 0x420b05130850311180b00503190613005034d11051057b030d0b1350302113c005030205138754211051310507060522105030605044a5038306567454202130008503570613005030271220050311130030500070211054
  | 5, 1, 5 => 0x3029d139c5030205084a503511113005034f0b130053a06051330503021300675025e0613005030605139b50302055308503110b053c5020605135d52502060522503117d0b05502056e130e5030249139a503990b05135
  | 5, 1, 6 => 0x3026313415030613005f5030211050c5033f110b0056b0213000e503053c0810503052208105110513300950302051d085034b02010550368060513519113a051350319130008503021149455035902111f512060513105
  | 5, 1, 7 => 0x302060f4353406051355111051309525060513105030b1300085030206400f503620613005035106403c5031113001058903020508519060513095030b05131c5030263111f5030d0b053c5030d0b0522503229e00105
  | 5, 1, 8 => 0x6b0211051f53f02110009503061d8410519051308095030681004a5035911563c503591156225160206051351502060513503630b491350205130e8f5021105138f50383061f8150306051a135030205a0085020605139f5
  | 5, 1, 9 => 0xa20206051353a05130810502130008095033311051357902110513502113a051f5037a0613005030239051d503110b1d0050311051f1053f0211054357702111300503020d491355c022f051357802060513503a10211055
  | 5, 1, 10 => 0x20d2c49135038d021100532020613005037c060513503060513a350302110a0050b05130809502051308435026349130950d3a0b05135020613001b50311057410542021105135070206052252e03110b00503110530645
  | 5, 1, 11 => 0x3110b05455032d130010503051308305020605131e5030211058250319110513512021106055030211450057b0302111d5030b05139a502111d000950311053c58503110522585423f0205085a4020605135033f1105305
  | 5, 1, 12 => 0x351051308503110b05a75033e0513105033f190508503020d9013503a606051350302115200503115613555120206220050706051310503180b0508503021105a55021105137e50302053c085032f13001050003061a134
  | 5, 1, 13 => 0x33f0b0508503021105a9503021300875030605138655c02111300512270605225033f02000852e4202050852e031105305031105135f503630b13005030b9d05135030613004e503110b0552503021105a8525020605135
  | 5, 1, 14 => 0x30d0b051352c110b0513503139e00105030211ac0050365111300503021105ab52e03511105503110b3c00503110b220056b0211054a50305130810502710513095026e13000e503aa0613005030211051f5022c1113005
  | 5, 1, 15 => 0x3021d000850302af131c5034b0201005030605138b5630b0513095020605228f55c0206403c503021105ae52e03190508503021105ad502113a054a5031105104a5036a05130e503062200105036a1105135030249135a5
  | 5, 2, 0 => 0x30b13001c5030211b0005770205130850222000e0954c0213000e50205130e1b52e0302000854c02111300502113a051d50311051d105030201050053f020508095
  | 6, 0, 0 => 0x20605133b096b5037a11051360302060513986000605221009503020605139c6b4030206052260302110513b3603021300840e60302068e052260003022f1300503020640054565902113a0513603020605971360365060513b26035911051310603b1020605136
  | 6, 0, 1 => 0x302110513556030211063c00603021106220067b350206051360302af11051360306051384106037f061300106030205130e4a60003340605225034d0605131060393022f0513603021105134a603029d05130860302110513086033f0206050860007020605135
  | 6, 0, 2 => 0x3110b06053c6035902061f13603110b0605226033f021140056000311051358503110b05130066b0206051300603020d060552603020513089c603b8110b051360263113a05136b703061300106030205130e55603631105131060302060522a860302b61105136
  | 6, 0, 3 => 0x594c020613006033f0211054963503020605226bb030211051360305133c0e106030513220e106023a060513006033f060522106ba7b02061300603060513001060302051d130e6034b06130010600033f0211055030211051d136030206b905226033f020d11056
  | 6, 0, 4 => 0x3be022f05136030206403c00603020640220060003310513105ba030205130863503026306136b403060513106000302bd130050003020513085030206051f2265c0206400513603020d051308689030205130e6030240051308603bc0206130060302061d00846
  | 6, 0, 5 => 0x21105130009603060522104a603020650053c60302065005226030263061f136ba03020622006020d2c06051360302c0060513600030211054a542030206051360003020622005030205491308603020613001c60302060513bf60359060556226000302139e005
  | 6, 0, 6 => 0x7b03026306226350302111300602113a0613006030211053c1060302110522106031106130010600030b0605225be020613000960302637f05136b7033306051360365064005136030206408e3c60311051310306020513000e096b5033f02110562e03020605086
  | 6, 0, 7 => 0x311053c1050003110522105420302051308603590656133c6035906561322603020605c5136c44c0206051360302060513c36b503020513086c2030205130e600030211051d57b033406130067b030605134e60302060513c1635030213000e60333060513b26
  | 6, 0, 8 => 0x3830206052262e030211054960359021105136008903021105503a102060513635030605131066b0206051f1363f020613000960302110b1300603590205229e60306130010c66030205133b0e603021105133b62e03020d11056000305220e105113a0b0605136
  | 6, 0, 9 => 0x3060513741060302060513c9600023a061300500030613001050336020605226030640130010603020d0649136030290060513603020640491360003110b13005b5036506051360306051f13106006b020613005c80302060513603021105139560302064013c76
  | 6, 0, 10 => 0x38d0206130060003590656225ba02060513c767b03630613106030263110552600020605138f503020605cc136034d021106056030206cb051364202110605136c203aa0605136034f02060522611060513100967b0306052210603020522450e60302060513ca6
  | 6, 0, 11 => 0x3330206051360302061345006000213000e09500113a0513105836b02060513603ce020605136030605561355600021113000957b0302061d13602061d13000967b03020d11136034b0206130067b030240130e60302061300b2603650605cd136030206051d3b6
  | 6, 0, 12 => 0x6400513100960319110605136034f02111300603be02111300600110b05130950002110513435b7030605135f6d00302061300603830605131060311180b05136033f02110500603590605221060399021105136cf03020605136420211051308603020605135a6
  | 6, 0, 13 => 0x3020605224a603830206403c65c020605130060334064005136030206053c086034f110b05136027f06051309603022f920513603020513000860302060513a564f6b02060513603020605d21360042020605135d1030206051360003330605135b703110513106
  | 6, 0, 14 => 0xd403020605136033f0213000e603020605225563503027f06136033f0211130064f023a0605136594c0205130e6b703650613006594c02110513603026305491360334060513c760302060513d360302110513306ba7b0205130e60302061352006ba7b021105136
  | 6, 0, 15 => 0x3020d11053c603020d11052260359022f05136030206d5051360365060513006030240053c0e603024005220e64b0206051309600420205130850003110513305020605139a0960206056e1300603190206051360302060513a8603191105130860363060522106
  | 6, 1, 0 => 0x3020605a913603021105493c60302110549226000311180b05503c4020613006030211051d0060302061300c6600031906051353f6b021106056ba030205220e67b030206133b6030211d60513603be0206403c603021105131c6030206051d226033f110b05136
  | 6, 1, 1 => 0x30206051f1367b350206130060302af1113006000351110513500034f0b051353f02113a0605603061300841060319020513086030d5111051360003020513675b4036506051362e030211050064f0211051309659020613000960302111300086be02110513096
  | 6, 1, 2 => 0x3021106051f6033f0211051f600030656135550302060513ab603020d061300603020622d800603020605134166b020605134a603110b05130864f770206051360302060513d7603020640130067b033405130e67b03341105136030263114913603027f05139a6
  | 6, 1, 3 => 0x33f021100503020649130060302111d1300603060513104a6023a06051308625020605135560311051310c6603023905130060302d90605136020605220009603060513081064c020605130060302632f05136000319051308503020605225b6030206ac13006
  | 6, 1, 4 => 0x33f110b055030b060549136006b0205130e50393020605136026306130009603022f05561362e030213000e6350302062200603060513105560302060513ae6030d0b060513603020605ad1363f0205130e0960302060513da603021d13000e6030b064005136
  | 6, 1, 5 => 0xb5030206130064402630605136020d113a051360003110513105030206053c3b6005c02061300503020605223b6c4020605130960306051d13106030d1105131060003021300085034005130e106031140051310603020b0513086000305229e10500030605135f5
  | 6, 1, 6 => 0x2e031106051060002066e13005db030206130067b030213000e67b030211130060383020605136036a02060513602113a054913603021113005b600030b051308503020613b0006035902060522603110549131060302117f0513600030263491350211051308096
  | 6, 1, 7 => 0x7b03110b051360302061300c1600036a06051350302110513b2603021105139a60336020605136034b02710513600030605814a50003650613005000302403c0e503833f0211056020d060513096b5030b06051360302637f1300603020613dc00603022f0513676
  | 6, 1, 8 => 0x3020513450e6060513001009603021105de1361202060522456003f0211050950206054913096034b0205130e6000302111d005034b0605135563503020640136034b02110513603022f0613006036a060513c76033f0211180560302dd06051360302051308726
  | 6, 1, 9 => 0xe103020613006c203060513106000205130809503590213000e60334060513006034f3f0211056035906405613603590211130063503061300106e003020605136030206401f136073f020605136002e03021100503df021105136030206cd13006b503110513106
  | 6, 1, 10 => 0x3be0205130860359110b051360003023913005030605133b10600020622000952559020605136004c020613005470302060513600020605131b5030605e4131060302060513466b4030206cd136030206e30513603e2020613006002e03110b055c803020613006
  | 6, 1, 11 => 0x302060513b36b703060522106034b0605135b6032d051310c660302119d0513603be020622006034d020613006b70365110513607020605134a603020522000e6030211053c0060302110522006b403340605136034f0205130860302060522e563502060513c76
  | 6, 1, 12 => 0x3c402110513603020605134a66b026306051360302110513c66ba7b0206052260306052245106033f02051308603590206403c603022f0513106030206055413603021105139c60003021105455000302063c3b50302631113006b5037a0605136030206403c3b6
  | 6, 1, 13 => 0x30206051355603021106054a6033f0211054a6590205130e0960302133c000e603021322000e6834c020605136590211051309600032d0513105033f020622006033f0211050860302e606052260302af0605136594c02060522603021156130060363110b05136
  | 6, 1, 14 => 0x30205130ec760302110513c760006130010095b4030206130060012020605225030206051d1367b0306401310603020d110513603594b06051360302068e13006030b0605130062e034f02110562e03be0211056ba7b026306136035902110574600032f0513105
  | 6, 1, 15 => 0x311060522106030513000e106030206e9130060306e8051310603110513001067b03027f06136030206e713006027f061300096be02060522096030211054913603021106051d6bb0302060513603026306403c6030206d213006033f0605810060302060561136
  | 6, 2, 0 => 0x5c0211051357b030206139a600033f020508503020613d8006890302110605689033f02110560003630b0513503020640563c67b0334060522602631105130960302061300d360003340613005030613001064602113a051300600030605134e5031106053c106
  | 6, 2, 1 => 0x3ea020605136020d2c1105136420302110513600030222000e5000302113c005000302112200503021113001c60302061d220060302110b053c60302110b0522603110b06130067b033463061360306052210c663f6b0206130064b02061300096b403620605136
  | 6, 2, 2 => 0x383068e05136030640053c1060306400522106000365110513503020d05491360003110b053c50003110b0522503020640051d6db030205130e6db030211051360206051d6e1367b033f02110562e0302110508600034b06135b5033f06130010603aa064005136
  | 6, 2, 3 => 0xec03020605136030206137400603021105cd13603020622005b6037302060513603027f060522603021105c513603590656130067b030205130860302060513eb60359060513c6603020605133b6000306052210503020605e41360302061f130067003020605136
  | 6, 2, 4 => 0x302060522b2603020605229a60306130010556e1030211051360302111300106033f06051f81600030b061300503593f0211056113a06051310603022d0513c6602110613000964c020605135560302060513956030206501300603020605137567b03020622006
  | 6, 2, 5 => 0x313000e1050003111300105035902051308603020622003b603061d1300106120206051345603020d1149136000205220e09500033f0681005004c0205130e503021190051360302114049136002e030205085110b060513096034b0206052260211060513436
  | 6, 2, 6 => 0x2503020605136c4440206051360206051f13096038302061300603020513840e6034f0211053c6034f02110522603590206220060302117f1300603be0211053c6034d0205130e603be0211052262e030613001060302060513ed60003022d051350002113a13005
  | 6, 2, 7 => 0x34b021113006037f06051310642020605130860302060513ee60311060513306030205229e0060302b811051360302710513006030206403c106034b0271130067b03020d06136b703021113006020640130009603022f0549136033f02631105600113a0b05135
  | 6, 2, 8 => 0x306403c1050003020d49135034f020613006cf0302110513603021105135a603833f06058160302061300646033f0205220e67b03061300106000206051343503026305130860302110513006b703650605226b703110b05136034b0213000e60399020605136
  | 6, 2, 9 => 0x302060522c66d103021105136001105131009503020605229860302060513676034b060513106b40302110513603020556130860302800605136022c6306051360306051310b26030605139a1060302f00605136ef0302060513603026306220062e03590211056
  | 6, 2, 10 => 0x33f0206130065902060522096030211053c08603021105220860302e606051360359023805136030206051d84600034d0211055030206562200603590656137465c020605133c65c02060513226004202110513503c402060522603060513451060005130e10095
  | 6, 2, 11 => 0x3190211051362e0302631105603020d06053c603020d0605226034b0613005b6033f02110600600030605133054f02113a05136be02113a051360383020605746034f110513106035906130010600033411051350319060513086830206051309603bc020605136
  | 6, 2, 12 => 0x3020613004a6035106400513600031911051354f02060513096030206130008603f10206051360306052200106038302061f136030206054922659020605138f603060513521063f6b0205130e60302d606051360302060522c76001202060513503020605131c6
  | 6, 2, 13 => 0x5c020605225030211051f136000302053c0850003020522085030b0605130860363061300106030206130055635030205130e635030211051360302af061300602630605220964c02630605136030d51060513603835906561360302630613c76033f110513106
  | 6, 2, 14 => 0x7030206051368332020605136c203340605136033f0605814a600030211130050302061d1300603020d11130060359110556136030211051341603024013000e603594b06130064f770211051360302114013006000302229e00500030271130050302051f130e6
  | 6, 2, 15 => 0x302f2060513603110b400513603021149130063f02110605096030211061d006db030206052267b030205220e602113a0513086030211500513603020513740e60306133c00106ba030213000e603061322001060311051308106ba030211130060003110510645
  | 6, 3, 0 => 0x34d06055613603110b0549136020d3a0605136003f6b021105503022f0513006030d0605131067b03026311136ba7b02064013603064005131062e03021106006030206f305136890302061300600036506052250003110b05135030d110b051360025020605135
  | 6, 3, 1 => 0x2e0305130e10602060513550960302390613006b5030211130063f020605131b60302051308106003f02113a055023a06054913600033f11051052e03110b0605603020605cd2260306054913106020605134a096000302061d84502060513080960306051310c76
  | 6, 3, 2 => 0xb7033f02110560003051308105030206401d00602061d6e1300603830205130e6038d02060513600030211051f5e1030206052260383021105136030206220010603020d0b0513603590205220e6630605131009603020d06403c603590211053c60359021105226
  | 6, 3, 3 => 0x21105491309603df020605136000302115005503020613003b60003062200105b50306051310600030d0b05135700302061300603020605de1360206051d13096020d11051309600023a0513085c203020613006034b020605136024005130e096b503110b05136
  | 6, 3, 4 => 0x32f060513106b70302062200600037a110513503026311053c60302631105226034f02110513603590206130060359065613556b7030205130867b0305130e10603027f06220067b031105131067b03340640136d003020605136350302061d1360302110605456
  | 6, 3, 5 => 0x302069d051367b036a06051360302062245006002e0311051050302060522006030605cd1310603021105563c60302110556226034b020622006030205139e0060302060513f460306051310c3600035911561350302bd0513006
  | 7, 0, 0 => 0x30206051381007005902060513096e1b70302060513700030206133c0060003020613220060003021105130860003020656130060003c4020605136000302060513c6603835902060513789033f020605137b703020605cd1370003026306130067b03be020605137030211060549137ba0302110605137
  | 7, 0, 1 => 0x3593f02060513703027f060513007000263060513096002e030205130e60003060513001060000033f0211055000302060549136000302060513c76ba03020640051370003020d0605136000302060522d8603020605130010700030206400513603020d064005137b503021106051377b033f020605137
  | 7, 0, 2 => 0x359020605135570003022f0605136033f0263060513700000365060513503be020605133c703be02060513227b4b70302060513700db03020605136007b030205130e6007b03021105136034b0206051300700000302062200500b503020605136b7030206051300700005c020605135000003020513085
  | 7, 0, 3 => 0x3026311051360003027f06130060003be02060522600034d020605136000003061300105c27b030206051370000020605220952e035902060513703021106051300700e1030206051360003020613001060003590205130e600035902110513600030206138100600002e0302110550003020605cd136
  | 7, 0, 4 => 0x30206e7051360000060513100957b030263060513700b403020605136030206408e05137ba030206051300700030205133c0e60003020513220e600033f02060522600030206051300600030211055613600034b0206130060302064005130072e030263060513700b7030206130067b0359020605137
  | 7, 0, 5 => 0xb7033f02060513700030206401300600030206051f1360359020605133c703590206051322700350302060513600033f0605131060000030205220e50000030211053c50000030211052250003110b0605136035902630605137003f6b020605136000302110613006000003340605135000306051310646
  | 7, 0, 6 => 0x305130e105000003110513105034f021106051370000033f06058150302630605133c7030263060513227030206051300847007b030263061360003021105131060000030b0605135000211060513096000302065005136007b0302060522600ba03020613006000003020613005000359060556136
  | 7, 0, 7 => 0x359065613503021106051308700030263060522600034f020605136007b0306051310603be02064005137033f0211060513700b703021105136000206400513096000383020605136000359020605226038302064005137002e030605131060302060556133c7030206055613227000002113a05135
  | 7, 0, 8 => 0x30205229e57b030211060513703020605133c1070302060513221070003630605131060003020605135560003020605134a6000302060513086b7035902060513735030206051300700030206130084600033f02110605600035906051310600033f020605136033f02064005137000302060556226
  | 7, 0, 9 => 0x2060513000967b0302064005137035902110605137002e030211060560089030206051360302630605139a700030211054913600030605133c10600ba030205130e600030605132210600ba0302110513600000302110513500030206051d1360003020d11051360003024005130e6000302114005136
  | 7, 0, 10 => 0xb703020605226033f020605130070003590206051360359020640051370003020605133b60000030605221050302064005133b703026306051352700c20302060513603be02060513007c2030206400513700350302061300603c4590206051370003020605221067b0302060513c7700b503021105136
  | 7, 0, 11 => 0x3021106053c60003021106052260003020513000e6000302110513006030206051d13007000002061300095007b03020640136db0359020605137030206400556137ba0302630605137000003022f0513503020d630605137030263064005137000302060522456db7b0302060513703c402630605137
  | 7, 0, 12 => 0xb47b0302060513700ba030206052260000030206052250003020640053c600030206400522600000302bd051357b0302060513007b70302060513b270302060513005b700033f02061300600594c02060513600ba7b020605136033f0206051f1372e030206051300700b7030605131060003be020613006
  | 7, 0, 13 => 0x34f3f020605137000003110b05135002e030206130060302064005131070000030213000e5000003021113005003f02060513096000302061d13006000302110b05136000306051310c6603833f020605137007b033406051360359020605130070002113a060513600031106051310600be02060513096
  | 7, 0, 14 => 0x211051309500034b020605136000302060513b260003020605139a60000030206403c5b4030263060513703020605133c007030206051322007b70302064005137007b030206130060302060556130070003020613005b60003027f0605136000003060513105030263060513007000306400513106
  | 7, 0, 15 => 0x33f0205130e600033f02110513600b70365060513603020d1106051370003020605220060302110640051372e03be020605137b5b703020605137035902060513747033f020605134a700034f0211051360003590206130060003be02110513600030206051345600000205130e095
  | 8, 0, 0 => 0x3020605132260302060556136030263060513603590206051367b030206051362e0302060513600030205130e50003021105135033f02060513603be020605136000206051309500030206130050302060513006ba0302060513600030206051350302064005136
  | 8, 0, 1 => 0x302110605136b703020605136000306051310503020605131060302060513816000302060522503020605133c6
  | 9, 0, 0 => 0x3020605135
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 36
  | 5 => 44
  | 6 => 52
  | 7 => 60
  | 8 => 52
  | 9 => 44
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 60 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 8 0) :: stateWires n (ids >>> 8)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfffa2003cf07c0f03641747f0abf8e007fffa20007fc7ff4037e3fc7f04df45c07
  | 0, 1 => 0x73765f7fb0f83f0ff7e3fc7f1b20ba3f8df8ff0802bc738be000177ffe40e01c07
  | 0, 2 => 0xf975dffffffd1001fffe88001bfffe107558c717c7ffdd04037e3fc7f000e002ff
  | 0, 3 => 0xd905d1fc00022fbfddff9fdfe0d1440000005dffc6cbae841ffffffa0fbf1fe3f8
  | 0, 4 => 0xff8ba0807ffd1701fffe8800fbff44007df8ff1fc5539c741c81c0380fbf174100
  | 0, 5 => 0xdf0fd1fc7fff38be2783e07f1bf144000fffff083efc5100037e2880000d144000
  | 0, 6 => 0xfffa20007fc7ff403ffe8b80fff1fe100ff8ffe9fffc510002783e07f0000002f8
  | 0, 7 => 0xff8ffffc6fc7f8fe3fe3eba00a208a2f822720e03efc5100027a3e8781bf1fe3f8
  | 0, 8 => 0xfffff1fc00000000220060201ff1440000005d1fc7ffd1701c9be8b80fbb1be3f8
  | 0, 9 => 0xff8ffffc003800be3fe3ffff1ff144000fffffe8380380001f641747f1ff1ffd00
  | 0, 10 => 0xff8ffe806c82e840001c0000eabf8e2ff71745f7faa8628be37e3fc201bb1be3f8
  | 0, 11 => 0x7001607ffd1000000177ff1ffffe100268a2e0010380701ffe3ffff040e01eff
  | 0, 12 => 0x20f02e038002effe3fe3e8200000002f8df0fd1fc7fc7f8401d7f1fdfffff74100
  | 0, 13 => 0x9e0f81fc3bfd10003ffe8b8013c1f03c0ff8a20007fc7ff41e783e0201ff1ffd07
  | 0, 14 => 0xff8a20006fc7f84009be8b80eab18e2f8ff8fa1e0100007002783e0201fffcfeff
  | 0, 15 => 0xbeffafe38002e8fe37e3fc7f1fffffd07fffff1fc7fc7f8403ffe8b80ffff44007
  | 1, 0 => 0x61f07e03803800be3fe3ffa7009104000ff8ffffc2ac638be15631c001be1fa3f8
  | 1, 1 => 0x5dffc6ec6f8403ffffffff3c1f03c00000017c30f83f01ffffffff0c2e0bc3f
  | 1, 2 => 0x558c7f7fefc7f8f0001c0000ffff44000ff8ffffc6f87e8403fe3ffa0fbf1fe3f8
  | 1, 3 => 0x5dffc4501c0403e5d77ffe000000000070017c10781701ffe3ffff154071d00
  | 1, 4 => 0x20700e03ffc7ff41c0000000ffff440070070017c7ffd1001ffe3fc7f0eb18fef8
  | 1, 5 => 0xffffffff80380001f641747f0ef1cfef822720e03ffc7f84015631fdff14070100
  | 1, 6 => 0xffffa1e06fc7f8fe3ffffc7f1ffffe3f800000e0380002f0fffffffa0e291842c0
  | 1, 7 => 0x3ffc7fff037e3fc781ffffffc7fffff1fc7fffff403ec1f7ff1bf1fe3f8
  | 1, 8 => 0xe03800000be3641747f1ff1ffff80000017c7ffff8fe09a28b8013cff03c7
  | 1, 9 => 0xfffffffc7fffff41f64160781b20ba3c0dd8da1e00000000fc01c0000fffff5fc7
  | 1, 10 => 0x700003efc7f8fe37637c7f1fff45c0726fa20003bff3f01fffffc7f1fffffd07
  | 1, 11 => 0xff8ffffc6c82e8fe37c3f47f0ab18e000fffffffc0000280e2f9fe3f8f54071d00
  | 1, 12 => 0xdd8df1fc4f07c0f0220060200ab18e2f8d975d1ffffc7ff403ffffff81fff45c07
  | 1, 13 => 0xfffffffc00000701c0000380ffffffff826fa7e1fffc7fff01de39f801b20ba3f8
  | 1, 14 => 0x44e41c07d905dfffcf07c7f1ffe3e87813cff03c7
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfff001db0f2784f13e483176414d86596fff001107007ff0005f7cecda0dbe744d
  | 0, 1 => 0x1343091270d87b0effffffffe22000220000f3a000bef9d9b4003ffbbfc0418812
  | 0, 2 => 0x190001d07ff800fffffc00764005e7412159c3334fff862ec87f7cefda3fe003ff
  | 0, 3 => 0xf100c51000079d1345f7cecda0dbe744d000ffe24f3686213780bff8242b3e7669
  | 0, 4 => 0xe000c4007ff862edbffc004da3fe003b61fdf3b36f531e665ba08313243fa003a0
  | 0, 5 => 0x1f4f09f27ffe199a47dbc27edffe00220fff0c5368be8008807f400749cdfffc5f
  | 0, 6 => 0xfff0c5197417ff64bfffcecdbc0018800e00ffe0dfed8008807f7c27da3fa003ed
  | 0, 7 => 0xf59fff348fff9dfff803ce80022000220024308020fe8008807b7cef9a3e9e77e4
  | 0, 8 => 0xfff0c51004100064ba0831325fec00220000f3ae6fff8628cb9bfff8bffb79effb
  | 0, 9 => 0xffdffff68ff800ecbc43ffc41f2400220e6dffe2685300065864000741c05ffc12
  | 0, 10 => 0xf3a007000620001b40009a2fb8666df120c5190a8600983803ff801eb39ee69
  | 0, 11 => 0x1ff001f20fe800880003ffb9bffe18a20000f3a00000000003e4bfff65ffe18bff
  | 0, 12 => 0xe0b0f60d8007ff76f803c20002b200269ff6fcdfb7007e60005670ccd3ffe18a20
  | 0, 13 => 0x1fff09ff8be800883ffc314402c9e1244f59001107007ff134793c2489c01ffc12
  | 0, 14 => 0xffd00110036f9d1343bfcebbe22186620f59f0930700062000193c2089fffe766d
  | 0, 15 => 0x1edf3be68007ff77c443cec41c01ffc00fff0c5d970079d003ffc00441ffe00232
  | 1, 0 => 0xe090f6048ff800fb7803ff82409386449fdbffffdfade7b9ec0030c801ea1f9a60
  | 1, 1 => 0xffec970067b003df7ffcda3cde13d61ff001fff0107b04bfffffcd3c2418832
  | 1, 2 => 0x159f3b368f6f9df3400800025efa00220ff4ffff2000784003803ff8083fa003a0
  | 1, 3 => 0xffeeb052184613e4831765c04188121ff001fd804819027ffffffffd0479992
  | 1, 4 => 0xea60c4cb7007ff0240000032dffe002241ff001fb7ff8008a7d6431441eb39ee69
  | 1, 5 => 0x1fdf3bf687780077fe48314402b3e76690a6308cb70067b0005673dcf7d4c79996
  | 1, 6 => 0xffff09f27feffffb7fffcefdbffff9bf60000c40900007b06f893ff80829386649
  | 1, 7 => 0x26ff27fff10793cef89fdbfffcdffffffffffffff883e48f3765f25fffb2
  | 1, 8 => 0xf3a268c9000ecbe4800741fedffff61db001fdfffe7bfec127ce8923cde13d6
  | 1, 9 => 0xfffffff6f04fff027e4800741f2418ba0fdbc01f000000006c09000009fffe77ed
  | 1, 10 => 0x9000048c879de83f6f0cfd3ffe6122406df0822036f9d137ffc00741fffffe6d
  | 1, 11 => 0xf90fffd07c8062e83fd3f37c809386449ffffffd9000062048793c2789c0079800
  | 1, 12 => 0xf92cf7d97f37e6f5b800310003b7867fbfb60c5db724fff127ffffffc9ffe06629
  | 1, 13 => 0xfffffffb0001840100000c813fffffffb06dffe2ffc97ffe80003ce801fb618bfb
  | 1, 14 => 0xda6104df920f7dd8f279df37e4bc27403dbe13cd
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 33 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 33 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 245 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 245 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 245 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 245 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 8 0) :: stateWiresD n (ids >>> 8)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 8 0) :: stateWiresS n (ids >>> 8)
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
  | 4 => 24
  | 5 => 915
  | 6 => 1978
  | 7 => 513
  | 8 => 9
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xf771d090f5b081d6ef087825e5f18b9fe0b43f97d0aefceecc62caf2b964438aa5855fd3885e7690833d28d36a930c7a617c1ff45fd52c425e97d6765ddbb68c5a39802a59d1d9f93cd154853789a2f9313d80921828b4f50ff92a3e0abf2368
  | 5, 0 => 0x155edb6014f991a914e5642014684ad8136f2be3136e010a1327eeb412f518af1230c039117b3edb1145c8b110eaf3f410b098a810afe5e910931e2610848eec10350b730f134b970f0260ba0ebaca1e0e50c9fe0de884a40dde42350db6acd80d63f9320caeed630c963a040c8b2e390bfa7e730bf0ef1d0ae374df0adfa25a09d08c1c09b3171c0970e87a0954f4fd0824e10b07e569cb073fdd2d0718b96a06bf23000689df43060dcafb0602769105cf470905ce80ef05cca406053ff4f80455d0f403e4b47903c1416d0376f3ef0336e6ab027fe0ac02736e2d026e979e020298c101fdc23201dadfe101cb761a00fc92b200d95593007570e1004499dd
  | 5, 1 => 0x2cef14ac2cb65fb92c689d212c4756df2bece2cf2b68db112b1328872af6b22a2aed584a2ae0f4322a7ab8ef2a26dcfd29dcd0c529c8efe628a2e2022867486e2837c6d32811acd627882bf82778933e271ab5c026ec6f46262d14b525be601724f7ea5023cc71232347f0ec232c1a0a22939165228cd0dd227af672220ab23d21c98ad1213237c920ff53862060c57620166b9b1fd488001f8d2e931f811bed1f7057671f3f20551f0c13e31ea3b0b71e5670261d089fe11c7ed6101c2b91e01c2adef21b5d94e51b25cea61b15929f1aedf05d1aa81c671a9081e719da4062192b55281920084618da6622188cf62317b8e082179921c517031d3115d2c020
  | 5, 2 => 0x3c0908703bf84a953bb1f1713b6b01833b6af6513b1d2b9e3afef0ea3afecda63af292933a9e37d73a1423ae39ce784a398d85c53948ed3039246f8e391f98ff38db76f838cb87df38c9eb1638c8b51038bb25e0382d56f93827f4453818c9da37f0234337ad941337393e6336cda65036c8cfc136bb738c360d5a6935f05c7b35d2d2e735af484234ea6a5b34c9896c349f5fa333f9ca0733e93c5d32db552632b8ec9d328c591e327820f9326ddeee32473db832181dce31e23b5931a80ded310f34bb307ccc592f6ecb622f570faa2f4793972f4426cb2f136dff2eeca9f62ebcf3702eb3dbda2e93b91f2e07be592dec53182dc8e00c2d5c8ae42cf27b70
  | 5, 3 => 0x4b3973364a992b9f4a4c191249a5ccad497db61948ea061848d776f748857da84865ee624845159647f56eb647f26f2347e941f347424cac472f8587470cf34446f6a02345f756dd45c85e2f44c40fa444a657f244937876447c98f64457b196443add5b4431ce6f441e594843e5730543660da142d08c1c42a1f07e4270b9ab4258afd4424ecaf2422ed21a420ebdae41f2b24a41ef531641d8f52741955140419476404181dcde41299b114107c511409d29904099a2bc3fd444d63fbdce923fa782353f7923d73e9063bd3dfae2383de68ff53dcbf9093d8952543d6b8c383d69013c3d4fb2993d1d08663c9cd3173c97fc883c7fed953c76e0b53c0baebc
  | 5, 4 => 0x5cb72be95c67aa3f5c668acd5c0dfb795bafac8c5b794efd5b54e12b5b2d65085af702ac5abfeed05a4e59bc5a3ab43959dd1b6b597ff36a593c247358ed5ef558c502bc589e61365825ef8157e81b3157cb46ff57c6544357a93737578a53e456fff2495671fab8556415cf5402d66253bbc69153769bcb531878e753062a0152f0468d529e09695288618551ac657451931144518fca97517ceae05159890d512e6d7e51272aee5122545f50a53e7150a134d8507f22c15051252b4fcae3fd4f5c65ef4f5493354f46a7ea4f43afee4e9e25164e80ed884e8095c44cd42c2c4c953dc24c7db94c4c535d934c454bce4bfc4a974bcf948d4b8992d44b597400
  | 5, 5 => 0x6c3a7a656c11aa806bec6c276beae7bf6bc6ebaf6bb4890c6ba434486b62ecc66b4f8a316aae4ade69eaff8a69ce892d69af20d469888b9c697b98d069487691693a3603691d0d74690212fa67f236c967e1783767a7d10c6790f0f36771bacb670c46a466f5a5b366d8bdf7669ed06c668dd14866878c34667e7f5466512ea565c1137f64ecc98964b71dab6495e162646d03596456f4ae641c84cb63ee550563e97e7663b3b5ef62fbdd6b62db32c662a3178062800bf26268d3a76256b42762492e3562231bac620c273261e93def608556706031c43d6028a27e6023cbef601f49f15fb7af645f1988375e9849d95df975bd5df314835dc396205d24ee1c
  | 5, 6 => 0x7e7d0efc7d1b79f47c80f2757c63e9e87c6129577c0d78397bf4df697befb8d57b6127ac7b5af01b7b5754f37b4479d77b360c1d7b2aca1d7aef1c2f7a5f64db7a581b0a7a3e47e079babc897994a28c798fcbfd795292f678f4a2b178a3b3ab77ffb32277b34dfb7761995f7701fff876e7a8e776bf5c9c768557eb767a32af766b4bf1764cea6d75fc054774e6305e74e512a574bef8a874ba2219749ad3ee73a7b07a72f3a18072d27788724ee28271fa0dc27176b014716c746f70d8a60e70d3cf7f709771bf704ddc756f86ce006eecf4856ecaae206eb138976ea90da66e8448446e4579396df48a336ded11a46ccc2bce6c7d0ef56c73d2fb6c569df7
  | 5, 7 => 0x8f4db30e8f25c3818ef468288ee0809b8e9d80018e3a48558cfa37908cf9eeaa8cf3f47f8c8080318c7588498c4f8fbf8bca96e18bc5c0528bbfeae18aaa41bb8a975eb08a455e7389db5e53896a88e7896303cd89242c8788f887b988b8fa8e883981b8880300ec87f3e8ab879fde658773555a87563fd2873dc56586e8d9d886e4034986bdc1c486504b8c862ffa748604616285ccaa018571fe5d85709d86856fb48f855b20718505b46f8503dd3b8501451d84e5d0f283f212c8838d55278363d7d48306772982c7beb6825e008d81d2e59e8197b62d817f2005814890ae814367bc80ca894d8085768d8059b3e18033b3b8800ba8027f42db917f0507a9
  | 5, 8 => 0xa3688b3ea33a1aa2a312c04da30e9dd7a2a54a15a247e90ba240557fa2345ce6a1d80bb2a1bb923fa17aee83a150a4dea1313ce4a12af827a0dbc76ea0c114f2a07b4c54a03351579fc416619fa7e69b9f449c279e3d16699dcfa0319d02afd79c402e3e9c307af59bebc4eb9b7e4eb39b5f1c559ab5a6569a2f53fe9a2e450c9a0a12f499fbae3799cc47d099bd6fa09997c5d398f36d119885f6d9976c0989974742ae96cfc9069689727196622ae795eaa3ef95dfbc9395cad24395589b28945c605293ebaacb934fb56f92e9d70292bc25fc9287f90f920ee01a91908a3591715b7690d9196990d3d10090a66f0b90666b7590665ac89054c1e38f58e08a
  | 5, 9 => 0xb8e3bc8bb86aafe0b801750ab7c46518b77284c0b72a66a6b70648b7b6fbeee4b6e689fab6a7bff3b65c6ca6b63eb39db6097297b55209b2b524c170b507c454b4abb2fdb49efd4fb4660b4db4561c34b44c4e2ab43e3cc5b3cc23ebb3b99276b3590055b32bcb26b24607e1b22ecdd7b200ddf4b1432d34b0f07877b0c9d09db06bbdeab057ea2bb04e8717b045a3edb040cd5eaf906169af807250aea5e348ada2b223ad9edbd0ad705dfdad2e8ec8ac0ccc59ab814fa8ab4b065baaf8ea97aa7c0b4baa6e3a50a9ad8d7da8cd083fa87787c8a8536fd3a815e6b4a7a185b5a7231893a6a66f83a5b17152a576a76fa4b2cd27a470e435a3ca8843a3719dba
  | 5, 10 => 0xc8cd99d3c8cd1d41c8b445a3c7db794cc7cfe023c79815c6c76c6c80c7615ae4c745f7c7c6d4c383c6681df5c647ccddc5b9d4bac5766209c5639f90c528228fc4b61712c4806b34c4749a6dc37d0378c332a3bdc32689aac325c536c2c75021c2813478c24164b4c11d3228c11c0397c0f65fd4c08c5fb4c02b3085bff88758bfddce8dbfa746efbf9ef089bf70075abf13a382bf0f9a89beaa5927be19c041bdcfebe0bdb9666fbdab8a94bcf9a41bbcefd46abc0c21d2bbdffcd3bbc8550fbb78fa15bb77f9f2bb6497cdbb429c86bb32168abadb989bba7aeef0ba65c826b9f735f0b9c6e800b9607f29b95caca4b955cf90b950f901b913e6a9b8fa2986
  | 5, 11 => 0xd8160909d7681622d75dcddcd729efaed6ed09afd6ca76edd693dc17d685e229d643e08cd621baa6d6146af8d60fb38fd5e64593d5d87caad5c5488ed5baedb7d51aaa1cd503a03fd4bc8738d4ae602ed3b38bf2d2e797d2d24cd9d1d2101db6d1e1232fd1c1ae05d0fd7416d0ef9eaad0eab63bd0df466dd050302ed00bd621cff45511cfd8dc8fcfbf9595cf7e460ecf3e31cbcf1b88decf013020ceb6420ece7882d4ce40242cce2c6bd7ce23d565cd891e2dcd4c4d93cd430eacccfd8251cc7e0956cc6ed472cc38a58bcc1eac56cb009d02caaf4f42ca2b863cca117aecc9eccdcec9bf3dc8c997d41bc982a8d8c9786e5dc9253d95c908e421c8d99479
  | 5, 12 => 0xea60ac39ea0025f7e9e865f3e9bc9eb6e91b4221e8a5340be89910bde829219ae778ff23e76f10d4e6c8a234e6af1b6be5ee724ee5ece2a2e5c0931ce595f78ae5458470e53083fbe4fac21be4af1e7be46d66c5e453b384e3e22333e3b0123be388d842e266222de22964c1e20dbefee1e674dae1cc03b7e1801aace13f0746e0ff092fe0a51fe4e0775ddee00913e7dffeeba6df848861df6949dbde7fbd9ede7ce460de1d426cddc13115dd8ad386dd53badddc513f90dbe564bddba1b3fadb8dcc6ddb4acbd3daf0dfabda5625b6d9a73a7cd9840a12d9726c5fd96a6294d9564b76d95414c2d950627cd9338865d92dcc03d89d06c0d878420dd818b419
  | 5, 13 => 0xf93235d9f8a60e49f803ccfcf7ebbdacf7d73b9bf762f0e7f74b475ef70287f2f6c09273f62108bbf61c6608f5ffefabf5a90a1cf59005d8f58f693cf5858ff4f57edb92f5608ba8f521f304f511655af46a67d0f403eb1cf3fc39abf3d06465f31613c8f31082c0f2d4bbe0f1e317ebf1d07ee4f1c9c3bbf1a417c1f18c7c26f142a6f3f0fe790ef0dd32ccf0d1026af0bbc9caf0aeef36f09102d6f0885b2cf06fbc94efc4e80aef3a8effef2fc12eef23b689ee68386cedde88b6ed58c154ed3691e7ed1f252ded04f705ed014469ece01758ec70f77aec490353ec2317daebcb2181eb9b1acfeb281d7deb170caeeb071d95eaf3797aeab90d9aeab64269
  | 5, 14 => 0xff18e0e6ff102d6afe302834fe0a0e37fe0537a8fd9ecd40fd9dc449fd98edbafd1d9abefcf2c609fcda1a6efc26e8cefb963c57fb4a7ae3fb34c847fb259bcefaf6a147f961918ff9449a64
  | 6, 0 => 0x9310292091e0dfe0911589f090c821008b9eeeb08a031c808814729085cecca0824e10b07fe166807e169e407a6493b07a47fc50773b41806e2dcbd06d6ed4206b4a15706a72c5f0658de2f0658a6b00657c985063ff7590620e99a05e0ba4605d6a2a005cc9c0b056cd5c0056c35dd055960d804e6e32c04c21b9504ac3d3b03f3e90603ecae3503b4649f0398c42d032722fd0316aa9a0311055d02d6846c02d0804902ba013b02b80fdd02afc821029e0a34027fe0ac026b4288021f64a402042d1101f3c40f01d6dedd01cfd18201bd988f01a76ad501719af3015c6f610139f49d011f9680010a35cf00e3d3a300cb771000957d07005f22f8004a4e6b
  | 6, 1 => 0x12ae272a126d3776126c4ef7125ffa72124892b91227ae88121d571612184d6e11db1c81118f509a115d18f1114ebebd1145c8b110ee198310d3625710975659104a5b171047868010262df8101fc5600f6570cf0f5d2df70f0260ba0ef615730edce6180ec24c770e5af45c0e310d2b0e1569fa0e1290bc0dfd82790dfaa44c0def83620de702830de22bf40dd0031d0dc639170d874cda0d6ebd470caa99c80ca80ba20ca777590c11a2fc0bf6aff00badf34e0b70506b0b62f8330b4dea110b24f8800b1418d30b0e1fe70b0ae2730b084c7e0aa6a29b0a9293bb0a7c10cf0a59484a0a18841b0a073c3409ebd21209d6099f098168800970e87a09596e0a
  | 6, 2 => 0x1abd542f1aa5381019e381c819da406219c45e5419981ccc197dccbb197221b9196db55719692a42195fc00a194266c418b6cebb18a804a718a3deac18a168a01880ca001853e7a01844b25718270e4e17c1e462177a29a717796c9016f300fa16ee3d4f16e1e88816da5d0816871c301675d0fd164e919915d2c02015c7fb3815909bf21573a2c615718516156358d61518b70314f78c5e14f6601414f29d0614edc67714dd986c148a162614702234146641a11409ea1e14007c7f13fba5f013efdd5113e02b6713db54d813c2ae4b13b9ee2513b469a7139c3db21375e5ff1370a1821365a85b135425ab12edf1a312de679412d8e15b12d08dc412b9498c
  | 6, 3 => 0x233a1b87230c80ae22e0944b2229f4022228958c222715d5222487af21982d672197c5a421732bfd216a8f862148cd0b212a21812126912321072a7a20f7e7ef206c2ea5206758162061ffd82040f09e201e22751ff83bf71ff1c3521fd327d51fc69b7f1fc687291fc0070e1f8d2e931f892b981f67255c1f5eb9681f5dfbd61f5925471f0714081efd7a611ef85bda1edfc0371ec56d8a1eb61a391e3e24361e2d61cf1e1a18021e03d84a1e00ff0c1de8f2771de7205b1dd968d71dbfeb971d8a274f1d828aee1d6bafb61d5f1f0b1d4654f71cf4ffd41c7034d71c3839ed1c311d641c2e71fc1c2883c71bf81fe71ba1a5581b1f66281ad027b31acaa00b
  | 6, 4 => 0x2c4756df2c2bdd7e2c2619f82beaba152bbe67462b9b895c2b7939922b382ac02b3318932ab476292a4967b92a3a5d152a1210ca29e8ef6729dfe90329d664f229cce6dd297cec9928e86c7328db7cc628bde8e728aa4f66284487d92840f8fb2837c6d3283685fa282aa3372811acd6280cd64727ce028827a1c11427479688273e44c227316f6626fa64a826c81db226c25da326b4dbd126a423602699a8ff2654e9062601d22825a358ed25a2aa0525945bf025868045253c66e6253958cd2529cf2d24ee49e124dac6a924bd8a7824ab4111248bbf1a2476f5f62474b3f5246d507124209e6a2407673223b7490b23af95f123ad893823899f80237f5e9c
  | 6, 5 => 0x351221f134faba6834cf0ce334c5507734996d143483af6e3482c89a346ee1de345c3c44341676583409ff2033dda83e33d82abb33d80497338667e6337dec3433656e8433297f8532f79d0732ed33b332a52d4f329adeda3270d035324a52393234f506322d68a2322a6179321041ec31dcdc0131db292b318372b631749bf431477bcc313a0ded30f994eb30f4c7a830c6c19f30b0ed9d30a0816f308cb95d307b20c23060454f2fb3d8592f8859322f4d42952f4793972eee9dc62ec64f492eb592e72eb3dbda2e858e992e3ee6f02e26d17a2e2551c32dfe9ca52dd647472dd170b82db8c6b32db3f0242da0b7cb2d2ec19c2d2038672cf5e89d2c487781
  | 6, 6 => 0x3d8976753d5622633d3472c93cd82c633cce54dc3c931bde3c9224c13c76e0b53c433d163c19786f3c0e5f793bbe42903b2625803b117e983b04366b3af292933ae94ab43abd998f3a9ef4f83a7bba8f3a586abd3a5023573a3a9d8c3a384ab73a24d49539b75e5d399cf32a3983e33f396d0f6e39694db63963800b38f3410c38c268bd389c7a31386aadb2385ec8e53858689d3829bbe83801582137c874f537c1070537aaffe9378eeb793775852f376fd858375e9317375b8e35373647a336bd16cf36b68c0236b285e5366cd2b636592b57363d7ee1363550a73628cd6535f9b5be35e2c5d035c12d6a358c3f863589534f354fe8a03545f5b93543178c
  | 6, 7 => 0x47affa754791c5ee4766bdaa4742843d472ece21472c59384725845c46fa5c7246e5184e46cb401446a6b790469a2b4b46899e384641a00645ca24d6458662524586417e4564604844c40fa4445b5f6644400d4c43e5a6ea43bb62fd43b0421343a7882543986bba42c69a7542ab7d4b42ab3da9424f09134208fff341f3582c41ee819d41c2c40841a632d641a15c47418fe6e0416347be4141537a41155e8940d2247740cba1244016a7b34011cba03feb420d3fe170503fd9e04f3fccda6c3f68b5743f6479383f60ea063f3a0b3e3f36f9fb3f18a07c3efdfeb33ef06dd13ea163cb3e70bac73e207f3a3e081b1e3e03448f3df499f43de9876c3d89bbb0
  | 6, 8 => 0x50d4a3db50d2d96950a5782c5096e8205067279d50460fff503987165034b354501b71055010c16b4faa48a44f9bfa8f4f93877b4f8eb0ec4f674d0d4f1f05124f1e15e94f1736344ea3dc9b4ea33ff64e4c41494e085a844db9f82d4db527d74dad310a4da4025b4d4a13ab4c8ac5cb4c7b5ef84c2eb4744c182e214c1250dc4be8cbfe4bda6a3d4bc13e3c4bb1ccb44ada64c94a9186e64a8c26414a3a0a2c4a0f375949f97ee149dc269f49dac67449cae6e449b84f32497e799e496e22d549671b82495a244b493e937a492eafb84917f17f48ab4f5648a34793489276a14877b35f487469c7484f567a47ed4c4247e1077647c3ced547b26bf847b00c0b
  | 6, 9 => 0x57fb35e35769b23d5720b681571dd854571d3c71570fab4e570c62ed56b635e35699bb655696a4f95693270a569011045637ccb35619b8915601af4f55e29c2c5587bbaa556fbc0e551ad0d85513cce054ed644f54eb482a54de0a2154dabbbe54c0314354ba8aff54b253e854a8fd25549b8cb35482578e547fee17547dac555461b3185459a8be54582400542e7b9c542e167b53e021b553de0391536603795361ed2953000dec52d8538252ce356c52c3d8de52c357c2528884c5526c50b452677a255255e18a5249a0cb524235fd51e9145251cdb9b951bda60551a864c7518fca97518b372d51272aee5122545f51045e5850fd74fb50f52e1950f0514e
  | 6, 10 => 0x5f5742815f4f60e55f4ab62b5f40ccfb5f16e8875f0d46445ef70eff5edafdf25ed6ab825ebcee5f5eb3f0765e63dae35e61af6f5e541f835e4ca52a5e41f4b35e30e82c5e119dbf5dea1e835de547f45dd032dd5d6d0d235d54a1855d2b39105d0e41fb5d06a59a5cf4d2525cd0dfc75ca7ee365c82b4a05c6442a35c5a95315c3f57665c3507415c1fbc6d5c0de4495c0095205bf8aba95bcde4b55bafac8c5baf60985b97805e5b906b7e5b7c3a935b6b58315b5a05995b3b780c5b31ffa95b1a7daf5b08dc075af908cd5ad52cae5acff6255ace01d45ab444b15a0a914f59d2667e593ff35e58ffe61a58f63c65588061ff5868ac1b5859e2f8580ff8db
  | 6, 11 => 0x673551306725ed0c671dacbf670c46a4670125ba66e366c766e35da566e107e366b9e15d66ab59c6669bc02a669bacb9667e7f5466788788667211096671aa266621170e661f6d8b65fd4d8065d0e87565b1c52f6524ca3d6521c88b64eadbe1649e736e646c32f36431d15f641c84cb63dc1fb0638b81de63831814636b1eaa6366481b6365cc796345277463141d7a630bb27962e3159762d3267e6288e15862834ec4627c153d61fd745261ca7c3661c602d561acb03861a18f4e619a1df161947c6361923a62617e061f616127b161423f3f613f3a0060cce7b760c3122b6070df0a60509b4a6037471a5fb324ef5fa23d215f90f1ee5f8d331d5f6e221c
  | 6, 12 => 0x70ed640b70b4b304709478497075b74f70711bd670615fc4702fb8a0700fc5c26fe13bc76fd7207b6f9eb6576f90f4156f8de01d6f80445a6f267e8c6efe234c6ecd866d6ecbae436e9211f76e6010356e36e6ec6e1e4e476dfa5ab46ded11a46de87f5a6dbcc28b6dad31466d8fcc1a6d6387466d380ad06c3670b96c1637726ba384816b62c8656adaada16a963e4969fda5cb69d19ade69cd826569af20d4699167cb698d5e19696d0a13696424a6695a7f9e6955c5416917403768de693668ddd72368daa62868d616b968d5cf9968c4754468b6b4d468a4bde0685a7c9d68516c6a682e6a1267e3f63267c3a51a67c1cfa367aab76d6790f0f36742970c
  | 6, 13 => 0x796eebac795292f67927fa5a78c6313b78b8382778afc6ae7821e77177de6bd977bf20407788b5fc773629997731055c772fc9b07714f45b76c942d8768ae1b0768557eb766ca3b6765adcbd7652abf5764cea6d763b408c7629774e75bfde5e75b96b5375a629517566e07c754f7ac4750d6dfb74f68b0774c6618e7493c4e0745b261d7453e488743ecf717407ca1a73f2fc8a73a6e3e6737de4b3736d57097361c2ea734caeea731fcf4172f46f6372f1a4b772eb5c7372ad9a31728038f472143ea771fd0d5571f9652871f2a8e071d16ef071c6c1227176df1f71729830716ad64a71665a55714aacda71053fa5710521f870fe3ec270fb934e70f75e9b
  | 6, 14 => 0x81729c498133097a80eb0b8d80dc27f680dbd25b809e4398808a2bb3805236f1804dd559803f422b80315e268012ba5680125a637fe53b5d7f7a065f7f60166a7f3072e57f2f1f9b7f05f9d87ef2124b7edfa9c27ed45c877ec1a9637e6f68e67e5f20297e5b860f7e5a499a7e3555f97de8a5117dd5d5b67da240927da2137a7d7f6cf77d7e3a6a7d6da2187d516f237d326a887d0d91217d0c1f4c7cc0e7f77cb820ba7c5d80297c27d5d37c1f89997bd558587bb003667ba45b957b9be9987b8ea1d87b85c2767b3226c27aaa83ed7aaa402c7a9af0227a9619937a6872bf7a4165a47a230fa479f7abfd79dfb56979dc0d6e79dadeda7990861f798dabdd
  | 6, 15 => 0x8ab566f08ab31c1f8ab090618aad39468aa4b7b38a9efbb489f2ee6d89e0929689da303c89b7579889a9368c899352058970b1b189559e84893f709388e27db688c625e088b8b0e8889c4b4e887afb9388694e0e885d86378858afa88850daf3884581c088326e238801145c87c4f7eb87b2e2e48798d8878772b8bd875e17048753e9aa874c40ca874525298715e09a869a76c48687e30e86312f11862ad23c861a5b4085e842618578f78b84faef4c84bc14f884af8ebd84a1fbd9847a92bd845e0f8c844252d88440437f843c374b8439af0e842a729e83fb150c8376170b835c61ca82e5501482c92f8282b8141b81eae5cd81d2e59e8192d85a817f2005
  | 6, 16 => 0x92487d5f9226903391eb94d191db07279179596a914147ff913cefcf912db88d9113e5439107b4e190fb41f690f3821390a66f0b9080f469907eb666907948c5906c78e59064603990486c3e904291b490398dee9034cc2f901e14b39011402e9005b0c68fd51b7c8f97c61e8f9484608f8b10d48f863a458f8041d08f58897b8f12cb988efc54e58ef468288ee0809b8ec5e8278eb64bc58ea476678e9d80018e99398d8e73d1928e5b22198e50cb228d92e98c8d84a4218d7c57eb8d60c4b58d3c06a18d30c6878cf9eeaa8cf17c328cee41088cea39bb8cd83b3f8cd5adc98c6e826b8c3c2eb08c11c50a8be91fc38bb854318bab4a858b9791418b939b4f
  | 6, 17 => 0x9b0cde449af512d39aae45cd9a6feb619a6842819a5a7cdc9a0a0b6799b8b3589976dddc9905c1eb99040e1698d972209887b60f987f9429983a6a3c9839b91a9828166e97d81cca97cb907497bbb1b997aea6de9761ad0997583902975024da9713667296fe56a896e4b52c96d30ce696ca345396ad774d96a308319690e07096809876967f3035967b719a967a59a6961dd61195fb970795f88d8495f5af5795a91742959f0c579581d93c954ef2a994d240fd948e9e0094717efb9439331193dfc3e193a9ea4593a69a4d93a477aa9381e1289374a8b2935875bd935251c393501530932cc93292e607d592cc13e392b88ef0925c6e2e9257979f925201e0
  | 6, 18 => 0xa1baec9aa18f3d88a1681268a15e443ba15648f7a1366c63a12ce2b9a0c2dddca09dd9d8a08b4f63a038fe88a01711039fa7e69b9f97b5809f3444fe9f11918a9f114dc99f0679389eedcefd9edf8da89e686f469e49b3ec9e42a1ed9e3ededf9e3a08509e2eedd19e0e02b69dff4cd39decbbd19ddbd9a19dd6d8d89dd52bb59dd168a79dcf54769dcc92189dc93afd9db502d89db2d4f59daac0cd9d6962a09d54ffad9d544d899d4cae1a9d24c6f09d1f6fec9d1f1d389d16d44b9d0ef0249cfb2b879cc8bcd79ca179ec9c81e5769c7105d79c5a8d2c9c1bdd469c146f3e9bebc4eb9bd6d5f79b96d74d9b9696a99b705a969b686ca59b52e0149b1bb5e8
  | 6, 19 => 0xa9a25ebea96f1a36a967b509a96015f2a952a3d9a92371d4a90ca648a8d44127a84d81a0a8488ff0a8307b8da82c2d31a8298665a7d30bd6a7b283d8a7aa54ffa78dbd31a756483ba7484e99a745ea4fa7352c74a7231893a6f5d577a6cf0f01a6c5ebfca6bbcd35a6aee591a6953519a6925832a6887a7fa668c7f6a66198c9a6416f59a63bd2c9a62f7472a61b0447a618ebbba5b04c12a5ab7583a5a38837a59f1bd5a541379ba4be3201a4a340e5a484a29ca470e435a415b59aa40869bea3f04d9fa3db0f5aa3aef473a3aad30ea364d624a355abb9a34cb811a34ba89da335848ca30732c0a2766ab7a274cad4a25bae77a245ae1aa1f3eb45a1df06f1
  | 6, 20 => 0xb249d523b2338202b23210cfb20453a0b1ea967db1c33376b1857134b0f07877b0ecd6a3b0eba1e8b0c6c284b0bd2598b0965ea4b0895a51b088ee3fb05f4622b059a138b057ea2bb038cdb0b01b77a0b0186a7cafe4be8eafdcf8fbaf91fa99af799cfcaf5b3b27af533c2aaf39fffdaf2254e4aed7a67caed38f28aed2cfedaec4585baeab360daea3e454ae877c75ae8465b0ae59fc0aae1c2f2fad9591b3ad6bb3f9ad37e738ad2358f7acb5e2bfac7f787bac4f88f3ac3e3dc0ac2d6267ac268c2fac048e53abf801fdabf16d8caba45ad1ab83f754ab750991ab6a3a31ab4b065bab441eb1ab1126b5aa1a58f5aa1346a1a9c97904a9bb8dcda9baefbd
  | 6, 21 => 0xbb27f190bb15f44ebb111dbfbaef0d8dbadb6f9fbac25656ba704d6eba6df967ba5837f8ba33f6b4ba1a343fb9a474a4b9607f29b960281ab937d059b932f9cab8c09a81b8bf89eeb8bb1d8cb8ac1506b8a5a5efb849a9feb8286ba5b8110e0bb8025fd4b7de3587b7bae0cfb7b23d5eb74e985db73768a7b718d2b5b6c6d4c5b6c674b3b6aaf19db69533f7b689b3a2b6891b2ab6765515b6695ec8b6097297b5f0be62b5ba84a9b50e7794b4ef4f65b4c67b97b4b9f531b4a69a53b475cf24b4724aaeb43f94b1b3b4503db394960db37dfef4b3785050b3735c66b358a598b32f5102b32bcb26b32623d2b30fd614b2c22fb6b29853aab29561ecb26c6766
  | 6, 22 => 0xc16d33b7c1088789c0debcbbc0ccab5ac0c89e0ac0c09abec0b515ecc0a0f7aec0884fe1c04ea3f9bffd4df6bfb7ce64bfa3fbc5bf99689bbf94ae4dbf926c4cbf8d95bdbf67a6ecbf3fb841bf20900abf0d6f43bf0114adbefe0d53bef8a870bec18a79bea236b3be9ff90bbe863be8be72632dbe627d91be3faa1cbe35d1febe2d286cbdee239fbdea1b94bddaeb48bd998066bd230321bd0d2cfcbd05c8a9bcd78f84bcd50dd3bccff323bcc4c21cbcc07c14bcbe1fdbbc8f9b06bc640ccdbc5f363ebc4c0229bc4aac29bc47d9d8bc430349bc3c98d9bc2edf20bc1deffcbc1dcfc6bbe54403bbda7485bb9567c8bb7e93f7bb78fa15bb35572cbb341e12
  | 6, 23 => 0xc95f92b3c936579cc9193029c90077ffc8f81facc8b7e879c8a23fbbc89fea0bc895fbdbc882a42ac861cffbc858ed2ec84a408cc7dcca54c7a36cacc78ba872c7766985c731f5cac6d48c04c6d05b76c6c1e011c69cceeec657bacac6559e90c647ccddc63dd1f1c63c1235c6373ba6c62ac371c616ba96c60bfdbac5f72b73c5ea4492c59e75ecc5597508c5416c81c514d732c4bd01d4c44f8b9cc44f4bfac44d47b3c425224bc4034cd6c401e49bc3e5d254c3e14e01c3c051f7c3b503d9c3768eaac372798ec35dd6f3c35ab58bc3478da1c335e68fc2a57f06c2a03f58c27059c1c266b725c26582e3c232c920c1cd0059c1ca49fdc1a9de74c175fdc1
  | 6, 24 => 0xd08d99ccd05dc5d2d05607b8d037b2b4d032dc25cfc6ac60cfa1965ecf7e460ecf69d0a3cf3f7905cf3d33b5cf30958acf2b36e4cf266055cef097cecee91731ce7882d4ce600c02ce1814a5cdef792acdeaa29bcddbb41acdd2c2c5cdd0349fcdc32f1ccdc14d5ecda72f45cd7439afcd5ffd8bcd1ed8edcccebd1ccc7e0956cc65a991cc43321ecc37459dcc15e9dccbdfaa51cbc142decbbfc493cbb75136cba69bcecba6055acba439cccb6ba8d4cb686079cb673e59cb5c2bd0cb08d1e1cafe329ccaea65e3cae611f3cade44d0cad38f64caaceb75ca8d3fccca789bbbc9f28bffc9d5535ec9d52bb8c9ade8f1c999f352c98d3df3c98515c7c97e0056
  | 6, 25 => 0xd6ad6a45d69b2eb5d68f567bd67c9a35d6572792d6440ce0d6146af8d60c2cf2d602128fd5fc3251d5ef881ad5e64593d5d31d93d5afe01cd58211e2d57ca830d579ca03d5778802d568b773d5122792d50c53cbd4ec02b3d4e9c0b2d48cb3fbd4790524d469842bd467e72fd459ef53d454e22cd3f270fbd3d65027d3c32c6cd3bc4a13d3b519aed3adeca3d3924d9cd35a4ce8d340766bd32f3f65d315fc73d30ef984d2dbdfc6d2d3d01bd2c30b95d2b19fddd2a86ca9d2a1834cd289a909d25ec811d2502e8fd24299dcd221394ed1bf7f56d1a92454d19a6c09d1690170d15098f6d14e56f5d140a9ddd0e47674d0e31106d0c36bd4d0b2de2ad0b1d339
  | 6, 26 => 0xdf7e91acdf795fb5df7917bddf74412edf6bc221df2963f3df1fc684df111b74dec4081bdeb2504cdeaab3ebde989329de90f6c8de846230de435dc6ddd9cb45ddc5ebefddc13115ddb46de8dd36efa1dd329d31dd0a8d56dce5d9b9dcc9ce55dcc80b3bdcb01132dcad02b8dc9f8dc0dc988e1bdc5a9503dc502ae6dc4139a3dc194afbdc1587eddc10b15edbb468e2dba26987db973c07db7950efdb2cd176db1ab155db03dfe5daec4641daa3f418da9a4ab6da6b8893da4043a8da078fffd9fdf149d9d7ea41d9d440dad97fc8e3d929f383d91be07fd8bdac00d81ca433d7f7b97cd7e7aeb6d7a37d96d76f9659d7030e84d7024a1fd6fb77a1d6f16aeb
  | 6, 27 => 0xe62f5a37e62e0954e62d59e1e5cff3aee5c0931ce5af5832e5520ea9e5396fcce52f902fe4fac21be4f79e68e4f2db4ae4ba6dcce4adb9e3e48cc21be47341e0e465933ee4593f2fe4337a17e4296e8ce40b20fce3a77b58e37d894ce36e8a87e35c799fe34dd93ee307fa88e2d4445de2cf9924e2c98b2ee296daf9e2706806e266222de2386bf9e219b3fde20fa79ee1f4a99be1cc03b7e1b3c1aae1a654afe1a27677e15f2816e1554ebee14c3756e1464b72e13f0746e13be9d2e135003fe0ff092fe0fb50d2e0eec47ce0ce72e8e060fcb0e05ac0dde0452f9ee02c7f6ee0232248e021f484e00f6a0fe0099d8fe007e934dfb848bedfab63d3df9b2baf
  | 6, 28 => 0xf0d4d936f0bc8370f0ac966ef09d9971f0942a55f06fbc94f068c24ef042964ef03e26fcefeca364efd2a1c3ef768df2ef60d0dcef4713b9ef2fc12eef161545eedc1921eed7433feebdb5b1ee2cc0eaedbb9f59ed8e2919ed61a48aed3fcde0ed3d852eecf15305ece039f3ecbc01e4ec490353ec41e588ebc2586cebb17d13eb574f7eeb4889e1eb37fa22eb175e51eb111864eafe6332eaf9d392eaf0c74cead30ed0ea730b57ea5bce57ea36db3cea01995bea0025f7e9e611e4e9dd6bf0e8c92918e8877518e8585bd3e8543ea6e80a7cd9e80754d2e7ec2142e7d78a7fe7bdd454e75b919fe7456e76e7320868e72c9ab4e72ab8c5e70aa299e660c62d
  | 6, 29 => 0xf904e20ff8e33188f8d8f5acf8d79d46f8d091c8f8885e5ff87e283ff868503df7d77389f7caefdcf78c719ef77cca8af76e710ff763ecaff75d79a4f73394e9f71429d6f70778c0f702a231f6fa3c53f6a54969f66e97bbf60d35d6f6048113f5e7239af5e2ddc2f5d78a05f5970adbf570e60af57086baf55f86bdf5531289f5460c5af54135cbf52e2350f505d13bf4ddc75ff4d6245ef4d06c23f4a8dc1cf4925bacf48c7e6ef468390df3fa0dfcf3f9d188f3757d41f326f904f31082c0f2dcc044f2afd637f2a788aaf295616cf26e719af225bbb7f2225892f220e528f1f08148f1e317ebf1c9c3bbf1b4e25af1532f09f14d9666f1098be0f0dc2aa3
  | 6, 30 => 0xffe6dcc9ffe05e8cffd84a64ffb96c79ff994231ff7f26a1ff7eba96ff79e407ff5135bfff4efec5ff2248bbff13f26aff11b069fef176aafe8d4fd5fe81d91afe7bd2c8fe78a72afdfed752fdc4daeefdc187effdb29f9afd8f2cebfd61eb87fd5fa986fd36a623fd32b029fd29d0c7fd0b0360fccd6c14fca47da8fc9147a8fc80537efc4496c0fc412c40fc15fb48fbe52acffbc71df5fb7b9610fb64177ffb513026fb22832cfb051340faeaaabffac9d792fab971d8fab5ebd9fa95c269fa95386bfa8a94edfa4cc9e4fa3b7485fa2f28b6fa2ca798f9ffc893f9fbf3b0f996c049f945d06a
  | 7, 0 => 0x21c69581213b338821116d4c20ac4b22207b194c203987721fdf87c21e0163cd1c69f4651c311d641c2d5a561c2883c71afd6b9b1af627c21a901e091a7060ed1a14885b1a0fb1cc19c45e5418e499a017fbc88f177e87ac16d186f8161143ed155028801518b70314ecd21f148863f31468f87a1464c7e813a139f013567e69125ffa7211fc396a11785a7410ed2df110e85762104786801041971e1036f8d60fbd3f360fb6f6d10f0260ba0e72666b0e6d31dd0e6d1e690e1c23b80bbb60490b4dea110a79df860a625f7c0a435b17091bc92c0874fc73074316e90718309706b4a1570620e99a0564f2f40447e2470387678202ba013b01dfea1000c68e68
  | 7, 1 => 0x3e081b1e3e03448f3dffed743d4ba73d3d45a29b3cfbeaba3ce606333c1cffa13aeb8cb53ae318bf3aa69dd83a9ef4f83983e33f396d0f6e38c9eb16380242eb378eeb79370b87d33706b14436af15f8364a4db335db991834c5507734244cd333dd8ea331bbbe55309839683060454f305ed37a2eb3dbda2dd52a4b2db806ed2d2ec19c2cc19fda2c1b9e9a2c18e5692b11d46e2adb6a2a2acf4e2b2aca779c2a827dde29ac770a299f5f70292b7fe52784bbb7277fe52827797ab8271756642654ccfc2652d62d264dff9e2522e77224bd8a78249d61082474b238246fdba9240f300f240767322344c37d2329e705231b176622e7d85c22e0944b21eb28ab
  | 7, 2 => 0x53c2227e539d138e5391208552e18de052825055523241d6519c681a50fd74fb50d7a08f50b6e673501b71054ee98b7b4e066d0d4db527d74d0b67864c71e21e4c2eb4744c2c264e4b9dde8f4b7aca9c4b3751b44abbda994ab5f99c4ab1230d4aa2d9084a25c1144a19b3304a002b7b49ce25c84989f50f49860ae14961f8a1494e4b3548d48d6a48534c1b47abd11a477de1c94721669146fc9e734638bc034543429c451122b944a5189044a0950f4446364143fa8ddf43e9a7ca43cbfcf34370c8e142e8a51642ab7d4b42ab3da9423859804238069141a37f5040d654c540d17e3640bef3c1408ebacf403a9e373fa6660a3f6af7753f6479383efdfeb3
  | 7, 3 => 0x73f2fc8a7361c2ea730a8292721fbe9c71f4eae17023c50b7010d4096fe1fc7f6ecbae436df8020e6ded187e6decaa006dc3019c6daaec266cb2dc486bac95bf6b848a006b1f38d56a34a15469c0e251698729596902bbca68420393672497d5667e7f546658f81964d0a7a46486d20264195bca640fd9c6640d73a7638b81de636b1eaa62227bba61f7de6b61acb03861a4e52960ad68995fa23d215f90f1ee5f5742815f4ab62b5f4421ba5ed6ab825ebcee5f5e63dae35d6d0d235d0e41fb5d06a59a5cc46df85b7c3a935b25c0045a42a6b559f7ac1558f63c6558f1d00357da183757aeab8f56fd873c56d22bfd55a046735599726153f08e0653de0391
  | 7, 4 => 0x97e33a6b9762fbd794b9ce78949eeb849374a8b293621e3d92e607d592cc13e3929fdabb91e1053f91df438791784a87912c7f739113e543907948c58feb42498fe0d38a8dd355718bcce9078bc0cecc8aef01868a9449448a8f72b58a001e7389a9dbc089645a89895ee1208902944a8816384d8749fe0e8715e09a8689895784d4feab8420fad983f3b09a83863a62812576f38114018c80ae66f57fad04137f95e64c7ebb14a77eb9f2877eb2c7de7cdff2217bd558587b68356a7a364fe07a230fa47a0369e27a007ffe79bb6d7078f12a1a788f6c3178582beb7797f180775d86a77713062575b96b53757f62b2754cefe074be4a5f748c7dac7407ca1a
  | 7, 5 => 0xbc7943d8bc640ccdbc5f363ebc4a4808bb341e12bad0695abacb92cbb9e1b98ab960281ab8ac1506b7fd9d69b5f0be62b4a3fd61b3e83135b32afe92b2ef4dd7b2a3e9edb2373e51b0895a51b038cdb0af93e06eadcb6826ad6b8212ace314b5acde3e26ac759e7dac70c7eeabb325faab45afc2ab3e2563ab29c3e5aaacdacfaa1a58f5a8d16653a876d14da828d88ca744ebc3a66fc64aa62f7472a6025012a5a38837a566c7cea4a5e337a3ff4a9ca3f04d9fa3954a7ca30556d4a2c94220a0863de9a0379c479f150c9a9e99734f9e90b7339e6661649dae82859d790b7a9d544d899c1bdd469b069df19aae45cd99e6bcf199c2707899132926990e5297
  | 7, 6 => 0xe0842ea5df9b2bafdf287904de77c2f7de315142ddf6937addbd1ad3dd329d31dc3b20a1dc3084fbdc186f85dbc30ec3db9ef9bedb1e1da6daf47542da90f8f0d9ec5d2dd9992e40d929f383d88f1b14d7735298d6f0947ad6dc53aed6572792d57ca830d579ca03d48aa8d2d2dbdfc6d2982310d2502e8fd21de9c2d1f6c33cd1d8a209d1b845a8d0fd7416d0b1d339d01a3397cfacbd5fcf1251a3ce7882d4ce1d5439ce10085dcdf7ec3ecdb1a519cd442ee1cccf1c41cb523ccdcaab03fbc890eb3ec84a408cc83e44ebc7dcca54c75c9e4cc6d05b76c60bfdbac59e75ecc5700b44c4261685c3c051f7bffd4df6bfbccff6bda93293bda45c04bd59f062
  | 7, 7 => 0xff13f26afe95579cfe8f0ff1fdf0d62dfdedc52ffd637212fd61eb87fd5a6acffd1d9b12fc9147a8fc4496c0fbc71df5fba20aa8fb854e1dfb11fd5bfb04c917fb02aea3fafda435fab971d8fa95386bfa4921e0f91910bef8b71476f8151d1ef6194ea3f39a6816f3959187f33df63bf31a83f6f26a795bf1dd6eadf1474e22f12da906f128d277f1252440f0dc2aa3effdba4bef92fa52ef6113a7eeaf4520ee56ea99ed2719abecf6a2d9ecbc01e4ebb17d13eac8395deaba5a9bea42dbb7e88e5102e7fdc9d6e75c6b78e63fe7e1e5ece2a2e59d0667e57e4783e52f902fe3c07e07e2730b78e194fb80e178226be17805f1e13f0746e0e05175e09e1052
  | 7, 8 => 0xff8168a2
  | 8, 0 => 0xff8168a289a9dbc07a230fa478f12a1a771306256cb2dc48638b81de4638bc0343cbfcf3
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x1002060030412204c180000000030818000001404203000002081c40c000009101880c0000014071018000000002105000006880440600000c120481800000040710300000000c1105000000001420a00000812308180000180401018000000084102000000000000800000002044000000000000018000004881206000000000420981520d10190180000000050810000000000005000004098240c000000001841000000004088080000000061010000000000000000000000840800000000000100081048c1306
  | 1 => 0x142080000081130818000008220101800000080a2030000000010204000000602880c00001000110180000420c5203000006400c406000000001840800609a0409830000020006203000000100c40c0000000018418000000042082000003200e203000000301440c00000000184140000000010808000030006203000000010a202000004c018818000012201101800000180e203000000100c40600504d0204c180000000000008000034481206000004081c40c000000000001800001a2031030000034081206
  | 2 => 0x101c40600000002004080000020051018000000048102002906880c60c000001001880c00001026290300000304802030000020014406000008c0088180000020071018000000081106000004080c406000000600880c0000182031018000000084105000000000c20000000000084000000182051018000034081203000004881c4060034481100c180000180011018000041481206000002089840c000004c008818000000c071030000034085203000000010020800000c10188180000014031030000020406206
  | 3 => 0x142020000085018818000018a62101800000280e206000002810240c000000021440000001000710180000130412060000060014406000000e018818000018a05101800001040a2060000040804406000000202881800000004088180000048c1206000002080c40c00000c5018818000018a011018000000004103000006880c40600000c800880c00000220310300101204c4306001028218260c0000085130818000000001081800003400a203000008610240c000008130080c000010205103000002040e203
  | 4 => 0x14206000000003840c0000082201030000000041103000000001420c000000031440c000000007083000001000a206000000010a20600000850388180000098051030000010002203000006280440c00000c100880c000010a0110300000314062030000068082406000010c1048180040982071830000023006206001026080c60c0000091018818000000060883000002400e206000008418240a00000500388180000100201018000004406203000002000c40600000c1028818000010a40903000003140a206
  | 5 => 0x4800c40600000c103881800001a003103000002140e2030000040814406000000003841400000000508000000000c0100000000001c20000000c900880c00000002608300000000c8105000004280c406000000030040c00000006208180000000c4105000004800440c000000010040c00000006408180000204c4206000006480c40c000000032440c000010a4210180000304c02060000000182206000009110081800001a24210180000000c5106000000010a20c00000000084180000122601030000000041106
  | 6 => 0x2800440c00000c901880c000010a051018000020441206000006888040c000008500880c00000006208000000000c9106000004088040c00000002104180000192011030000020402206000006800440c00000c00188180000182011030000031006206000006298840c000005000880c000000024883000001400a2030000042004406000004103880c000012001101800000008c106000008210240c00000100388180000080071030000020480203000006200440c000004101880c0000000268830000032481206
  | 7 => 0x4208180000000c0106000000008020c00000003104180000020031030000021006203000002080440c00000c5038818000000002881800001040a203000008098840c00000400188180000208609030000010402203
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 51 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x40906050f0e0d0c0b0a0906050808060706050403020100
  | 5, 0 => 0x131e1d1c08181b1a19180217030e161514041301120d10100101050711051004
  | 5, 1 => 0xd2d2c2b2a290428070103132726020f0c170d091925240d012322210120101f
  | 5, 2 => 0x370136350623222806223423270e29333209273108050f0306300c2f2e0b0f01
  | 5, 3 => 0x4002133f18253e0505070923083d011723013c29133b3a130f360f3906063809
  | 5, 4 => 0x29252217472d46060f3f0118360901450201082e153418080644054342084104
  | 5, 5 => 0x10701024023124b08050f4e2a433636094d220f4c4b4a0725494801013c2505
  | 5, 6 => 0xd01575620553f283654090f224953403c0d52510950230349054018184f3c34
  | 5, 7 => 0xf5b5a2a122305053e0857055902070d093f22194e20080e170f0d1339580c01
  | 5, 8 => 0x6005015f015f1404250808204f5e3d140b5d033d01010d0f2913480506405c22
  | 5, 9 => 0x10b67663a4f0d3f0b054023652d640f01632e0e25620e0f6122081f07234c28
  | 5, 10 => 0x183c0f0f6b6a085c5c0e373e0e02693105685a05340101010931010823040f0e
  | 5, 11 => 0x22f6e47330f40080d06462d0d6d0d1328186c012e08233c19126b2348040d4f
  | 5, 12 => 0x250170094002021627690f05070e2201010d0525130d180e3e182e080f6f453d
  | 5, 13 => 0x3b130e05097433080473720c0104020f1209201010030236710969502f340840
  | 5, 14 => 0x93105440e08770c0250281801184f694002440e224207017610180127090d75
  | 5, 15 => 0xf3b3c030d7b0e08012150003b3b22077a107955043a2434200e78180f0c4609
  | 5, 16 => 0x213c0b542d7f050e175d400b17250d40087e5f0f7d050e0745087c0d63231409
  | 5, 17 => 0x434c39815027253e7c6a4e800104402d4f1701012927181719030f0f204f0720
  | 5, 18 => 0x36594e3636025101102952251322320e33294302016d053c08142015293c064b
  | 5, 19 => 0x8343393a050336823f205218083301092c7a10584340053a745239080c060118
  | 5, 20 => 0x1864050050f834075850201212e0b1345847a04392503055440080d5c5c2043
  | 5, 21 => 0x490e013c0517010f4d5f235f4b894c2d09882005182e4f8710130d0f365f0445
  | 5, 22 => 0x1b14633c150120090d8c8b36530f0f010817220f0522406227053b0e5f8a2308
  | 5, 23 => 0x1162d0d016a368d4e0f081f03052001232905400d1a080c052d0d400f0c0121
  | 5, 24 => 0x36039018f8e3a01500e2806401902270606132d18200f05650e0f0e210e0e2e
  | 5, 25 => 0x2b323d0f070f060e180564162a2c0801250d3a02073608382908200d911d904c
  | 5, 26 => 0x5f0b190118441337230c05934f02020c13020c0e0b6308250902033692050c72
  | 5, 27 => 0x3650021001961601022e2a0486080f25950e0f3e943b2518020c0f653108131d
  | 5, 28 => 0x4f5c2309090d0202073c012c10013a0c0e0d0b
  | 6, 0 => 0x3a2a1223c182203a09f9e711d0d0f2d9d9c0325089b0f9a5432999798320f97
  | 6, 1 => 0xa40818180e032508089c4f08251f1d03a2979e130308229aa365288942542d25
  | 6, 2 => 0xf505008a83ca02791990fa2250d22540e9b9c0fa754a60ba522400f13081d65
  | 6, 3 => 0x6d9e0308adae1d2dadac0801030fab3ca7aa011d159e0da920999c08010f0d9f
  | 6, 4 => 0x872019f542f23b0b02e40080d0213139fae6505ae0108054e22af223c0f0e4f
  | 6, 5 => 0x5145a0039fae08276599200da79a03030132a525010d651f08250d9914ad0103
  | 6, 6 => 0x10818547301010d0fae220333b2030f4e08084f019f012599b1a2080b03651d
  | 6, 7 => 0xb40f03b30b3a96080d992208ae2ea1aaae65080f15a6254e5f992e2218a4ae01
  | 6, 8 => 0x4f0e6554a3840128b57c082523081d9e06229b22010b6c085483a2013203289d
  | 6, 9 => 0x12f05b54022970fa00d089b1f09181554540254b6086b2e5401750101081d1d
  | 6, 10 => 0x2206b8259ea64ca2b765a02565a23a0c1f220165651d0d010101015465019f4f
  | 6, 11 => 0xd5413081d65224ebb0803080832650d45080504bab9652f030e5d43401d0313
  | 6, 12 => 0x8019a1d9e05220fb50f651d259a0fa0542220a1012508089b65b054130fbc19
  | 6, 13 => 0x18321f0e2505229f222532010b1d1d08088265080107032e380f3299a24213ba
  | 6, 14 => 0x18beae655f089e259d0f0da232bd1fa97199030f0ba4540d0d65710808040808
  | 6, 15 => 0x2f4e4f400f03a1712254080303a0c0bf4f1d9901549a9f0f69711d039f0d0818
  | 6, 16 => 0x9a031d13b59e0f1f273d544e321aa2360713c2c122540d04031d1d9f0865010e
  | 6, 17 => 0x6501ba1fc3211d1d9f0c892308083a0803a3a50e9e03240803651f0f251d2001
  | 6, 18 => 0x2e3d0122080fa2033308136e22b90f01010e0e082213034e650808081f082708
  | 6, 19 => 0x403d0d9f031d19c7010fad0d9d4f0f9e71a765b52e226503c69bc532c4080803
  | 6, 20 => 0x9a0e01019d18133254039e089ec92e2532030399010808250122c80d9e2f03b2
  | 6, 21 => 0x9f9a9e3b0d1821010808970d0f0e36c801030101a222a05f030832200e321dca
  | 6, 22 => 0x899a20122010d08190d0203029f03320d71540d0f0e08652565080399a20b54
  | 6, 23 => 0xccad329f0303039a070808100d251d3a252701030354cb9c0d15080801b10108
  | 6, 24 => 0x659706331da9080d084e990f152006450f025402130da2890f0805aa0104540f
  | 6, 25 => 0xd339e1dcf545a6571ce32224f9ea4138222080771030108320dcd540ca00d25
  | 6, 26 => 0x554220d031303b5089965970d050808030d0b7103189c9b6f1d024e5401080f
  | 6, 27 => 0x3a03d1025403321d32060f03d0480f65086522c801089aa708860d9b13089e71
  | 6, 28 => 0xd32289710f18d254010e1307654e253a5403b5250f010122710d090827080d19
  | 6, 29 => 0x180865b50d71ad2501010d450f22ad03a49b650f03135438ae08650d08d4a604
  | 6, 30 => 0x6272203094e450833a7a8a5ad1dd5059f54012708036508329f0c32a522c807
  | 6, 31 => 0x180d18063f860699ad25022703548a0f72979f0f0fd7d40d038054591806d699
  | 6, 32 => 0x81d65030d18be0d65150e040d979c083203083203ad07381fd8049fad40250f
  | 6, 33 => 0x9b54545465710d4e0d0813040d209b1d9c9ea70b010332540808220350509c3a
  | 6, 34 => 0x5d0132018934da3c9c4f021f1d012e6c011d0fd90c22a7230808320801131308
  | 6, 35 => 0x4e02083f5f4f653a2008257e041f5422327a9e20a0365f340d9b0d330d060154
  | 6, 36 => 0xbad8ba3f01011854092236253201033f083a059bc8b203540f034565659fa84f
  | 6, 37 => 0x103541d3203250d0233034e01259e250f0e2290c4047c3636b50f0d970fa723
  | 6, 38 => 0x8c8080872d7d41d1d039e080e0f9f4d99ada31ddb899b0801a0032503086518
  | 6, 39 => 0xa3b5a40825090d139a13012518060f010438a70189089f749e2d36a00cae01dc
  | 6, 40 => 0x3203229faa06a90d57d19b540f451865ac4f28062118dd4f32655332013f4fb1
  | 6, 41 => 0xd09aa08082d08019f01ba060899cf1d500132c81819a208b20d012213aed865
  | 6, 42 => 0x5c1d6554df0308080d0820de383d2208320305b5c4030118251d22320e650f89
  | 6, 43 => 0x23d7d43f9b251d541d4fa0a4081dae659b289e22a8b20803220808cf0125549e
  | 6, 44 => 0x60220325a21de022b70101080832080808320fae650103650325077c72324e03
  | 6, 45 => 0x3205d7220f9f1d080725651d08226c08081d1fb73fae0f894f1dbab7050eae1f
  | 6, 46 => 0xf3299b2540f0f9fb503650101011d7f061d0f22053c039b1f18a354c4389f3f
  | 6, 47 => 0x899a40f01ad97031f1803a39e54e132080c131db5930f0f9e1d2e2eaf0f039a
  | 6, 48 => 0xad3272229b01220f321f0f0f06e2090213083665088601080f65080f0818080d
  | 6, 49 => 0x239e9cae650fb2a29c03c4655c5c03a20d03b50808cf1d810328089ee354a008
  | 6, 50 => 0xb7a37f543c05a4992e089e08b21f08e41f08aa0f9f0d9f2201010d0303a2a203
  | 6, 51 => 0x22254323203084f360172032232d40d9f0fa2229f0d71030d055418d6320d4f
  | 6, 52 => 0xe601016c220d2d200d03a20d0d033c0d0e3daa9f08250e0db5e5656ca9229c03
  | 6, 53 => 0x2f1801010125b940650e0803083f084f9e1d0889080f0b0e3d03150fd0080301
  | 6, 54 => 0x854a103651d7c252e0da01d23220208030e9eb9089f25d30f3233030da30103
  | 6, 55 => 0x990fa708089fa7e754991008019a03a99901a44e039eaf054e039e01250e1f03
  | 6, 56 => 0xb09011d09c320a7ae03180f32320db54f0f1308031d1d0d0318a72208322e03
  | 6, 57 => 0x13a302450f549928011603320d71010801250103ad0103a63cb1b58908d8180d
  | 6, 58 => 0x808440802329a2208019ecf650f0d54185403ba01099b0913650854e80d0865
  | 6, 59 => 0xfaf0322052565a00b2e70a703540899543b3b22715422b98954b50e22012525
  | 6, 60 => 0x540e0d89080da2ae1d08250d080f320b0d030d031b095403b1cf0d0f1522a2a2
  | 6, 61 => 0x652d4f010871d7d41d0f540d082e0d0308ade9250b542265084f
  | 7, 0 => 0x81f97eba2220322ea0d0d01220f229b54a30d03089a2297a2229a650d9f01aa
  | 7, 1 => 0x22220d250d03a30d03990101250d0122ae659fed221f990801012297ec9f0da4
  | 7, 2 => 0x650deb01220f0808ea0803d8ae650189edeba2ea2208ae65a4a2eda008220303
  | 7, 3 => 0x808089f0f010dea0f1f036599a2220d65eba22254ea08990deca30822221d25
  | 7, 4 => 0xd081f9f22ec0d221faaa0030303080d2225039f9c03250808a22222250d2554
  | 7, 5 => 0xd540825a70d2508ed0d9f9903039f081d2208220f9f01011fa2010f2299250d
  | 7, 6 => 0x80fa00f08019908039e0f08030d2203080d080399030d0dec030d0d220301a2
  | 7, 7 => 0x3080d1d0d22229722aa25710d0d0d0f019c0d08aa540d0d0d22220d0d0f2522
  | 7, 8 => 0xae0fa7010d9e0108220f22250808aa220d220354229caa03a00d089c0f08320d
  | 7, 9 => 0xf25220d222232080d01320f030d1d220f9a03322208080322030322a01d030f
  | 7, 10 => 0x320d1d22320d080d1d1d0d08999e0f22a40108229908080322031d0897010101
  | 7, 11 => 0x308080f0308080f1d22320d892203010d7103320d0354ae650808ed0fd80325
  | 7, 12 => 0x80d0d039f0f030d0d0d221f08710322d89ba754011d03320d221d6508010122
  | 7, 13 => 0x9a030d0397d80808010d0d0d08710d039e0f080d0d039e320d9f220825089a89
  | 7, 14 => 0xae65a708ed0d22d80da322890d0d0d6571228925229b71540f0f0f080d2203a4
  | 7, 15 => 0xda7eca49c22659f220d080d0da7089a9b9c0354080f0d890deba222a3ea2225
  | 7, 16 => 0xd
  | 8, 0 => 0xd220d220d0d22220d
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 12 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_43 roots_43 6 s ws hint
  | 1 => checkCutEntry dom_11 roots_11 5 s ws hint
  | 2 => checkCutEntry dom_26 roots_26 5 s ws hint
  | 3 => checkCutEntry dom_51 roots_51 7 s ws hint
  | 4 => checkCutEntry dom_35 roots_35 5 s ws hint
  | 5 => checkCutEntry dom_58 roots_58 6 s ws hint
  | 6 => checkCutEntry dom_27 roots_27 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 8 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_59 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_43 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_11 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_26 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_51 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_35 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_58 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_27 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_59 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_59 goalM u ys) : RunD dom_59 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_59 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 32 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_32 : ∀ i, 32 ≤ i → i < 43 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 11 32 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 43 → Z 4 i = true := (range_split z4_0 (range_split z4_16 z4_32))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 32 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_32 : ∀ i, 32 ≤ i → i < 48 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_48 : ∀ i, 48 ≤ i → i < 64 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_64 : ∀ i, 64 ≤ i → i < 80 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_80 : ∀ i, 80 ≤ i → i < 96 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_96 : ∀ i, 96 ≤ i → i < 112 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_112 : ∀ i, 112 ≤ i → i < 128 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_128 : ∀ i, 128 ≤ i → i < 144 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_144 : ∀ i, 144 ≤ i → i < 160 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_160 : ∀ i, 160 ≤ i → i < 176 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_176 : ∀ i, 176 ≤ i → i < 192 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_192 : ∀ i, 192 ≤ i → i < 208 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_208 : ∀ i, 208 ≤ i → i < 224 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_224 : ∀ i, 224 ≤ i → i < 240 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_240 : ∀ i, 240 ≤ i → i < 256 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_256 : ∀ i, 256 ≤ i → i < 272 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_272 : ∀ i, 272 ≤ i → i < 288 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_288 : ∀ i, 288 ≤ i → i < 304 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_304 : ∀ i, 304 ≤ i → i < 320 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 304 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_320 : ∀ i, 320 ≤ i → i < 336 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_336 : ∀ i, 336 ≤ i → i < 352 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_352 : ∀ i, 352 ≤ i → i < 368 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 352 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_368 : ∀ i, 368 ≤ i → i < 384 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 368 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_384 : ∀ i, 384 ≤ i → i < 400 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_400 : ∀ i, 400 ≤ i → i < 416 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 400 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_416 : ∀ i, 416 ≤ i → i < 432 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 416 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_432 : ∀ i, 432 ≤ i → i < 448 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_448 : ∀ i, 448 ≤ i → i < 464 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 448 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_464 : ∀ i, 464 ≤ i → i < 480 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 464 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_480 : ∀ i, 480 ≤ i → i < 496 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 480 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_496 : ∀ i, 496 ≤ i → i < 512 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 496 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_512 : ∀ i, 512 ≤ i → i < 524 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 12 512 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 524 → Z 5 i = true := (range_split (range_split (range_split (range_split (range_split z5_0 z5_16) (range_split z5_32 z5_48)) (range_split (range_split z5_64 z5_80) (range_split z5_96 z5_112))) (range_split (range_split (range_split z5_128 z5_144) (range_split z5_160 z5_176)) (range_split (range_split z5_192 z5_208) (range_split z5_224 z5_240)))) (range_split (range_split (range_split (range_split z5_256 z5_272) (range_split z5_288 z5_304)) (range_split (range_split z5_320 z5_336) (range_split z5_352 z5_368))) (range_split (range_split (range_split z5_384 z5_400) (range_split z5_416 z5_432)) (range_split (range_split z5_448 z5_464) (range_split z5_480 (range_split z5_496 z5_512))))))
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
private theorem z6_128 : ∀ i, 128 ≤ i → i < 144 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_144 : ∀ i, 144 ≤ i → i < 160 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_160 : ∀ i, 160 ≤ i → i < 176 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_176 : ∀ i, 176 ≤ i → i < 192 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_192 : ∀ i, 192 ≤ i → i < 208 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_208 : ∀ i, 208 ≤ i → i < 224 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_224 : ∀ i, 224 ≤ i → i < 240 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_240 : ∀ i, 240 ≤ i → i < 256 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_256 : ∀ i, 256 ≤ i → i < 272 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_272 : ∀ i, 272 ≤ i → i < 288 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_288 : ∀ i, 288 ≤ i → i < 304 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_304 : ∀ i, 304 ≤ i → i < 320 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 304 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_320 : ∀ i, 320 ≤ i → i < 336 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_336 : ∀ i, 336 ≤ i → i < 352 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_352 : ∀ i, 352 ≤ i → i < 368 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 352 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_368 : ∀ i, 368 ≤ i → i < 384 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 368 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_384 : ∀ i, 384 ≤ i → i < 400 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_400 : ∀ i, 400 ≤ i → i < 416 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 400 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_416 : ∀ i, 416 ≤ i → i < 432 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 416 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_432 : ∀ i, 432 ≤ i → i < 448 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_448 : ∀ i, 448 ≤ i → i < 464 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 448 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_464 : ∀ i, 464 ≤ i → i < 480 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 464 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_480 : ∀ i, 480 ≤ i → i < 496 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 480 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_496 : ∀ i, 496 ≤ i → i < 512 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 496 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_512 : ∀ i, 512 ≤ i → i < 528 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 512 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_528 : ∀ i, 528 ≤ i → i < 544 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 528 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_544 : ∀ i, 544 ≤ i → i < 560 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 544 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_560 : ∀ i, 560 ≤ i → i < 576 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 560 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_576 : ∀ i, 576 ≤ i → i < 592 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 576 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_592 : ∀ i, 592 ≤ i → i < 608 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 592 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_608 : ∀ i, 608 ≤ i → i < 624 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 608 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_624 : ∀ i, 624 ≤ i → i < 640 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 624 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_640 : ∀ i, 640 ≤ i → i < 656 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 640 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_656 : ∀ i, 656 ≤ i → i < 672 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 656 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_672 : ∀ i, 672 ≤ i → i < 688 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 672 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_688 : ∀ i, 688 ≤ i → i < 704 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 688 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_704 : ∀ i, 704 ≤ i → i < 720 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 704 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_720 : ∀ i, 720 ≤ i → i < 736 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 720 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_736 : ∀ i, 736 ≤ i → i < 752 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 736 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_752 : ∀ i, 752 ≤ i → i < 768 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 752 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_768 : ∀ i, 768 ≤ i → i < 784 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 768 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_784 : ∀ i, 784 ≤ i → i < 800 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 784 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_800 : ∀ i, 800 ≤ i → i < 816 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 800 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_816 : ∀ i, 816 ≤ i → i < 832 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 816 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_832 : ∀ i, 832 ≤ i → i < 848 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 832 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_848 : ∀ i, 848 ≤ i → i < 862 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 14 848 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 862 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split z6_48 (range_split z6_64 z6_80))) (range_split (range_split z6_96 (range_split z6_112 z6_128)) (range_split (range_split z6_144 z6_160) (range_split z6_176 z6_192)))) (range_split (range_split (range_split z6_208 (range_split z6_224 z6_240)) (range_split (range_split z6_256 z6_272) (range_split z6_288 z6_304))) (range_split (range_split z6_320 (range_split z6_336 z6_352)) (range_split (range_split z6_368 z6_384) (range_split z6_400 z6_416))))) (range_split (range_split (range_split (range_split z6_432 (range_split z6_448 z6_464)) (range_split z6_480 (range_split z6_496 z6_512))) (range_split (range_split z6_528 (range_split z6_544 z6_560)) (range_split (range_split z6_576 z6_592) (range_split z6_608 z6_624)))) (range_split (range_split (range_split z6_640 (range_split z6_656 z6_672)) (range_split (range_split z6_688 z6_704) (range_split z6_720 z6_736))) (range_split (range_split z6_752 (range_split z6_768 z6_784)) (range_split (range_split z6_800 z6_816) (range_split z6_832 z6_848))))))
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
private theorem z7_240 : ∀ i, 240 ≤ i → i < 255 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 15 240 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 255 → Z 7 i = true := (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48)) (range_split (range_split z7_64 z7_80) (range_split z7_96 z7_112))) (range_split (range_split (range_split z7_128 z7_144) (range_split z7_160 z7_176)) (range_split (range_split z7_192 z7_208) (range_split z7_224 z7_240))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 16 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_16 : ∀ i, 16 ≤ i → i < 23 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 7 16 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 23 → Z 8 i = true := (range_split z8_0 z8_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9 : ∀ i, 0 ≤ i → i < 1 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 9) : ∀ i < NN s, Z s i = true := by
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
def RootG (s : Nat) : Bool :=
  scr dom_59 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 9) (h : RunD dom_59 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_59 roots_59 goal_59 10 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_59 goal_59 := by
    have h0 : isConstB dom_59 goal_59 = false := by decide +kernel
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

end S_59

theorem low_59 : Lower dom_59 roots_59 goal_59 10 := S_59.noCircuit

theorem low_63 : Lower dom_63 roots_63 goal_63 11 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf0f0f0f0f0f0f0f0, 0, 4)] (by decide +kernel) (by decide +kernel) low_59

def target (x : Fin 6 → Bool) : Bool := (23925365293873014 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [5]⟩, ⟨.or, [3, 0]⟩, ⟨.or, [1, 5]⟩, ⟨.and, [0, 6]⟩, ⟨.or, [9, 4]⟩, ⟨.or, [1, 2]⟩, ⟨.and, [10, 7]⟩, ⟨.and, [8, 12]⟩, ⟨.not, [13]⟩, ⟨.or, [7, 11]⟩, ⟨.and, [14, 15]⟩], 16⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 target 11 :=
  ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

def ptN (r : Nat) : Fin 6 → Bool := fun i => r.testBit i.val

theorem row_data : ∀ r : Fin 64, dom_63.testBit r.val = true →
    roots_63.map (·.testBit r.val) = List.ofFn (ptN r.val) ∧
    goal_63.testBit r.val = target (ptN r.val) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 target t → 11 ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ roots_63, Avail mask256 roots_63 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots_63 hfan 0 roots_63 roots_63 rfl hsup0
  set out := (execN C.gates roots_63).getD C.output 0
  have hout : out &&& dom_63 = goal_63 &&& dom_63 := by
    apply Nat.eq_of_testBit_eq
    intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    cases hd : dom_63.testBit r with
    | false => simp
    | true =>
      simp only [Bool.and_true]
      have hlt : r < 64 := by
        by_contra! bad
        have z := Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : dom_63 < 2 ^ 64)
          (Nat.pow_le_pow_right (by decide : 0 < 2) bad))
        rw [hd] at z
        contradiction
      obtain ⟨raw, truth⟩ := row_data ⟨r, hlt⟩ hd
      have h1 := execN_bit C.gates roots_63 r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [raw] at h2
      have hgd : ((execN C.gates roots_63).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates roots_63)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (ptN r)).trans truth.symm)
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates roots_63).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hd63 : dom_63 &&& mask256 = dom_63 := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& dom_63 = goal_63 &&& dom_63 := by
    rw [Nat.and_assoc, Nat.and_comm mask256 dom_63, hd63, hout]
  have hncT : ¬ IsConst dom_63 goal_63 := by unfold IsConst; decide +kernel
  have hnc_m : ¬ IsConst dom_63 (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hd63]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hwsD : ∀ w ∈ ws, Avail dom_63 roots_63 w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 dom_63, hd63]⟩
  obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hd63 hd63 hnc_m hrun (show NatReach dom_63 roots_63 0 roots_63 from rfl) hwsD
  have hL := low_63 q next hq (avail_of_eq houtm hav_q)
  show 11 ≤ t
  have : C.gates.length ≤ t := hsz
  omega

end PEqualNP.Outside.V_meta_128198__k11_aux

theorem PEqualNP.Outside.V_meta_128198__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (23925365293873014 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (23925365293873014 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_128198__k11_aux.upper, PEqualNP.Outside.V_meta_128198__k11_aux.lower⟩
