import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_102264__k11_aux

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

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xfffff0f0ff000000c000000000000000fffff0f0ff000000c000000000000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xfffff0f0ff00a000c000000000000000fffff0f0ff00a000c000000000000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_126
def pairsG : List (Nat × Nat) := [(24, 88), (26, 90), (28, 92), (30, 62), (30, 94), (36, 100), (38, 102), (44, 108), (46, 62), (46, 110), (48, 112), (50, 114), (52, 116), (54, 62), (54, 118), (56, 120), (58, 62), (58, 122), (60, 62), (60, 124), (68, 100), (70, 102), (72, 88), (74, 90), (76, 92), (76, 108), (78, 94), (78, 110), (80, 88), (80, 112), (82, 90), (82, 114), (84, 92), (84, 116), (86, 94), (86, 118), (96, 100), (96, 112), (98, 102), (98, 114), (104, 108), (104, 120), (106, 110), (106, 122)]
def r1sG : List Nat := [24, 26, 28, 30, 30, 36, 38, 44, 46, 46, 48, 50, 52, 54, 54, 56, 58, 58, 60, 60, 68, 70, 72, 74, 76, 76, 78, 78, 80, 80, 82, 82, 84, 84, 86, 86, 96, 96, 98, 98, 104, 104, 106, 106]
def r2sG : List Nat := [88, 90, 92, 62, 94, 100, 102, 108, 62, 110, 112, 114, 116, 62, 118, 120, 62, 122, 62, 124, 100, 102, 88, 90, 92, 108, 94, 110, 88, 112, 90, 114, 92, 116, 94, 118, 100, 112, 102, 114, 108, 120, 110, 122]
def mpG : Nat := 0xfffffffffff
def pool6G : List Nat := [116746778210404, 94687759066200, 116918914930800, 83821360725592, 59503926335550, 94807615494256, 63971027867710, 92617584833112, 116918612940912, 114711301872240, 85959982864484, 64005052061758, 50708168857662, 116806907746404, 50707833313342, 64005387606078]
def xsM : List Nat := roots_126.map (· &&& dom_126)
def goalM : Nat := goal_126 &&& dom_126
def NN : Nat → Nat
  | 4 => 6
  | 5 => 52
  | 6 => 115
  | 7 => 31
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xe836bc47af6ccab0af5782cd4077e1db24dae5e90e1b9a7b
  | 5, 0 => 0xed582a14e518721bd804597fcad836f1c8d80584c6b798ffc2579abab2946dd2abd6bdafaaccb996a0b02b169d5f6d079a22bb8096936fea929743588daa37a589456e4688c05c047327a8d66c39fe0a6bee06a369adc0c367b922fd5aa639df59587bb94e79b3c14ab338034a18aba94986af7147ff72e2479397054570ca414411d1de3ff133ec3b69e30b3a118edc29f775de280c2912247abfb322cc99f7229f719d2209d1c42002c18e1c058d2b1a24ab24175ad2bb16c37c0611b368a20bd0de450a5cef3c0947689000ecc170
  | 6, 0 => 0x60b214fe5ef32e045de930955a484c8b59c88df7556cd20e54c670e0548c194f535ce4495204903b4f3ab7d24f1910f24c14425a4968b5424900c2cb47d0e34d45a37942447971ea427ffe9d4121a49938ed4b97365b989034efbed133afad743225e668321fc6b1313480692f2285752f0393302cc3c1982c0bc92f2b54ef422a39445f29f9e92f29bc494728dd5a3c27436743233de51b1fd30ae51f376cbd1e7f40b41c041e2e1b5ec6e9194f897817bcb8091756431314e06d2413cdc372135a9b8511eec1c611d0d48810878fbf0fcd62960dc611840bd32a630bd0de45089e33210882b9170794ed70062913b104f3b3ee0466d66f019cfe060114de3f
  | 6, 1 => 0xf76ec4dde0379701d37497c9d277d193d0d2d7bacd301b53ca6240cec9dcc0d1c5920f95c47512ebc3a3c821c141bd9bbdccd183b6213bcdb4e3993eaffe837bac59e2bfac45e05a9fe2d8ea9d1a1e159cb0224b938cfe1e929743589151a8c790e8d0e190a725958eac80a888e6c6878870eb7687a1985283f0f7ea812f92d38107a8558091dd527eed980b7bbcf7f8793f9b257829dace77c76deb7541fa40721a0e6b70baa95f70b5af5c6b69b9de6a12ba9469a9113f6806fd8b67d0031b66e4770a6554d610646b093c
  | 7, 0 => 0xdd5a9d66d37497c9ce5d6c26c9dcc0d1c4b9451aa95904f99eb586be91edaff88a8e202883f0f7ea77c76deb743552236b3ea211635d6ed160b05f5654c670e04900c2cb45cf79b54121a499407e18383b20f4e134e3af23313480692faee1db2ebb9d352cdfff6127880699183a16db17d70c3014e06d24112cbf77
  | 8, 0 => 0x14e06d24
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaa0000aaaa0000aaaa0000aaaa000141414140000000014141414000000002200220022002200220022002200220055555555550055000000000000000000aa00aa00aa00aa00aa00aa00aa00aa0141414141414141414141414141414142aaaaaaa80000000222200000000000055550000555500000000000000000000
  | 0, 1 => 0xaa000000aa000000aa000000aa00000101010101010101010101010101010102aaa80002a8000002a8000002a80000044444444444444444444444444444444aaaaaaaaaaaaaaaa000000000000000155555554000000015555555400000002aaa80002aaa8000202000002020000050505050505050500000000000000000
  | 0, 2 => 0xa0a0a0a0a0a0a0a2a2a2a2a2a2a2a2b55555554000000011111111000000002a802a80000000002a802a800000000044000000440000004400000044000000aaaa0000aaaa0000888800000000000154015401540154011001100000000002aaaaaaa80000000000000000000000055555050000000005555505000000000
  | 0, 3 => 0xaa00aa00aa00aa00000000000000000155554141555541400000000000000002a8000002a800000220000002200000055550000555500004400000044000000a0a0a0a0a0a0a0a0808080808080808000000001555555540000000155555556aaa80002aaa8000222200002222000055005500550055004400440044004400
  | 0, 4 => 0xa0a0a0a0a0a0a0a080808080000000014141414141414141414000014140000220022002a802a80220022002a802a8005050505050505050505050505050505aaaaaaaaaaaaaaaa888888880000000000000000000000015555555555555556222222200000000222222220000000055555555555555554400440044004400
  | 0, 5 => 0x8888000088880000888800008888000155554141555541414141414141414142aaaaaaa800000002a802a800000000000000000555555551111111155555555a0a0a0a0a0a0a0a0800080008000800155540000000000015554000000000002aaaaaaaaaaa8000000000000000000050505050000000004040404000000000
  | 0, 6 => 0xa0a0a0a0aaaaaaaaa0a0a0a0aaaaaaaa44444444444444444444444444444446aaaaaaaaaaaaaaaaaaaaaaa8000000055550000555500005555000000000000aaaaaaaaaa00aa00aaaaaaaaaa00aa014141414101010101010101010101010002a802a802a802a802a802a802a802a80005555000055550000555500005555
  | 0, 7 => 0xa000a000a000a000a000a000a000a00111115555111155551111555511115556222222222222222222200002222000055555555555555554444444444444444aa008800aa008800aa008800aa008801111000000000000111100000000000008aa88aa88aa88aa88aa88aa88aa88aad5550000555500005050000050500000
  | 0, 8 => 0x8888808088888080888880808888808000000000000000011111111111111112a802a802a802a802a802a80000000004440444044404440444044404440444088888888aaaaaaaa88888888aaaaaaab11111111010101011111111101010102222222222220000222222222222000055505550555055505550555055505550
  | 0, 9 => 0xaaaa8888aaaa8888aaaa8888aaaa888955115511551155115511551155115512aaaa8282aaaa8282aaaa8282aaaa828111111115555555511111111555555552020202020202020202020202020202101000001010000010100000101000002aaaaaaaaaaaaaaaaa802a802a802a8045454545454545454545454545454545
  | 0, 10 => 0x8888888888888888880088008800880141400001414000014140000141400002aaaaa802aaaaa802aaaaa802aaaaa8050505050505050505050505000000000a0a0a0a0a0a00000a0a0a0a0a0a00001540140015401400154014001540140002828282aaaaaaaa82828282aaaaaaaad4545454545454544444444444444444
  | 0, 11 => 0x222222222222222214141414000000001414141400000002000200020002000200020002000200055555555555500005555555555550000aa00aa00aa00aa00a000a000a000a00155555554000000014141414000000002aaaaaaaaaaaaaaa888888888888888891110000111100001111000011110000
  | 0, 12 => 0xaaaaaaaa88888888aaaaaaaa8888888955555555555555554141414141414142aaaa2222aaaa222222222222222222244444444444444440000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xe089114203c70b41a1860b4140c48840e18284406080804
  | 5, 0, 0 => 0x28382407d40101e0860b500283831c794007066cd0b500283823a2d400a0608e0b5002838f362d400a0e0890b5000c119342d400a1e08c8b5001c116302d400a0e0cb8b5001c1822c2d40072a086045143c1141601800a060898b5
  | 5, 0, 1 => 0x1c7822c2d40075a0861f5001c182582d400a0e0d58b500a818218a54007065940b500283834e2d400a069860050e3c121164580070494d0b50028398482d400706091915001c196362d40220e0c1165000c116322d450f04845806
  | 5, 0, 2 => 0xcc3860a2d4022141c11850028682182d400a0e0d90b50028782187943830c30880600403831c2d400a046588b5002819b602d5503043088060028382302d402a1e1860b50028182122d450304bc880600287ae182d400a066520b5
  | 5, 0, 3 => 0x143c30c1601800a0e0928b500d01821845400a0e60d8b5
  | 6, 0, 0 => 0x283830cd85b00141c1861c2d800a0e0c13916c0050304e060b6141c782182c8b8a0e0c1051601c00a680c10c16c000070608b0b5002838304645b00141c1b7182d8022141c1826cc0110a0e0c10e600283831c2c43000e0c121342d800a0e3c12116c01a8706086116
  | 6, 0, 1 => 0x1c18286685b00141c78c482d800a0e0c14216c00507060a08b6002838278c45b00442818218c1800a0e0861816c0050780fc60b6002838304f85b00141c1827a2d800a0609e3016c00807060860b600283bb04305b00141c12f622d800a0e0c10c16c005070609d0b6
  | 6, 0, 2 => 0x2838390905b00140c10c322d800a0e0c14716c005070609e0b600283830a905b000e0c136342d8007060871a16c00507060a30b6002838f04385b00141e282182d800a0e0c12f16c0110a0e086316002818618c05b000e0c624342d800a0e0c14416c2838304845807
  | 6, 0, 3 => 0x283d204305b00141c18ca22d8007043189a16c00507060a80b6002a78304bc5b00141e7020a2d800a0e0c30c16c0054d1e0860b6002838305305b000608630342d800a1e0863016c00507060a58b6002838278605b00141c182942d8022141c18218c00507920861f6
  | 6, 0, 4 => 0x2818242c05b00141c182462d800a9a0eb0c16c003830430d0b600885070609e3001554782182d800a0609e1916c005070608a0b6001c1b718685b00141c105622d800a060978b00c00507075060b60088507060a3300141c1d3182d8022141c1825ec0050706b860b6
  | 6, 0, 5 => 0x283830430f3000e0c30c1645800a0e0c15916c0000a0e08c0b5002838f04bc5b00141c182b02d800a0e0c14816c00507060ab8b6008850706186300141c1b6482d800a0e090b116c00507060828b6002838304805b00141c186782d800a0e0c10c52c003aa061860b6
  | 6, 0, 6 => 0xe0c106182c8b80141c782282d800a9a1c18e16c2950304305807002838318905b00141c182be2d800a0e0c11816c005070632f0b6002838305745b0a0e0c10c2201c05c540c10c16c005071e1860b6002838c48c45b00141c15b182d800a060873016c00383056860b6
  | 6, 0, 7 => 0x141c182c22d800a0e0c13cc0c005070609b0b6
  | 7, 0, 0 => 0x283830c305b0044283830431854d0e0c10c16e005070609e0b6141c18218c05be3141c182182dda8a0e0c10c16e00507060978b6141c182182f038a0e0c10c422dc507060863116e2838304fc60b7141e70304305b8a0e0f102182dc00a0e0c10c16c28383043028b7
  | 7, 0, 1 => 0x5c141c182182dc00a0e0c13616c2838304f060b7002838318905b22141c182182dc507065410c16e2838304305807141d50304305b8a0e0c106182dc00a0e0c10516c003830430d0b6141e00304305b8a0e0c10c167dc5550e0c10c16e283830431b0b7
  | 8, 0, 0 => 0x507060860b6
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 32
  | 5 => 46
  | 6 => 53
  | 7 => 53
  | 8 => 46
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 127 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 7 0) :: stateWires n (ids >>> 7)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xff00ffc1f000000c73e0c000c83031aff00fc00000f000fcf839f00f0f3c73fcff00003680000ff0000000
  | 0, 1 => 0xf801f00c0c206358000000f801fccccca36b5affffff00000ff0000fffe000ff000601800f0f300000
  | 0, 2 => 0xff0f0cf9ca7ff000036b40f00000f83800000003001a00ff0036800f000fc30300ff000000000000000fffe0
  | 0, 3 => 0xf000fc0000000fff3000000000003001a00ff003001a00f0f30635800ffff0001f00ff003681af000fc3031a
  | 0, 4 => 0xf0f30634000f0f3c701cc000fc3031fff0f0c38c03ffffff36b40000000fffffcc000036b40ffffff3031a
  | 0, 5 => 0xcc003681a00fff3c73fcff0000f838000ffffc94bf00f0f300318000000ffc00ffff000000000000006340
  | 0, 6 => 0xffffc73ff333335c94a5fffffffffe000ff00ffc00ff00fcfffff00c0c2063580fff0307c60ff00ff003e0
  | 0, 7 => 0xf0c039cffccff36bfaccccca3681affffff36b5ac000c8f831f000000368003fff37cfce500ff00c701c
  | 0, 8 => 0xccc236b5a00000036b5af000fcf8380c0c0ca3635accffff36b5fccc0c236b58cccc0036b5af0f0ffff3ff
  | 0, 9 => 0xccffcafff5ffcccfefebdf00fff3fffff33ffffc94bf003031c10a400c00006018fffffff839fffcfce3ef5b
  | 0, 10 => 0xccccca3031a00f000c701cf0fffcfff9f00f0f3c73e000f000c73fc0000f0f839fffffff38c1fccfcfb36b5a
  | 0, 11 => 0xc94a5ff000038c000000c000318ffff00ffffff000fcc039cff0000c73e0ffffffc94a5003300c9405
  | 0, 12 => 0xffcccaffffaffffffc73fcccffca36b5accccca00000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xaaff5cffd1f55a0a3d73e8c044c87231affffffadef7f055fcfa39f55f0f3d73fcffaaa3fffe8aaff5cadc17
  | 0, 1 => 0xa0555cfa11f44c0c256358aaff5cffd1fccccca76b5affffffadef7ffaaa3fffe8aaff5cffd1f55f0f3852f4
  | 0, 2 => 0xaa0f0c28c03ffaaa3fffe8f000a0fa3888044487211aaaff5cffd1ff055fcfa39fffaaa3adee0ffaaa3fffe8
  | 0, 3 => 0xf055fca8297ffffffadef7a0555cfa11faaff5cffd1f55f0f3d73fc00555c00017aaff5cffd1ff055fcfa39f
  | 0, 4 => 0x55f0f3d73fc55f0f3d73fcc055dc7231faa0f0c28c03fffffffffff00000052108cc888276b48fffffffffff
  | 0, 5 => 0x88cc487691afffffffffffffaaa3fffe800555c0001755f0f3d73fcaaaa00ffd08ffffffadef755a0a3d73e8
  | 0, 6 => 0x55f5ffd73ff333335894a5fffffffffffaaff5cffd1ffffffffffff55e0e3d73f80faa0305c605500a3002e0
  | 0, 7 => 0x5050f0d239cddcceb76bfaccccca76b5afffffffffffe055dcfa31f888800769083fbb378dce5aaff5cffd1f
  | 0, 8 => 0xccccca76b5a00000052108f055fcfa39fc4c4ca7635accddde76b5fccc8c276b58ccccca76b5af5f5ffff3ff
  | 0, 9 => 0xeeffdefff5ffcddfefebdffffffffffff33777d894b7113031810a400c04056118fffffffffffeecfce7ef5b
  | 0, 10 => 0xccccca76b5a00f050d711cfafffcfff9f55f0f3d73fc55f0f3d73fcf055fcfa39faa5f5c28c17ddfcfbf7bfe
  | 0, 11 => 0xaa0a0028c004040c052318ffffffffffff055fcfa39fffaaa3fffe8ffffffadef722331489405
  | 0, 12 => 0xffeeebffffafffffffffffeeffdefff5fccccca24a52
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 44 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 44 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 100 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 100 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 100 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 100 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 7 0) :: stateWiresD n (ids >>> 7)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 7 0) :: stateWiresS n (ids >>> 7)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 8 0 (NN s)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_126 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_126 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_126 == dom_126) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_126 goalM u ys) : RunD dom_126 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_126 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 6 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 6 0 = true)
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
private theorem z5_48 : ∀ i, 48 ≤ i → i < 52 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 4 48 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 52 → Z 5 i = true := (range_split (range_split z5_0 z5_16) (range_split z5_32 z5_48))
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
private theorem z6_112 : ∀ i, 112 ≤ i → i < 115 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 3 112 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 115 → Z 6 i = true := (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 z6_112)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 31 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 15 16 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 31 → Z 7 i = true := (range_split z7_0 z7_16)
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
def pairsG : List (Nat × Nat) := [(13, 77), (15, 79), (24, 88), (25, 89), (26, 90), (27, 91), (28, 92), (29, 93), (30, 62), (30, 94), (31, 63), (31, 95), (36, 100), (37, 101), (38, 102), (39, 103), (44, 108), (45, 109), (46, 62), (46, 110), (47, 63), (47, 111), (48, 112), (49, 113), (50, 114), (51, 115), (52, 116), (53, 117), (54, 62), (54, 118), (55, 63), (55, 119), (56, 120), (57, 121), (58, 62), (58, 122), (59, 63), (59, 123), (60, 62), (60, 124), (61, 63), (61, 125), (68, 100), (69, 77), (69, 101), (70, 102), (71, 79), (71, 103), (72, 88), (73, 77), (73, 89), (74, 90), (75, 79), (75, 91), (76, 77), (76, 92), (76, 108), (78, 79), (78, 94), (78, 110), (80, 88), (80, 112), (81, 89), (81, 113), (82, 90), (82, 114), (83, 91), (83, 115), (84, 92), (84, 116), (85, 93), (85, 117), (86, 94), (86, 118), (87, 95), (87, 119), (96, 100), (96, 112), (97, 101), (97, 113), (98, 102), (98, 114), (99, 103), (99, 115), (104, 108), (104, 120), (105, 109), (105, 121), (106, 110), (106, 122), (107, 111), (107, 123)]
def r1sG : List Nat := [13, 15, 24, 25, 26, 27, 28, 29, 30, 30, 31, 31, 36, 37, 38, 39, 44, 45, 46, 46, 47, 47, 48, 49, 50, 51, 52, 53, 54, 54, 55, 55, 56, 57, 58, 58, 59, 59, 60, 60, 61, 61, 68, 69, 69, 70, 71, 71, 72, 73, 73, 74, 75, 75, 76, 76, 76, 78, 78, 78, 80, 80, 81, 81, 82, 82, 83, 83, 84, 84, 85, 85, 86, 86, 87, 87, 96, 96, 97, 97, 98, 98, 99, 99, 104, 104, 105, 105, 106, 106, 107, 107]
def r2sG : List Nat := [77, 79, 88, 89, 90, 91, 92, 93, 62, 94, 63, 95, 100, 101, 102, 103, 108, 109, 62, 110, 63, 111, 112, 113, 114, 115, 116, 117, 62, 118, 63, 119, 120, 121, 62, 122, 63, 123, 62, 124, 63, 125, 100, 77, 101, 102, 79, 103, 88, 77, 89, 90, 79, 91, 77, 92, 108, 79, 94, 110, 88, 112, 89, 113, 90, 114, 91, 115, 92, 116, 93, 117, 94, 118, 95, 119, 100, 112, 101, 113, 102, 114, 103, 115, 108, 120, 109, 121, 110, 122, 111, 123]
def mpG : Nat := 0xfffffffffffffffffffffff
def pool6G : List Nat := [95894258997360, 117850601582692, 115711507643992, 95791582438477, 115815074781296, 65074852029502, 85959999704420, 60607749839422, 93721408205400, 117781882099789, 85891548663128, 51811505690686, 117884759991408, 93721006653028, 95860285137997, 95911824745560, 94687775912280, 91720341283952, 109226629027952, 117901939854680, 82597308689496, 118107830832472, 116746795053412, 60607750494270, 83821374426968]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 4 => 9
  | 5 => 156
  | 6 => 871
  | 7 => 1672
  | 8 => 612
  | 9 => 30
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xddd194cf94f8a26876865cdd69157f604e7678733e27f99d3950eba722e1dabe084d6937
  | 5, 0 => 0x3405696833f7876a33d4304033728e783348ee0133483573319e1fb0317e6e84316b374e30e0f77330613c2530132e262e2f91bf2dcc56bd2cd1f67b2c109afc2b8a511327aa7c6e276062af2510278f2349c1b522add2242137785220a65c572016111c1d74d31f1d46a6901bc884371b977c531b47d9721b1a89251b011a8919c56aa318ae26df18aabd47155f6ad01522dc4913b0c1b412f4216a119952ab100188290f7e3dc80f67bdf40f321b680f2804ad0eaccbfd0d25d6ea0d145fd60bcfa6e20a7129d809f0819708f6a53308cd199908523a960695386405029a6b04f255eb04af4ee302c538530294c8b40284a2ec027275510117bd0600a9a595
  | 5, 1 => 0x94fa1d1392e7f70e9200f75990bce7f58f507ee88e8cd1d98cc837b08bccd06a8840978986ea918684e8e1048170910d815fa5d57809514376e66a0d74f8f25573d2585e71f603b171f067cb7039a7016ee787496d7f526b6cee548a6c5b697c6b3fab6e69bcafd168a64728650c84a163dccac2624ab869614428e55d0bffeb5c3aeaa7597d289d566c3923560af98c54dc605c52edb48250bb2779505163bb501c83394ee5694a4d73599f4cce0a734abc8e524a692a194a44292349bd228447ea36bb4669eea945596ad9440d63444366d01a42b4e83a422f186641d67ae74091334e3e1a4ded3e175fe53d172f933c84806e3bb446db3757aa9d35909c03
  | 5, 2 => 0xeda59010e2b9b23de0609d3ec8c50681c5ef05cbc45d00bcc21c29c9bfff9ac1bfc8be69bc57aed5b90fab3eb5e16af9b548d92ab4a92a2bb29d84c3b27a5763af048baaaced59c2ab8586f1a90fc9d6a57711baa5656096a45726f8a38830839d34d14c9d33b6089b2d13b39921ab5e
  | 6, 0 => 0x9925fae097313b7095df7ea0956396f0929b56708af8a370898bd4908842f7208680d580863b3ff085a0a3d0841e5ce0834babf082eaf3d0828db7708064d6807f0117207ee1a7607cd26a607cbc99307b4f4470782753b0743c7920729071506fd25fd06e4f9a306cc5420067d6c07061a405d06181b630600066c05d6ca4e04b3d5d6047958ca0465146c04635db10453b61d0452a9eb044f42d7041fcc3e041cb524041575c103eb20ac0352a350032c7fcd02f90f6202e4648302c8a65702ab43580261b28e0229d7b001ead5c401c6b55201907279017ffa89015559cd014e016301219ede00e63abe00d235d30075a9000062c82d005d720c00313f14
  | 6, 1 => 0x1437261414049f3213d9206113c2c3e913c0e4d513ba53d51382e79a133958aa13311683130099d9124c79e9124c66791208125311eeeac011ee5d4411eb650111a6ed7a119b9431116ec174114bc54e114ac358114000a21136d5731083c4f60ff21c7f0feea7f80fbb9c320fa42a030f8157ff0f7992360f67dc600efdc3110eaccbfd0e65cc8d0e540c240e36ad0e0e254f010dfdc9e40db5221e0db15bcd0d61fcdf0d1ef11c0ce0f8200cde81630ca54e5f0c78fc8a0c68123a0c65d5ee0c4fc9180c4eb0900bf3b6e00b5b952d0b52c7690b52a1470b375bdb0b1fa1890abdc0df0a87ab770a8341870a6fb2e00a46854a0a37119a0a0a612c09f86418
  | 6, 2 => 0x1f8354b01f76d1001f6738dd1f64f9e21f6176ec1f477a551f23ed5e1ec59b391ea5a68d1ea083ca1e8986441e7bda661e572e2b1e3e605e1e09e8df1de433d31dd748c61d93498d1d7b666a1d78fa911d6b9a131d2442c21d0ceee31cb19c3f1ca7590f1c32ffa11c21906c1bcd58601b3ef74b1aedb8081a8432861a60bf711a5c3e8619fcef7619caa35219c29e8519bbb2ab19a2f81d1930adba191bcf3418fa96b0188c4aed186a9c541817e2ee17f6bf5a17f33b3217c7785a1789ef5e17554252174efe1d1705de2116acae381679f3b21666721716641f9a161cb837161266161610cb951599359414eae92314aafaf3149f8aba147efb6e14705970
  | 6, 3 => 0x29b5487e29b05f1429a93165295829c1292011e128bbb52328887f99286af7382856f433281cb3da2806c3822806c1db27c0e7b127bb723027aa7c6e276062af2727bfcb2726cca4270d9af6270d2e0e26fd19df267b4c572656c00225d6942325b3365325a2c5cf257e2727252e78042522573224cc3112249bf49f242c30bd2419a73e240076eb23f77b7723f63e7d23e7ae18237e8f152340942822fc74e222de835322d7b9bb22a31fad2287d5f3227f91d7224655f9223bf2bf21f8890d21f79a6621e9184021d97f0a21b7d7222185a0a72101b84b20a9a7d4205d20be203a5e31202af72b2006b8cc1ffcacb41fe157251fc67da81f9c4af31f885b95
  | 6, 4 => 0x33a66656339fadf7337fb3e9336a8eb73341b13f331a16a132db236132c8daff3297ed4f3237344432100f32319ed20f316dd9c531359af93114d51631038b2a30dc548930d4786330c9ea0130c8bddd307eec2a30613041305f99e9305d684a30209fd52ff5765e2fe8296a2fe1b5352fcc29482f88399f2f654a5b2efa79d32ee056d82edb50ff2ed337b12ed0856e2ecf15342ea383e62ea370762e14d65c2e1031a52db311b02d8027b62d6dfa1b2cdcea402cbbca5a2c7bc1c32c6b70b12c5aabf92c5856902c407c392c4006712c0b55da2b9997202b84de2a2b7b6e892b6f263f2b0fdee22aca3bc32aa50ad72a9be54b2a7907f32a206e882a17ad10
  | 6, 5 => 0x4000b07f3fcf2fc23f9b30a43f849cf83f1d5d3d3f0fb97b3eeca5913ed12ad83ea636f63e99ef9e3e2824f73e0ce5ae3e03299b3dc53ec43da28bd63d81f1303d641b473d552bb13cac987d3c6761953c4089f13c37503e3be836963bbe42da3bb57b703ba3bb653b9c2f3d3b7c76223b6cf0573b530e853b233d3a3ada70e63ab440f93ab204ad3aa4eca93a23897739f300b639c05bfd3949682c3948ccd739227dda38db27a8386e5ce6384db1653846918c37e1ea7f37dbcef537be242737878bda37843ee8375798b93701c37136bbd33436ba26563621d960361c373c35dc0fad35b2b93d357f75bc350968e134ecf0363416e949340e11bd33d9ad57
  | 6, 6 => 0x4fb4af334f8c93cc4f55770f4f411bca4eebb4084eb8470f4e85b5004e7f58e24e6c99324dcf16744dc6e9294da0abbb4d8ca4f64d3256a64ce98eb34cb1e7d34c1573b74b1a9a714a898e724a722e714a60501d4a219f0049733e6748a5a7e448872cd548401b4547f345094794f8b4475b38634746e5e3470e090c46a1efa3464fa9de46435e3c45fbb10c45b7880e4575970f4554ad2c4500ee6944c2fa4444adf7ea44691f0043f83b0143d3ab2943acb822438f24ff4340c8ab431ea8aa42a065814292646f427ad24d4267b6d2423904f1420d139441d3f9974179612f411a644b40dfa0de40d04a8c40b313ba40ae6cfa40a8f65440948b8940036f8e
  | 6, 7 => 0x5db9bf125d90befa5d8c6fa05d408dc75d3e995e5d09fde35cec66165cd8e8ee5cc846905cc523f45c0c814d5bde2c915bba091b5b79c0fb5b74028d5b458e435b203e1a5af083a95adab1be5aa162695a2a9328594311d4592eb285591270ca5910660458c0880a5835fb38581a854657a07cf8570b4af656ce235256b3c6ef566c392356594c9c565162f855db706155bd240055b599ea54f64a0f54e52ff354e4eb8f54ceb47854c98490549143af548b8840540df61753f9b25953b31549538d40895385136a5316d60a52edb16152a601385265d5fd52152ad951ef1da351cbd15551c0945b51b7d13e51328b71511ec499507c2b1150070ce84fd9863b
  | 6, 8 => 0x6ab985b66a8b06d96a7e9fb56a246fe26a188c0869ab5da468fdab2e68e9569368e6fd9e68e03a3d68bfb25f68a8d97568a447f8687e9686684d1b54682923d767f9cb5767b553d0674139a96706e77b6702281166f8c58466f1047366d305f9669f8c7d665b864d66506546664eba026631ae7d66169b51660a52e666038cc465f3b1c165aff45f65854770653242af650f451364ddaedf64cceaec645b74886458e7ed63c2386763b242606387d8996375c9ce629d1c43628364e561f9e7ad61c5e7e461b6bd766143bcdd61190ac96106a80560e2737c601e514f601723f25ffebe4b5f89cc595f821c7c5f14af785eddcfe05eaae6cf5e4cc7ef5dbe5cb9
  | 6, 9 => 0x7ba544237ba217f97b48b2357b17b0887aea22ad7ae8deec7abdd5447ab705167a78f9577a570d2379cd74b179c3d2ce795e3f35795a1eb8789e7314789afcba7845aabd7810f791776d149776f6229776e0827276bf3d9576b1026a76942ee575e6843375e2df4975cccc127546fb5275212808749c57667457e8f4739da2f8738d2591734e8972730d3cae73036c7672d674c572bda8127239d83170f074a1706e2e007039a70170360f0b7009635a6ff9ffd66fecffae6fdc21006fc630a86fa626a96f6aa4666ee75c656ee0ba486d72a3796d6232f56d4ec5e76d4d492d6cee548a6ca0db456c7b9cc46c6528196c1393fc6c096dff6bab9f066b549771
  | 6, 10 => 0x8cdb9e198c242d618b24c0c48b196cc88a42039189a98ede8970b7f9890e09fe88ff5fd28868637a87df844d87633c7a87110c32870571c0865e3c6785b680a385654a2584d0411984cc852584bf38558460d42d845fa809843da02a837db000836f92b4836b2d9e834278ce827171d3821c0210817bd17a815e3d2c80f48f6b80dfc1c580bada8780b60a6680a7dcfe80a55a3d8081a4cc8058096e800c6c327ffbadbb7ff2ef657fd678f87fc6f6717fafc5157eeaaf787ee81d767eac98b87e5d9a6c7e14a6897e13e55c7de191a77d8561c17d7eabc57d50f09b7d401c5e7d03e3fa7cd0eb8e7c7e62af7c6c14b97c06c20b7bf1e1be7baff1f07ba66fb2
  | 6, 11 => 0xaada023baa1fd181a9f110cfa9d7a3f5a99c9a41a801e1eca7ff80f8a78931fda77118c3a647a4bda55f79f6a49c612aa38271c8a31c7744a20a6932a1cd4782a1bdc4a9a0cfd32aa04b8a85a03c5d07a013f0119fb859d99f1d32899f10b2649f09c8409e9e5d599c40de049c30fb329bdfc91c9b69fad99b21124d9aeb02749a266f479a25432399efa40699cd5d7a997d251b98945a6d9837d645980424f297c67a0e97358552971bffdb96d4b9ce963ab99996023ac695fcfd8c94d9ad7194a8fbd9941812cf940fea7893cc176893bb635d93244acf921fbd4391ce773f91b4c06d91b1e84290e4205090952a70907e80cf8e427e658db5f20b8d5e4974
  | 6, 12 => 0xce32ed67cc3dc148cc2a5d71cbc1d730cafdb21dcab14746c93a3d31c933d22bc916b237c84dee38c82f3ad2c8237359c7f78db6c79ecbfbc73ae1bdc6dbdd38c675f673c53e18ebc4e17609c1cdcb3bc1c67f37c1bdee8fc14bfcd4c103892cc067cfb8bf557c39beee028ebcb0bba9bc02867ebadc8891babd21f8b9d87749b96108cfb943e09ab90ee716b8b63bdab8a6d15eb88c994db79c718ab7430580b6e92a3cb6b3bcdbb6a0276eb5e6d949b5768b85b5212f16b3ca546cb1d47ff8b1c02771b14341cfb0e946c2afe465ceaf29a3c0aeeb3549aecc446daeb75b7aae9058baae1a5dd9ade12165ad5cf0ddad419d45ac9832e5ac6b0d61ab7a04c2
  | 6, 13 => 0xfde4b463fd80c29afc491ef2f7be7622f6d62873f6aaa26ff35e8ec8f155d5edf089ee23eef3cc57eb2b6b3eeadfc5f2e7d6062be768ec66e750de15e6a74f96e58f2ec2e508611de3f06858e3577c44e27369a8e22d9c04e1939420e0609d3ee00713a9ddc49920dc5f7956d866754dd82d74ecd7dcddcdd7bf5b53d73bda96d464da3ed29a0bffd2412f50d1da0012d0aae6b0ce977c20ce522e14
  | 7, 0 => 0x4dcf27104d04f7504cea11f04c8ed370481648f047e33be0472b37b046c56c70453a716044f8bc2043be55e0439375003d1490503bc41f303b6601303b4ae7b039d8bc8039ca40c0393a4050388305a037b8987035deb4a03490a24032b7c5c031c44c0031333420313303703037fac02d80ab902d6b59702c735ee02bae01d02b5072002a5da07029cf2ff0285c8da02793894026d5df4024a5a1a02225ac90217f6ea020c792f0204513001f1b2f401db182601d9bbc601c0a2e701adefc0019b3f9701844485017ffa8901701e9d014e0163014b17eb0145ee080128f5190104198300e3454100bde8f600bd3370008cadbf0078e0bf0062c82d005a07ef
  | 7, 1 => 0xa35e04f0a071b4309dc4a6c09c483220990f8f6098feb92098f4acd09882cc40975d7d209717e680940c292090bc32608c604af08b86191089a90f10891d3ec086cb65f085e96e2085d631f083143310826637f080ed28007f0224907dca6b807d0f22207c2820207bd204807b3f6a507acd149079d593f079798d607778738076b1da607689f9507682a9a0760fc440758499e0752c675074762560743c7920703f3cf06eb86ba06e6a5af06d8467d06ce89bb067fba65067e8d7006702c4b06477c6805f64e7405edd87405cb050505c4722905b5f86d0593684105566afd0549c272053fd13905362ebb052e909a052a474c0508f76c05018f9104ea1047
  | 7, 2 => 0xe602a860e393a150e2f11280e262e370e150fb00e0bb6c30e08b8d60e02eb100dc3bf030dabadad0da8d0900d783e9d0d69f8b30d5877940d1f7e980d1410b50d1281590cf472090cea597a0ce5b7c40cd142340cb169890ca807f80ca660d80c902a490c7697f70c52c6710c451f2e0c3647150c19d8830c18f2de0c0f1ef80beef12f0bd989630bcbc8620bc1d4e20bb963950bb16cc90badf30d0b9faaee0b918e6c0b7defd80b79fa100b600fe40b5dff560b5397580b4e86960b4507a70b37ca880b35b8ad0b3557900b30fd1d0af09fa90aec1de60ae66ab50ae101ee0ac65b250ac3c2f00ac27edd0abee11f0a91929f0a8910280a606dbb0a44ae24
  | 7, 3 => 0x13c35b5c1385109f137367a5134bd769132b6a56130c415613093ac912753338126d9114125e6419124b489e12373fbc122a50761214acd51210122411f06ad911ed677b11b8800811925abc11691162116246ed11614ffe115dfe3111523d8b11427efe114000a211191dab10fa400110c61fff10c2f505109bab8d1090d493108b2fd6107ee14510711859106f59aa1066cc861055792e1023f01b10042c160ff81bd90fec53740fe8f2f00fd288970fcbe2810fc78a690fc21ad20fb2c18e0f9d2ef00f9bb3750f86a24a0f682ec40f63c4990f51ff090f1f23940f03be340f00ef090ef334d10e9f10b40e9dc66a0e9ae28d0e8c20fa0e820af00e6a9677
  | 7, 4 => 0x188ddd57187ebe00187aa23a186ae17d18696a68182592c01823ad111815c0da17f3691517c643f817c27b8817a8afc0179f56e017650aec174d79111749f11a17498e5f16e0664516d5794f16c9be2016c52c0a16aed34e16ac241d16a8cf5116a045db1679f3b2165ad6cc165248d91649e231162a77ff1626f008161db57d1610978315eb03f415e7beba15e1007b15ce4e6915c215b015bd1ec415bcb092158a5a4a15809823157da31b157a87e415670eae155013721545a5461536f5a015323cde152fb4ee150d896314ec006314e9bf2214e04d8314b539b5149189b6146ac20b14415da41422267f13fc2c5113f7d32513f3707213e0ed7c13cca60e
  | 7, 5 => 0x1e502afe1e22fe391e1e5e521df8bd821de50b0d1db2a8401d8a78ed1d821bb21d79596f1d74b63d1d63285b1d3ebb101d3020341cbc460c1cb72b1e1c9f13431c9de1971c98c68b1c9097a41c8e841f1c8d0fad1c71e4881bfface31bf684ce1bf5e1041bd03fd31bb75dc71baa94c31b6e1adc1aefe2661ae869901ae187861ad056141a8ed1bd1a8af6b41a82b8fc1a5d35391a565cc81a4307a91a3cd7d11a1c587a1a05dbac19fed26a19f6988819d2b00a19d25a4c19cbb68819a7c30b19a37236199cc2f1197640ee195e111b1946ae23193f4ae41939f47c1931313f1917860919011df918f6745818ee90b718ed856b18b8204618a60c7a18a01e0d
  | 7, 6 => 0x249ed592246cacb82457c973244f871424115f1d2409cb5223daaaca23d66c0123cbd7ca23a0fb17239e6b4b239e1706237cdf75237c27332378220f231f235d231151c2230a28642304fb0d22ee679722e906b422e324e622e09e9722cbbd5722c9928a22bed46022a62f72227eed50227764612271615e226f8be6224f0a2c22485010224177ba221de1df22112bac21d7fe3c21c1a0cc2182218f2175bda5211932722116864820ed85b020c57e8d20b3af6f20ae55402095c4822086e9f0204dcd232014f6c62006b8cc200418631fcbfa8d1fc36eba1fb56d7a1f8a97fe1f732c101f545e271f3a81811f13ed181eeae19e1ed15e401ec9a6f71e89ccb6
  | 7, 7 => 0x298cc5a8295b6156293cc1c1293a71f9292cd8e7292c163828e7344628d8faf328a985ec28a28996289cf0c82891d36528871187287f38ec285562fc2831dca6282aaa3b2822d25f2800a8b127fd4f1127dc8a7c27daf61927c49a3a27b7cc6d279ef905278bc274277ca5ed2757fe682757f5d6274a69cf274327e3273beb0a2706ceb126fafb2926f7941526dda5a626c89c582699e792267858ab26668a43265e2540265d7657263cde6826354cc32634f4c4263428a32616ccf4260a9f7f2604191425f663cf25d052f325c9547825ba81a2259602d12586f8f425771f2b25615580251ff9a02507996624e08d7224d2d63e24d1ae5b24b64aa324a7126b
  | 7, 8 => 0x2ebffb4f2ea2529b2e802f4d2e5863012e44bd4a2e36f3962e31ebd12e2e78a52e2bc1752dd1e7c02dcabd7e2d920e5c2d8fa4172d651ec72d62ead42d46e0c92d3c4e342d13142b2ce16d0d2cdd6e902cd9ad822cbc7aba2cbbca5a2cb24ee02c9b14692c8965cb2c6000622c2992942c1954252bf013192beec9102bbf38c12bacdc4f2ba14e5f2b8d7b032b895bc02b5f5dba2b57f9062b51879f2b2ee6b12b03cfe62ae907422adb17f52acd8b622ac54a292abb391d2ab8bc422aafe87f2a97ccdf2a84f4352a80bb2d2a7dbc5d2a6230c02a5c92ff2a2a827c2a23f4e02a23e5d32a1133ed29ffda8d29e3487529dbb78d29d8b8d1299da0842993a3d4
  | 7, 9 => 0x34c1eb7a34b92a0c34b07cb83498c889348b41c9347ab70e3449c641343f2e57343c79b9341521d833abf1fe33aaa62733a2557d339b8194336560ba3352c396332632b23315346132efd1de32bdc41632988ce5328181fc327dfa0532226dfb31fd01b231e78888313a5c5431359af930fdd95130fdb59830fc9c9530ea050630e7574830cc821c30c9ea0130c8bddd30c18748307643023065364c3063c9b73037f13330166e862ffe65202ff316df2fcc29482fca71a22fc6405a2fb9dcdc2fa77c282fa0901b2f9746aa2f8cd8d72f6d5e252f5778f92f53e0b12f4f3ae72f41b4ad2f0206e32f01fb1e2efc0c8a2edc79862edb50ff2ed47f692ec13e65
  | 7, 10 => 0x3d459d153d2766423d1524cf3cd70c963cabcc2d3c766e513c763adf3c74cccf3c5f2e903c5d4d5b3c26095c3c1464d73c0ba7ee3c0b4e913bb7bdcc3b801cbc3b38293d3b05962c3ab1f0823aa4eca93a92b8423a7ddcbe3a73dc373a53e6de3a12801f3a04e49639fa21cc39e2f53039c3ebeb39a480be398eef703985848b3976a0a9395d73d239227dda38dddf433878e26b386169bc3844886a382d9bbf380bdca0380135dd37bc796337878bda37235dc336c2c61036b585e236a77946367e3a47365c1b033633f712361b784d35fecd0835a094a8358fd562357a787a3547af68352a871635182b3f34fe19b334fd8f9434f2d6df34dbcbf634cbfdb3
  | 7, 11 => 0x44b37bcb449610f044418a06443b71ab43f6006e43c3903843c02be1439270b4438943f44387326543865724435ae090434e2aa44345535f434382584301d3e242e5da0542d0432442a4fdf2429a14d5428bfec14264aa9e424a82e7421faba5421a610e420f8a1b420df83c41e127b141dca50e41c54ad941c38ed941c1df4a41ba6c9041af5a81417fc09440b80b07409b8bc240948b894080d43740777f62406732c9405c40e340241fef4019330d4004bf4d40036f8e3ffb2f713fa462ac3f8ec7693f67d1eb3f4799b83f20301d3f0028873ed3e4373ecaee313ec585cf3ec2225c3ebc699f3eb2e1db3e87bd2c3e43a00d3e2400eb3e2397c03dab0aa5
  | 7, 12 => 0x4c6c56834c4da15a4c37c6724c26d1e64bf834c04bd606374bd466e34b7d54014b74e1084b5a72b04b526d134b4cf95b4afd9c0d4afb42544aa191504aa167104a77870c4a70f2c64a43093d4a38a5ba4a35a3c04a256f294a1511f049f3b1cf49d394c249d0cf3749c8cacf49a8dea74966a7df494dc8ea493db08448ce6b2848a926d448a08456485b9b8f484b38dc48471d16483e998a47da95af478b049c4776b23b47690df247610da5472c79c2471f10cd46ec3db946eb99b446e3fac846c839904685813f467018b64666328c464fa9de463597444634331746168c2a455e72bd45553f88454df6fc453e4e04452fd3f8452a8d1e4516d8b544e90a15
  | 7, 13 => 0x53ba1c8253b74a9a5392541d53905fe453877f18537e13f9536a91e25346d486532dee8452f9014652f107c852f0824e52bede4352b6f6fa52b0354c52a60138529265b7522f72ed5222e8755206c58151f3d5ae5189c438516161f9515f6346513ee1765127d96851234980510ba27b510786b550f773b7508cb812505c8c795000f1064feffdfe4feff19d4fdc9dd44fdab0ff4fd24aa64fc84a364f9b58fd4f69438b4f52c2784f2f8ef04eddeff44e98e60c4e53b6504e50438c4e1bd2254deac8fa4de81f684daf738d4d9b1f0e4d974eeb4d95b4044d8ca4f64d7ce0cc4d5c95d24d599d444d32f97f4d005ddb4cd1460b4cbf4ce24cafc42b4c83a5fa
  | 7, 14 => 0x5a9269665a91ffb75a68c5775a55f5c85a518d535a30249f5a18f8a05a04736659e6eac659b0721d59809cae59775ad45973576b595449c5593190ac5929a9da59131a6059091d7259053ad558fc3f3e58712b435814b275580bbd955756bf365744e28d57398065572a36625705487256fc613d56f9ffcb56e7dcee56de90ba56c449e256bd3f8856bbf29756b5173b56b3e7e056a325ad56522feb5648d1e256144fe555de241e5596417f5595cf54556ef3b35566d9d9554729e855440f995540c7ae5506e36754ff352254d6a6b054c5c3a154b6764c54ac1808548765b65476faa35462dc16545d04a7545a9bac5410e65d53fe502253da855c53d021ab
  | 7, 15 => 0x61d0533a61c5e7e461c4648d61b2090b61816562617ff9ec60f9d6d760927ba86062c174600c5bfc5ff72cc25feaad155fd8ab745fbf91bb5fa49b895f8c3e265f4c0a025ed566845ece81bf5ec9c80b5ea905645ea340ce5e7a70745e77ec1a5e6694185e21f32a5de5ef405dde03f45dc782455dc52a045dbf7c615dbe5cb95d9a97c35d8b50955d81b6995d7c42285d4a518f5d378f395d2251fb5d2039a05cf5910d5cf146355c8a03075c6f7e7f5c6f06355c5f392f5c16ec3d5c13b8715c03a08b5bf87bce5beec3b25be193a55bde2c915bc1c96e5bb272975ba7b3515b72c7095b4549cd5b3c467f5b2f385c5b128f205b0e71645a9e3d925a9addfb
  | 7, 16 => 0x6b5c883c6b5988376b40a50a6b35485d6b34f9f16b12ba756b04b8c36b04a4196acca3e36ab67ff26a9942516a7750716a5d6d8d6a59cd9d6a09992e69fd81c769c0783c698741c9693ba1c868bb24ff687ffb5a6861f127685310e8681828b067f50e07679e92206782860067479495673ef015672b654a66fc8cd366e9484066dbb401669225b2668ca777666ff89a6622f0a965e8e1c765a07173657fefb36566451d64e4a61b642bfda96401096263e67dd563bdcd2a63a8c23d637fdd1c63686534630aa0d8630a18df6309a56b62fa3f2962f1ace0629bae856279d816626fbeda624bcccb6236c44d621c3cdc62165f80620cfb8261f1b53461eb1f0e
  | 7, 17 => 0x754e146e74cdec9b74bbd4ba74846fdc7481677e746f70fc744c28c0742aaa0b73f21ba573dba243736e5d0673631c917321822a7318b35072cff3df72bf372772bce2ca727e134372562a0c721b7b0071f9328571afdf0e719afeef714e02a171147d8270e76e8670e4d452709b34bc7098fe7f708c04e07086437970833a4e7060791570509656703d20ac6fed80256fb0790f6f0d31046ee0ba486ed3aa2c6ea37a076e93a4626e81ef256e6c0d696e6463096e026f156dee6d9f6de910696dd475796db50a0e6d9e99316d46661a6d0af16d6d08985e6cf2899a6c15e9156c0e6cfc6bfb4b7e6bd7c96d6bc734426bb3172d6b7f01cc6b72a6146b5e0726
  | 7, 18 => 0x7ea358697e69d7817e36f1407e1cc0b37ddef6827dbea5f77d96e0037d87add67d475ee27d2177ed7d1437bf7d0d2faf7cfc958b7cf842807cbc19257ca344277c7a88b57c6800e47c64985d7c35fc257c1a49637c0960437c09507f7bfd909a7bf7a0887ba056887b7fc5097b7562417b35cfc17b286e4b7b22aca07b205a2c7ac5a42979fe75a079c76d9279a807f879802c0d797f781b796f77757966c62c79332b7c78fb8b3078f976c478b385b5787729be787564597791900277805b8c7767d49b7759196a7713c9a176f6229776f2570576e2be9a76db9df976981fb5768e457c7654765276178cb076048d3e75fe78b875f636847566af2775517b82
  | 7, 19 => 0x87bd0df2878a31d48703f69c86909a6e868b433b8660f8b88645f255861c2e0f85f9a64d85d6897c85c8c0fd858695c5857f463f857a9b808550838c84b54a5f84a2a973849a35be848f9194847892e484518e928438af6e83ea6ece83d8973a83af9dc383ae5f9e83ad5b2583a36f53838fa9fc83134f6282e3420f82bdd06b829bc4ac8278271582649a2081e5b6b781ce267c81c22b9281b98ef281a40185817b5ce48159c9f0813abf1b8139cd1f811979e68110468180d2003980ca7f8f80b0623380af1c6480a62af780945194804fcc117fcfd85c7fbbfeb07f9eb9e17f6653577f34ac6f7f20a91b7f1aac2e7f16c98d7ee6df907ee1933e7ed6bbf5
  | 7, 20 => 0x9172b72491594fe891451bdd913fc5b29113a2ba910866ae90fc68cc90faa97290f0952e90e847ba90ab7929909417779066cae390660a74901edd42901e67d3901c6615901c17b59004c8ca8f203fe48f0fd9888ef38f198ee7e0d48ebddac68e756af48e51afca8e48a71f8e441ff08e1d882c8e112fb38dc0fb368d5449188d2739828cd964bb8cd699228cafb00e8c5bedf68c4c21488c3546d98c1c911a8befe1b18bd8affb8ba885288ba4d5568b46c07c8af0edc38a7e0f9d8a4cadd08a4a0af68a36db318a2dc26489fc1541898c180c8973e9a489188cf688dc4f828850a225884a06e7883da61f881bae09880cee8687f5ddf087de59af87c8eeca
  | 7, 21 => 0x9e1bb3ea9e0b91d79dd8ccc79dd551979dbfc3e49dbd96649d6834e89d577f529d56dcac9d16fe069d1299bd9d0baa739cb6c4159caf28c39ca0039b9c444d279ba0f7139b92527f9b6496b69b11dea19afabf3e9ae143e99ac7f5119a9081629a71029c9a5d01ff9a552cae9a3e72399a1f044199ec7ff499a96ef699a7df6a999572f699890587997d5677991dcefd98f6efde98c5d58398b557ff98935c5e984822e49831800497e8761597bfb08e97b87b5b972ba97397202e2096f297ca96d4b9ce9659883f960ed4269596f355952eabf5950961959506cb2f94c5185d94640375943b823792ee617192cbdb9a9210642891b217d391a1805b91945fd9
  | 7, 22 => 0xadde392fadbefb81ada54cd5ad7b7eb6ad3a037dad12c37eace5c93aacc4bd5cac65e7a8ab915a7fab392a54ab14115faaf1eca6aa85986baa7b3ef3aa5056b2a9c70475a975b853a8cdcb30a84a0719a7d3d57ba74bab4ca6e34638a6c3aad8a699e0a7a6971700a647a4bda5702216a5414124a4d55030a49337c9a46c371da454e127a4536275a401d783a3fbf24ea3d65963a39daa41a31c7744a30a8dd4a2ccd645a2b7fc6fa294f7bea28f9fb3a22fb625a1d49452a1c4a359a16e3d08a1631757a0c97d86a0a7792fa08ce95fa048290c9fd0e7a39f697f699f6954d89f5e7f6d9f473ef19f017de09f0120089eb45f329e78d8189e5a14da9e1e2fe6
  | 7, 23 => 0xbe1895fcbd8f8998bd816734bc79f864bc464da1bc346a2ebbf0c0d5bb3418a8bac357bebabd21f8baaa81e8ba2c554eb9d0372db9ada751b951b987b94cd0e8b9388b3db875425cb85cbcd7b7fe05cdb7bcad2cb71603e4b6e45495b6d3c395b6c19542b6a0276eb64e9fcbb5de2ff4b5d99231b5c72fceb5a4d64fb58e7cbeb5582c3eb5371cfab530286ab525092eb5191e3eb4c80584b48a66c7b422b83bb4098ec8b3ea3733b3c51639b32dd002b3199e44b28eac9cb2789a5bb22352f7b1108cb0b0e010e0b0a89646b044a1abb0420868b01f7f16b010d0e0b0093f9cafae72acafa095e0af586127aefe9aeaaec15ef8ae775653ae74d7b7ae322b3f
  | 7, 24 => 0xd5fe0f03d5cab487d4e71ac7d42d09d5d240b5b8d2239776d1a91410d140a754d0dc7e4fd0563805d008803ecf8f7048cf47edd7ce522e14ce4da72fce2990a3ce143b7dcde4a846cdb5eb8acd886acdcd6bcaf0cd679067ccb0237dcc669e25cbb25aa7cb84bd7ecb761153cb37c3b0cb214f4fcab28e00c9ce92a1c94fc850c945605bc9363893c90df1b9c893cc48c7c73524c73b98b8c6e1bd74c68f7498c5e4e4c8c55a2a10c5321e52c53154c8c50741ccc4fbddbbc47e3942c427aa15c3246cf4c2e1893ec2ac51bfc2aac395c2313a80c1ef4465c17e92afc0f11e14c0c99b53c0bb27cabfbebc3bbfb78c9abf3f0888bf3190e5bf071140be7f2bcf
  | 7, 25 => 0xf67b1b51f5cfbdb3f55b6da7f5353541f4f61812f2e46a84f264f621f2536c16f2411646f19ff405efc75da9ee232b98edcb0e42ed8889f2ecf4ddb2eb693e5beb50b2f4eb1cbbc8eab87239eab46117e9d08f45e8d5c756e8c6632fe8b96856e7d6062be7962871e685ffaae668c321e65869afe619fd63e5ffc96de5fce83be5d83bd8e592816be58f2ec2e5661d35e3fec1e6e3dca0a4e35afae6e30ddaa0e2a2270fe0d2f4d5e0a04c60e08e32fbe01c9ac7df8a22f0df0681a5dedefa8addd5b523dd4169eedbef145fdb2135beda2b0fa7d939cb3bd8c02ba6d896998dd8540ed5d80e85afd7c0e84fd7bd6d74d72631afd69cffafd66abc28d600ba5d
  | 7, 26 => 0xfe80d45bfde20363fcadcda0fc5978d2fb7aca63fb626c70f72cb833f7215584
  | 8, 0 => 0x13525e1412afea601203cd3d12034bf411f56dd811a74fbc1134d98b1133706110fb98ac10cf47f710bf0189100673930fccaf800f4b63b70f3fa5900ebc67fb0ea43b7c0ea2ab780e2f11280e0815b50dadfa5a0ca807f80c7be21b0c5d09e50c3965cf0bfe0a830bec28f30b907baf0b0c56a20b0609310a944c7d0a7c280e0a1fa6d609de22d109c00ece09362f25091c8009090539cd089092cb0833f08107db97c807d6e69c07778738072f7f9a0703f3cf05dedabf04da411704d9263804782a160455b2390449746d039fa6b502c61e3b02b1e7b602364b0c02211b0c021425eb0207384501701e9d0163536b01203cb5011ae94c0067243900274461
  | 8, 1 => 0x25cf8ed225050bbd24adcced24582c8423d66c0123d4433c23c8f7f1237cdf752337f35b22a83ace22643afd224177ba223364cd21b1134021746136211ed87820ed85b020e76f1520d53b2f20d44a15209f6777207f55312073dbac1f8b13d91f233dd11f1de2f31e7a9e281e4a28f41e1e5e521dedaf2f1d6cc1251d29cf891cf51ab41c21cf931b5611741b3c369e1b23c1681ac0a6871a80a4a91a69146e1a19358c19cec221198c707319532120194af0fa19056fde1884162217beeb92179e92531795e8971783eafc175364fb168f19c1165c071915ecdf7b15c9f8f41526407d14e4c638144d75e4143b447a13e03d4013d5d67113b0aa6913741cbf
  | 8, 2 => 0x3670394336650291362d840b360b263135d77e8e351f4ba534fd8f9434f2412834a6bbf3348ca95933af252d32d3b4783271372f326090e23242a89b3209bee431b11721316461b03158e5f730f8a76830ef0df92fed1c872f407caf2efd20052eeb9d9e2ecb0af82e8161812e5ad0f42de250752dc2dfc42d9c2f0a2d9095e52d8fa4172d4e2c012d137bb42c6d94d32c54b4db2c15bd4a2c07c3d52bacdc4f2b6edaf12b61d0852af013f42a6571862a23fcd82a134ad929cf964b299e18fb28e43b1e28e371b928c93b4a28c7ba9328b34ca62877513827dc96a027b71d74279ef905278bc27426bb185826516308264ef7d7263c19f42617efd52603f20d
  | 8, 3 => 0x454ab35b451cc42c451c491b451304ac44a1f9124483c76c43ce3f71438943f4431145a443007ac4422334834210a9cf41ee016441dca50e416b83fa4157e95441579f7d4127055140fbaa5140e84f8e40cb005240bb7374404bf1993ff68f7c3fb6052e3f6bf1183f4c73e93f3c68383f2f8ff33ed3e4373ebff62d3eb9d19d3ea9d6383e95daab3e8e344a3e70b6583d6725923d5b38783d4653de3cecc7523cd658e83c82caf53c72e43a3c47a3c83c1a0eb13b860e3b3b833cf43b7a38d33b6409d33ab903833a5d6d8d39a40a0839a231d3392c4c5d38b598033878e26b3842a06a382406ff379bce5137933a55378e462f3758d8c13739210536703f89
  | 8, 4 => 0x5b03cc9f5ab1743c5aa50f235a659f515a3189ca5a04d7e259809cae595bcad858d9d41758afec955843cc1457897d185759a0dd56d70d6f56cab36256be7b5a56bc14ea5628883b5627727b555817c954faa4b653ad0ab153580fea52f4ce4052d7e4e852c743405259d3f651e8ca4851b693ab5193eedc5169f3c25148bef550a4bc874fd860234f8c4ec84f47666b4f402cf04ef8d9b44d625a1e4d2c78994d1f0d0a4c976bcf4c5c6bea4bda97b44bc883e84b9d19a84b7de2204b68370a4a3e124249d14abc4974c047493fdda94881287348262bfc47e83f4847ddb82147b4076a4747e7a84732c7a14719203d46a00c7e462e36a14553225e455186bb
  | 8, 5 => 0x6ddf391b6dc9ac696d7021b16ce1db266c6fb5386be756ea6ba28d866a37b70669f7689d69a020e9698745fb69214476686b79bd6633c4bb661c891c65a3f96a65a071736589e6d0657e3cb165386bc5650d0185641f1403640b0b216388f31c637cf86f633cdcc7629d57ab6256236e6252acaa623d59bb61ea5a3f61c4ca0961ba2ea661aab76f617056346123ef47610435b360de9ed75ffebdc45fe8db155f9c88fb5f4c0a025f2c42f95e9179445e7a70745e46c38d5e39d9dc5dfdfb1f5df314645d85382e5d2960755d2251fb5d16d8ca5cf92bd15cd9d4965ccd19515c84385a5c5f392f5c2d37a15c2d31435bc117205b75e7395b4549cd5b104e75
  | 8, 6 => 0x873a781286f6d09986b12f5d869920c38679d8ee8612f9bc84554d6183a2a3aa8379858d82bdd06b82912c538245fc6c81825f1680f8674380af1c64802bb5fe7f1aac2e7ee6df907eb1fcf27e66cd0b7e439ce07e29b6107dc3de7e7d8efbe07d7af2fe7caee35a7cacc4a47c35fc257be224367b71e4607b6994847b4f81ea7b34b1e67a915ed17a5260d579fe75a0796de2c7789c2ad678684b4e781b5a2d7761408c775fe21d7718055976f5200b76ce82737656ba3b76552a807646b1b3761042237546e97a74a1af3c742490e1739aba4d737eae2a7349f806712eded37124643070253891701382ee6ffb47d66fe334a96e9f6f316e6463096def1460
  | 8, 7 => 0xa1f93924a1227608a0d911b6a0cdf1f5a01ea3699fdffdca9f697f699ed6f20d9e7fde839e6b37349d88b8ae9d74f3089c2db8489b2729919af4a6149a1f0441999d40fd99563c299953801d988a940b9856c76d980b9786971b78fa96598bf095f6170295b644f095a5e40294c20398943c37c0936e5d7d92e0a5cc92b76c1d913ca0a890f3b9b090e558af909eb9969073265d906cc8fd9052b6638ed83cbc8ebfc4d98e53f6198e51afca8e2c693f8dc667328d7050208d6ad0bf8cf9d90f8cf5db518c958f378c39ef2c8c2c63ac8bf9ac1f8bd8affb8a59084f8a4cadd08a4c21108a31c07589e55ab8890870db888951478836d17687d44ae6878bfb77
  | 8, 8 => 0xc749d4ecc5bd75a7c57e8c6bc4fea445c4c3a943c42f1e97c3b68ee5c39c7c4bc23db30dc1905420c0847af0c01f313fbf932072bf6fd654bf45b7d7bf344d4bbe91cc00be9151c1bdadf2e6bd803bb0bd29a123bcd86f7ebca76cc7bc61b383bb73ec4ebb004d94ba84f501b9797ea2b8d96746b873dd03b7bcad2cb7687b7fb6ec6992b6b87180b36f1e86b3294770b2eae545b2b08fa7b29d1a79b0a24d24af1e1cf4ad59fbe6ad0ecbffac857047aba72f48ab5143c1aa8f5ebaaa2928b5aa0ea173a9167427a8cdcb30a8adeb37a8a06769a8836763a87d0737a7699ab9a7149313a693bdeea6132c8fa54897d8a53e5d47a390573ea35d48d6a22ad984
  | 8, 9 => 0xf6028035f5cfbdb3f50052a3f0ca0198eb693e5be8c6632fe86b9dcae7f270b6e6c9add1e5439b84e05891e7dffc3c88dfdc66f4df632782deea97d0dd836026dd4e61d9dd2676c2dcdb46dbd980a4dad909a4cbd8a058a1d64c5e49d5785759d4e71ac7d4289873d2239776d18f0176d0a58c92cf2a06eacbeb459bcb9ed109caa8a944ca6f605dc88e04d1c74fc98c
  | 9, 0 => 0xf4ea3e47cd3d5fe9cd087d4bc56e85b2c2f82f95b398956eaa17977990a7af9c904481bd7be7163e4328eb013f2081f13d421e4436c21e23343d60ba31caa44b2efa42272eaf12402a92cbe41acd78dd19d93785158a5a4a1467593812859ef0120d0f3e11f2fca40ebf39420c51f0e90a79ceff0542e9eb
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffff0000ffff0000ffff0000ffff0000f0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a0cc00cc0000000000cc00cc0000000000ffffffffff00ff000000000000000000ffffffff00000000ffffffff00000000ff00aa00ff00aa00ff00aa00ff00aa00f0f0f0f0f0f0f0f0c0c00000c0c00000ffff0000ffff00000000000000000000
  | 0, 1 => 0xff00aa00ff00aa00cc00880000000000ffffffff000000000000000000000000f0f0f0f0a0a0a0a0e0a0e0a0a0a0a0a0ffffffff00000000cc00cc0000000000ff00ff00ff00ff000000000000000000ff00ff00ff00ff00ff00ff00ff00ff00c0c00000c0c00000c0c00000c0c00000fffff0f0ffffa0a00000000000000000
  | 0, 2 => 0xffffffffffffffffcccccccc00000000f0f0f0f0e0e0a0a0c0c00000c0c00000c0c0000080800000c0c0000080800000ffff0000ffff0000c0c00000c0c00000f0f0f0f0f0f0f0f00000000000000000ffff0000ffff0000c0c0000080800000f0f0f0f0a0a0a0a00000000000000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
  | 0, 3 => 0xffffffff00000000cccccccc00000000ffffffffffffaaaa0000000000000000f0f0f0f0a0a0a0a0f0f00000a0a00000aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa0f0f0f0f0f0f0f0f3f3fffff3f3fffffffffffff00000000ff00aa0000000000ccccccccccccccccccccccccccccccccff00aa00ff00aa000000000000000000
  | 0, 4 => 0xffff0000ffff0000cc000000cc0000000f0f0f0f5f5f5f5f3f3f3f3f7f7f7f7fffff0000ffcc0000cccc0000cccc0000ff00ff0000000000ff00ff0000000000f0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c0ff00ff00ff00aa00ff00ee00ff00aa00ffffffffffffffff0000000000000000ffffffffffffffffc0c0c0c080808080
  | 0, 5 => 0xffffffffffffffffcccc0000cccc0000ff00ff00ff00ff00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00f0f0f0f0f0f0f0f0c000c000c000c000ffffaaaaffffaaaaaaaaaaaaaaaaaaaaff00ff00ff00ff00c000c000c000c000cc008800ff00aa00cc008800ff00aa00ff00aa00ff00aa00ee00aa00ee00aa00
  | 0, 6 => 0xcfcf0000cfcf0000cfcf0000cfcf0000c0c0f0f08080a0a0c0c0f0f08080a0a0fffff0f0fffff0f00000000000000000ff00ff00ff00ff00c000c000000000000000ffff0000ffff0000ffff0000ffffff00aa00ff00aa00cc008800cc0088000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0fffffffff00000000ff00ff0000000000
  | 0, 7 => 0xff00ff00ff00ff00cc00cc0000000000f0f0f0f0f0f0f0f0c0c0c0c000000000f0f0f0f0f0f0f0f0f0f00000f0f00000f0f0f0f0a0a0a0a0c000c000800080000000ffff0000ffff3333ffff3333fffff0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a0cccc0000cccc0000cccc0000cccc0000ffff0000ffff0000cccc0000cccc0000
  | 0, 8 => 0xf0f0f0f0a0a0a0a0c0c0c0c08080808000000000ffffffff00000000ffffffffffff0000ffff0000cccc000000000000ffffffffff00ff00ffffffff00000000ffffaaaaffffaaaaffffaaaaffffaaaaffff0000ffff0000cccc000088880000ffffffffaaaaaaaa00000000000000000000ffff0000ffffffffffffffffffff
  | 0, 9 => 0xf0f0f0f0f0f0e0e0c0c0c0c0c0c0c0c00000000000000000fffffffffffffffff0f0f0f0a0a0a0a0e0e0e0e0a0a0a0a000ff00ff00ff00ff33ff33ff33ff33ffff00ff00ff00ff00cc00cc0088008800ccffddff00000000ccffddff0000000000ff55ff00ff55ff00ff55ff00ff55ffffaaffaaaaaaaaaaffaaffaaaaaaaaaa
  | 0, 10 => 0xcc00cc00ff00ff00cc00cc00ff00ff00eeeeaaaaeeeeaaaaeeeeaaaaeeeeaaaaffff0000ffff0000f0f00000f0f00000f0f00000a0a00000f0f00000a0a0000000ff00ff00ff00ff00ff00ff00ff00fff0f0f0f0f0f0a0a0f0f0e0e0f0f0a0a0ff00ff00ff00aa00ff00ff00ff00aa00fffff0f0ffffa0a0fffff0f0ffffa0a0
  | 0, 11 => 0xffffffffff00aa00ff00aa00ff00aa00cccccccc00000000cccccccc00000000ffffffffaaaaaaaacccc000088880000ff00ff00ff00aa00ff00ff0000000000ffffffffaaaaaaaaffffffffaaaaaaaaffffffffff00aa000000000000000000ffffffff00000000cccc000000000000ffffaaaaffffaaaa0000000000000000
  | 0, 12 => 0xf0f0f0f5f5f5f5f0f0f0f0f5f5f5f5fffffffffeeeeaaaacccc0000cccc0000fffff0f0fffff0f0ffff0000ffff0000c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0f0f0f0f0f0c0f0c0c0c0c0c0c0c0c0c0ffffffffffffffffcc00cc00cc00cc00ffff0000ff000000cc000000cc000000f0f00000f0f00000c0c00000c0c00000
  | 0, 13 => 0xffff0000ffff0000c0000000c0000000cc008800cc008800cc008800cc008800f0f0f0f0f0f0a0a0f0f0f0f0f0f0a0a0ffffffffaaaaaaaacc00cc008800880000ff55ff00ff55ff11ff55ff11ff55fffffff0f0fffff0f0f0f0f0f0f0f0f0f0ff00aa00ff00aa00cc000000cc000000ffffffffff00ff00cc00cc0000000000
  | 0, 14 => 0xffffffffff00aa00ffffffff00000000ffff0000ffff0000c0c00000000000000000ffff0000ffff3f3fffff3f3fffff00ff00ff00ff00ffffffffffffffffffffffffff00000000c0c0c0c000000000f0f00000f0f00000f0f00000f0f00000fffff0f0ffffa0a0ffff0000ffff0000c0c0c0c080808080c0c0c0c080808080
  | 0, 15 => 0xff00ff00ff00ff00cc00000000000000f0f0f0f0a0a0a0a0e0e0a0a0a0a0a0a0ffffaaaaffffaaaaeaeaaaaaeaeaaaaaffffffffff00aa00ffffffffff00aa00ff00ff00ff00ff00c000c00080008000f0f0f0f0f0f0a0a0c0c0c0c0c0c08080ff00f000ff00f000c000c000c000c000f0f0f0f0a0a0a0a0f0a0f0a0a0a0a0a0
  | 1, 0 => 0xffff0000ffff0000ffff000000000000ff00ff00ff00ff00ff00ff0000000000ffffffffaaaaaaaaff00ff00aa00aa00f0f0f0f0f0f0f0f0f0f0f0f000000000afafafafafafafafafafafafafafafafffffffffffffffffcc000000cc000000ff00ff00ff00ff00cc000000cc000000ffffffffff00ff00ffffffffff00ff00
  | 1, 1 => 0xccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0c0c0f0f0f0f0f0f0c0c0f0f0f0f0f0f0cc33cc33cc33cc33cc33cc33cc33cc33f0f0f0f0f0f0f0f0f0f0c0c0f0f0c0c0ffff0000ffff0000ffcc0000ffcc0000ffffffffffffffffc0c0c0c0c0c0c0c03333ffff2222aaaa3333ffff2222aaaa00000000555555553333333377777777
  | 1, 2 => 0xfffff0f000000000ccccc0c000000000cc000000cc000000cc000000cc00000000ff00ff00ff55ff00ff00ff00ff55ffffffffffffffffffff00ff00ff00ff00cccccccccccccccccccc0000cccc00000f0f0f0f0f0f0f0f0c0c0c0c0c0c0c0cff00ff00ff00ff00ff000000ff000000ffffffffaaaaaaaacccccccc88888888
  | 1, 3 => 0xffff0000ff000000ffcc0000ff000000cfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcccc8888cccc8888cccc8888cccc8888f0f0f0f0f0f0f0f0c0c0c0c0f0f0f0f0ffffaaaaaaaaaaaaffffaaaaaaaaaaaaffffaaaaffffaaaaeeeeaaaaeeeeaaaaffffffff00000000ffff00000000000000000f0f00000f0fffffffffffffffff
  | 1, 4 => 0xff00f000ff00f000ff00f000ff00f000fff0fff0fff0fff0fff0fff0fff0fff0f000f000f000f000c000c000c000c000cfcfcfcfdfdfdfdfcfcfcfcfdfdfdfdfffff0000ffff0000ff000000ff000000f0f0a0a0f0f0a0a0c0c08080c0c0808033333333cccccccc33333333ccccccccffffccccffffccccffffccccffffcccc
  | 1, 5 => 0xff00ff00ff00aa00ff000000ff000000fffff0f0fffff0f0fffff0f0fffff0f00000ffff0000ffff0000cccc0000ccccffffffff00000000ffffffff33333333ffffffffffffaaaaffffffffffffaaaaff00aa00ff00aa00ff00ff00ff00ff00f0f0f0f0f0f0f0f0c0f0c0f0c0f0c0f0ccffccff00000000ccffccff00000000
  | 1, 6 => 0xf0f0f0f0f0f0f0f0c000c00000000000c0c0f0f0c0c0f0f0c0c0f0f0c0c0f0f000005555000055550000555500005555ffffaaaa00000000ffffaaaa00000000ffffffffffffffffccccccccccccccccff00f000ff00f000fc00f000fc00f0000f0f0f0f0f0f0f0fffffffffffffffff00ff00ff00ff00ff00cc00cc00cc00cc
  | 1, 7 => 0xcccccccccccccccc0000000000000000ff00ff00ff00ff00cc00cc00cc000000ffffffff00000000ffccffcc00000000ffffffff00000000f0f0f0f000000000ff00ff00ff00ff00f000f000f000f000fffff0f000000000fffff0f000000000ffff0000ffff0000ccc00000ccc00000fffff0f0fffff0f0fcfcf0f0fcfcf0f0
  | 1, 8 => 0xffff0000ffff0000ccff0000ccff0000f0f0f0f0f0f0f0f0f000f000f000f000ff00af00ff00af00ff00af00ff00af0033333333aaaaaaaa33333333aaaaaaaaffffffffffff0000ffffffffffff0000ffff000000000000ffff000000000000cc000000ff00ff00cc000000ff00ff00eeeeeeeeaaaaaaaaeeeeeeeeaaaaaaaa
  | 1, 9 => 0xffffaaaaffffaaaacccc8888cccc888800000000555555551111111155555555ffffffffffffffffffff0000ffff0000fffffffffffffffff0f0f0f0f0f0f0f0ffffffffffaaaaaa00000000000000000ff00ff00ff00ff00ff00ff00ff00ff000000000ffffffff33333333ffffffffcccc000000000000cccc000000000000
  | 1, 10 => 0xffffffffffffffffc0c00000c0c00000ffffffff00000000c0c000000000000033333333333333333333333333333333ff00aa00ff00aa00aa00aa00aa00aa003f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3fffff0000ffaa0000ffff0000ffaa0000ff00ff00aa00aa00ff00ff00aa00aa00ff00a000ff00a000ff00a000ff00a000
  | 1, 11 => 0xccccffffccccffffccccffffccccffff00000000ffffffff3333fffffffffffff0f0f0f0f000f000f0f0f0f0c000c000fffffffff0f0f0f0fffffffff0f0f0f0f0f0f0f000000000f0f0f0f000000000ff00ff0000ff00ffff00ff0000ff00ffcc00880000000000cc00880000000000ffccffccaa88aa88cccccccc88888888
  | 1, 12 => 0xffffffffffaaffaa0000000000000000fffff0f0fffff0f0ffffc0c0ffffc0c0ffffffffffffeeeecccccccccccccccc33ff33ff33ff33ff33ff33ff33ff33fff0f0f0f0a0a0a0a0f0f0f0f000000000ffffffffaaaaaaaaeeeeeeeeaaaaaaaafffff0f000000000f0f0f0f000000000ff00f000ff00f000f000f000f000f000
  | 1, 13 => 0xffffffffffffffffffffffff00000000ffffffff00000000ffffcccc00000000ffffffffff00ff00ff00ff00ff00ff00ffffffff00000000ccffccff00000000ccccdddd00005555ccccdddd0000555500000000ffffffffffffffffffffffffffff0000ff000000ffff0000ff000000f000f000f000f000f000f000f000f000
  | 1, 14 => 0xccccccccaaaaaaaaccccccccaaaaaaaaff00ff00ff00aa00ff00ff00aa00aa00cccc8888ffffaaaacccc8888ffffaaaa3333000033330000333300003333000033333333222222223333333322222222fff0fff0ffa0ffa0fff0fff0ffa0ffa0f000f000a000a000f000f000a000a000fffffafa00000000fffffafa00000000
  | 1, 15 => 0xf000f00000000000f000f000000000000f0f0f0f0f0f0f0f3f3f3f3f3f3f3f3fffffaaaaffffaaaac0c08080c0c08080fcfcfcfcfcfcfcfccccccccccccccccccccccccccccccccccccccccc00000000ff00ff00ff00ff00ff00ff00aa00aa00f0f0f0f0f000a000f0f0f0f0f000a000ccccccccccccccccc0c0c0c0c0c0c0c0
  | 2, 0 => 0x33ff33ff00ff00ff33ff33ff00ff00ffffff0000ffff0000f0f00000a0a00000fafafafaaaaaaaaaeaeaeaeaaaaaaaaa00000000000000003333333333333333ff00ff00ff00ff00fc00fc00fc00fc00ffff0000ffff0000f0000000f0000000f0f0f0f0f0f0f0f0f0f0f0f0c0c0c0c030303030202020203030303020202020
  | 2, 1 => 0xffffffffffffffffff00aa00ff00aa00cccccccccccccccccc00cc00cc00cc00ff00ff00ff00ff00cc00c000cc00c000ff00ff00ff00ff00f000f000a000a000ff00ff00ff00ff00ff33ff33ff33ff33ffffffff00000000fcfcfcfc00000000aaaaaaaaaaaaaaaaffffffffffffffffaaaaaaaaaaaaaaaabbbbbbbbbbbbbbbb
  | 2, 2 => 0xcccccccccccc0000cccccccccccc0000ccffccffccffccffccffccffccffccffff00ff00ff00ff00cc00ff00cc00ff00cccccccccc008800cccccccccc00880000000000000000003f3f3f3f3f3f3f3fffff0000ff000000ffff0000cc000000f0f0f0f0e0e0a0a0f0f0f0f0e0e0a0a0ff00aa00ff00aa00ff00aa00aa00aa00
  | 2, 3 => 0xf0f0f0f0f000f000f0f0f0f0f000f000ffffffffaaaaaaaacccccccc00000000ffff0000ffff0000cccc0000ffff0000fffffcfc00000000cccccccc00000000ccccccccffffffffccccccccffffffffffffffffaaaaaaaaaaaaaaaaaaaaaaaacf00cf00ff00ff00cf00cf00ff00ff00fffff0f0fffff0f0c0c0c0c0c0c0c0c0
  | 2, 4 => 0xc0c08080c0c08080c0c08080c0c08080cccccccc88888888cccccccc88888888ffff0000ffff00000000ffff0000ffffffff0000ffff0000cfcf0000cfcf0000ffffaaaaffffaaaacccc888800000000ccccc0c0ccccc0c0ccccc0c0ccccc0c0f0f0f0f0f0f0f0f0f3f3f3f3f3f3f3f3fafaaaaafafaaaaafafaaaaafafaaaaa
  | 2, 5 => 0x33333333ffffffff33333333ffffffffffffffffffccffccccccccccccccccccffffffffaaaaaaaaeaeaeaeaaaaaaaaaffff0000ff000000ff000000ff000000cccccccccc00cc00cccccccccc00cc00ffffffff00000000ccccffff00000000ffccaa88ffccaa88cccc8888cccc88880f0f0f0ff0f0f0f00f0f0f0ff0f0f0f0
  | 2, 6 => 0xc000c000ff00ff00c000c000ff00ff00f0f0f0f0f0f0f0f0c0c0c000c0c0c000ffffffffff00ff00cc00cc00cc00cc000000000000000000cccccccccccccccccccccc00cccccc00cccccc00cccccc00fafafafaaaaaaaaac8c8c8c888888888ff00ff00ff00ff00ff00cc00ff00cc0000000000ffffffff3f3f3f3fffffffff
  | 2, 7 => 0xfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfccccccccc55555555cccccccc55555555f0f0f0f0e0e0e0e0c0c0c0c0c0c0c0c0ffffffffffffffffc0c0c0c000000000fffff0f0aaaaa0a0f0f0f0f0a0a0a0a000000000ffffffff00000000ccccccccc0c0f0f00000f0f0c0c0f0f00000f0f0aaffaaffaaffaaffaaffaaffaaffaaff
  | 2, 8 => 0xff00ff0000000000cc00cc0000000000cccc888800000000cccc888800000000ffccffccff00ff00cccccccc00000000cccccccccccc8888cccccccccccc888800ff00ff00ff00ffff00ff00ff00ff00f0f0f0f00f0f0f0ff0f0f0f00f0f0f0fc000c000c000c000c000c000c000c0003f3f0f0f3f3f0f0f3f3f0f0f3f3f0f0f
  | 2, 9 => 0xffffffffffffffffcccc8888cccc8888fafaaaaafafaaaaaeaeaaaaaeaeaaaaacc00cc00cc008800cc00cc00cc008800ffffffffffffffffcc00cc0000000000ffffffffffffffffcccc000000000000ff000000ff000000ff000000ff00000033333333000000003333333300000000ffffffffcccccccccccccccccccccccc
  | 2, 10 => 0xffffffffffffffff00000000ffcceeccffcceeccffcceeccffcceeccf00ff00ff00ff00ff00ff00ff00ff00ff0f0f0f0f0f0f0f0f0c0f0c0f0c0f0c0ffffffffffffaaaaffff0000ffff0000ffffccccffffccccccccccccccccccccffffffff00000000ffffaaaa0000000033ff77ff33ff77ff33ff77ff33ff77ff
  | 2, 11 => 0xc0008000c0008000c0008000c00080000000000000005555ffffffffffffffffffffffffffffaaaaffffffffeeeeaaaaffff0000aaaa0000ffff0000aaaa0000ffffffff00000000c000c00000000000ffccaa88ffccaa88ffccaa88ffccaa88ffffffffccccccccffffffffccccccccffccffccffccffcccccccccccccccccc
  | 2, 12 => 0xc0c0c0c0c0c0c0c0c0c00000c0c00000ccccc8c8ccccc8c8ccccc8c8ccccc8c8cccc0000cccc0000c0c00000c0c00000fff0fff0fff0fff0ffc0ffc0ffc0ffc0ffffff00ffffff00ffffff00ffffff00ff000000ff000000cc000000cc000000ffffaaaaaaaaaaaaeeeeaaaaaaaaaaaaffffaaaaff00aa00ffffaaaaff00aa00
  | 2, 13 => 0xffff0000ffff0000fcfc0000fcfc0000ffaaaaaaffaaaaaaffaaaaaaffaaaaaaaaaaaaaaaaaaaaaaccccccccccccccccffffffffffffaaaacccccccccccc8888afafafafafafafafbfbfbfbfbfbfbfbff0f0f0f0f0a0a0a0f0f0f0f0f0a0a0a0c0c0f0f0c0c0f0f0c0c0c0c0c0c0c0c0fafafafaaaaaaaaafafafafaaaaaaaaa
  | 2, 14 => 0xfffffffff0f0f0f0fcfcfcfcf0f0f0f0f0f0f0f000000000c0c0c0c00000000033003300330033003300330033003300f0f0f0f0f000f000f000f000f000f000ffffaaaaffffaaaaeeeeaaaaaaaaaaaaf0f0f0f0a0a0a0a0f0f0f0f0f0f0f0f0ccffddffccffddffccffddffccffddffccccaaaaccccaaaaccccaaaaccccaaaa
  | 2, 15 => 0xff00f000ff00a000ff00f000ff00a000ffffeeeeffffaaaacccccccc00000000ccccccccddddddddccccccccdddddddd0f0f0f0f0f0f0f0f0f0fffff0f0ffffffffff0f0fffff0f0ccccc0c0ccccc0c00000ffffffff00000000ffffffff0000ff00ee00ff00ee00cc00cc00cc00cc00ffff0000ffff0000ffff0000aaaa0000
  | 3, 0 => 0xffaaffaaaaaaaaaaeeaaeeaaaaaaaaaaffcceeccffcceecccccccccccccccccc0f0fffff0f0fffff0f0fffff0f0fffffffff0000ffff0000cccc0000cc000000ff00ff00ff00ff00cc008800cc008800ffffff00ffffff00ffffcc00ffffcc00ffffffff00000000ff0000000000000030303030303030303030303030303030
  | 3, 1 => 0xff00ff00ff00ff00f000f00000000000cccccccccccccccccc008800cc008800c0c0ffffc0c0ffffc0c0ffffc0c0ffff0000f0f00000f0f00000f0f00000f0f000000000ffffffff00ff00ffffffffff33337777333377773333777733337777cccc3333cccc3333cccc3333cccc3333f0f0f0f0f0f0f0f0f0f0a0a0f0f0a0a0
  | 3, 2 => 0xff00ffffffffffffffffffffffffffffffffffcccccccc88888888ccc0ccc0cc80cc80ccc0ccc0cc80cc80ff00ff00ff00ff00cc00cc00ff00ff00ffffaaaaffffaaaa3333222233332222ffffffffaaaaaaaaffaaffaaaaaaaaaafffff0f0ffffa0a0f0f0f0f0a0a0a0a00f0f0f0f0f0f0f0f3f3f3f3fffffffff
  | 3, 3 => 0xffffffffffff0000ffffccccffff0000ffff000000000000cccc000000000000c0c0c0c000000000c0c0c0c000000000ffffffffffffffff3333333333333333ffccffccffccffcc00000000000000000f0f0f0f0f0f0f0f3fff3fff3fff3fffffffffffcccccccc0000000000000000cccccc88cccccc88cccccc88cccccc88
  | 3, 4 => 0xcfcf0000ffff0000cfcf0000ffff0000cccccccccccccccccccccccc88888888ffffff00aaaaaa00ffffff00aaaaaa00ff00ff00ff00aa00ff00aa00ff00aa00ffffffffffff0000cccccccccccc0000ffaaffaaaaaaaaaacc88cc88888888883c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3cffff00000000ffffffff00000000ffff
  | 3, 5 => 0xeeeeaaaaeeeeaaaa0000000000000000cccccccccccccccc3333333333333333ff00ff00ff00ff00ff00000000000000f0f0f0f0f0f0f0f0c0000000c0000000ffffc0c0ffffc0c0c0c0c0c0c0c0c0c0ffffaaaaffffaaaacc008800cc008800ffffff00ffffff00cccccc00cccccc00ffffffffaaaaaaaaffff0000aaaa0000
  | 3, 6 => 0x3333333333333333ccccccccccccccccffffff00ffffaa00ffffff00ffffaa00ff00ee00ff00ee00ff00ee00ff00ee00ff00aa00ff00aa00f000a000f000a000ff00ff00ff00ff0000ff00ff00ff00ffffff0000ffff0000ffff0000cccc0000f0f0f0f0f000f000c0c0c0c0c000c000ff00ff00aa00aa00ee00ee00aa00aa00
  | 3, 7 => 0xffffffffffffffffcc008800cc00880000000000000000003333ffff3333ffffaaffaaffaaffaaffbbffbbffbbffbbffffffaaaaaaaaaaaacccc888888888888ffffffff00000000cccccc0000000000ff00fc00ff00fc00cc00cc00cc00cc00ffffffffffffffffc000c000c000c00000000000555555550000000055555555
  | 3, 8 => 0xfffff0f0ffff0000ffff0000ffff0000ccccc0c0ccccc0c0c0c0c0c0c0c0c0c0fff0fff0fff0fff0ccc0ccc0ccc0ccc0ffffeeeeffffeeeeccccccccccccccccffffffffff00ff00ff00ff00000000000f0ff0f00f0ff0f00f0ff0f00f0ff0f0ccccffff8888aaaaccccffff8888aaaafffffcfcfffffcfc0000000000000000
  | 3, 9 => 0xcfcfcfcfcccccccccfcfcfcfccccccccffffeeeeffffeeeeffffeeeeffffeeeecccccccccccccccccccccc00cccccc00cccc0000ffff0000cccc0000ffff0000a0a0a0a0a0a0a0a0f0f0f0f0f0f0f0f000000000000000003300330033003300ffff00ffffff00ffffff00ffffff00ff00ff000000ff000000ff000000ff0000
  | 3, 10 => 0x333333333333333333ff33ff33ff33ffafaaafaaafaaafaaafaaafaaafaaafaa00000000550055000000000055005500cccccccccccccccccccc000000000000ff00aa0000000000ff00aa0000000000eeeeeeeeaaaaaaaaaaaaaaaaaaaaaaaaffffc0c0ffffc0c0ffffc0c0ffffc0c0ff00ff00aa00aa00aa00aa00aa00aa00
  | 3, 11 => 0xffffcc00ffffcc00ffffcc00ffffcc00eeeeeeeeaaaaaaaa0000000000000000ffffffff00000000ffffffff0000ffff0000f0f00000f0f0f0f0f0f0f0f0f0f0ffffffffffffccccccccccccccccccccffffffffaaffaaffffffffffaaffaaffccff0000ccff0000ccff0000ccff0000fafafafaaaaaaaaa0000000000000000
  | 3, 12 => 0xf0f0c0c0f0f0c0c0c0c0c0c0c0c0c0c0f0f0f0f0f0f0f000f0f0f0f0f0f0f000fcfcccccfcfcccccccccccccccccccccaaaaaaaaafafafafaaaaaaaaafafafafccccccccc0c0c0c0ccccccccc0c0c0c0fffffafaaaaaaaaafffffafaaaaaaaaaccccffccccccffccccccffccccccffccffffffffffffffffcccccc00cccccc00
  | 3, 13 => 0xffffffffffffffffffffaaaaffffaaaa11115555111155551111555511115555ccccccccccccccccccccccccffffffff0000000000000000cc00cc00cc00cc00cccccccccccccccccc000000cc000000eeaaeeaaaaaaaaaaeeaaeeaaaaaaaaaa00ff00ff55ff55ff00ff00ff55ff55ff33333333333300003333333333330000
  | 3, 14 => 0xcc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0cffffffaaffffffaaffffffaaffffffaaffff0000ffff0000ffffffffffffffffffffffffffffffffccccccccffffffffc0c0c0c0ffffffffc0c0c0c0ffffffff3333ffff3333ffff3333ffff3333ffffccccccccffffccccccccccccffffccccffffeeeeffffaaaaffffeeeeffffaaaa
  | 3, 15 => 0xf000a000f000a000f000a000f000a000ffffffaaffffaaaaffffffaaffffaaaaff33ff33ff00ff00ff33ff33ff00ff00eeeeaaaaeeeeaaaaaaaaaaaaaaaaaaaa0000000055555555ffffffffffffffffffcc0000ffcc0000cccc0000cccc0000ffff0000ffff5555ffff0000ffff5555fffffffff000f000fffffffff000f000
  | 4, 0 => 0x333333333333333333333333ffffffffeeaaaaaaeeaaaaaaeeaaaaaaeeaaaaaaff0fff0fff00ff00ff0fff0fff00ff00ffffffffffffffffccffccffccffccffccccffff0000ffffccccffff0000ffffbbbbbbbbaaaaaaaabbbbbbbbaaaaaaaaffff0000cccc0000cccc0000cccc0000ffffafafffffafafffffafafffffafaf
  | 4, 1 => 0xfafaaaaafafaaaaaaaaaaaaaaaaaaaaafafaaaaafafaaaaa0000000000000000c0c0c0c0c0c0c0c0c000c000c000c000f0f0f0f0f5f5f5f5f0f0f0f0f5f5f5f5f0fff0fff0fff0fff0fff0fff0fff0ff00f000f000f000f000f000f000f000f0fcfcf0f0fcfcf0f0fcfcf0f0fcfcf0f0afafafafafafafaf0000000000000000
  | 4, 2 => 0x33000000330000003300000033000000aaeeaaeeaaeeaaeeaaeeaaeeaaeeaaeeeaeaeaeaaaaaaaaaeaeaeaeaaaaaaaaafcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf00000cccc0000cccc0000cccc0000cccc00ff00ff00ff00ff00ffffff00ffffff0f0f0f0f0f0f0f0f0f0f0f0f0000000000000f0f00000f0f00000f0f00000f0f
  | 4, 3 => 0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0cfffff0f0ffff0000fffff0f0ffff0000ffffffff000000003333333300000000f0f0f0f0f0f0f0f0f0f0f0f0f0f00000fffffffffffffffff0f0f0f0a0a0a0a0ffffffffffffffffffff000000000000ff00ff0fff00ff0fff00ff0fff00ff0fccc0cc00ccc0cc00ccc0cc00ccc0cc00
  | 4, 4 => 0xbbbbaaaabbbbaaaabbbbaaaabbbbaaaacccc888888888888cccc888888888888fffffffffffff0f00000000000000000cccc00cccccc00cccccc00cccccc00cccccc0000cc000000cccc0000cc000000fa00aa00fa00aa00fa00aa00fa00aa0000ffffff00ffffff00ffffff00ffffffffffffffffffffffffffffffcccccccc
  | 4, 5 => 0xffccffccffccffccffccffccffccffccffff0000ffff00ffffff0000ffff00ffcc88cc8888888888cc88cc8888888888ffffaaaaffffaaaafafaaaaafafaaaaafcfcf0f0fcfcf0f0cccc0000cccc0000aaffaaffaaffaaffaaaaaaaaaaaaaaaacf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0f00ff0fff00ff0fff00ff0fff00ff0fff
  | 4, 6 => 0xffffffff00000000ffffff000000000033003300ff00ff0033003300ff00ff00ccfcccfcccfcccfcccfcccfcccfcccfcffff0f0fffff0f0f0f0f0f0f0f0f0f0f0000ffff00ffffff0000ffff00ffffffff00ff00ff00ff00ff00aa00ff00aa00fcfcfcfca8a8a8a8fcfcfcfca8a8a8a8ffffaaaaffffaaaaffaaaaaaffaaaaaa
  | 4, 7 => 0xc0c0ccccc0c0ccccc0c0ccccc0c0ccccffffaaaaaaaaaaaa0000000000000000ffff00f0ffff00f0ffff00f0ffff00f08888888888888888cccccccccccccccc03030303030303033333333333333333cccccccc00000000cc00cc0000000000fffffffffffffffff0f00000f0f0000000ff00aa00ff00aa00ff00aa00ff00aa
  | 4, 8 => 0xcc00cc00cc00cc000000000000000000aaaaaaaaaaaaaaaaffffffffaaaaaaaaafafaaaaafafaaaaafafaaaaafafaaaafff0f0f0fff0f0f0fff0f0f0fff0f0f0ccccddddccccddddccccddddccccddddc0c0c0c0c0c0c0c0ccccccccccccccccf0f0fffff0f0fffff0f0fffff0f0ffffcc00c000cc00c000cc00c000cc00c000
  | 4, 9 => 0xf000f0f0f000f0f0f000f0f0f000f0f0ffff0000ffff0000ff00000000000000f0f0f0f0f0f0f0f0ffffffffffffffff0000000000000000f0f0f0f0f0f0f0f0ffeeaaaaffeeaaaaffeeaaaaffeeaaaaccccccccc000c000ccccccccc000c0000000000000000000c0c0c0c0c0c0c0c0aaaaaaaaaaaaaaaafafafafafafafafa
  | 4, 10 => 0xffffffffffffffff3f3f3f3f3f3f3f3ffffffffffffffffffcfcfcfcfcfcfcfcc0c0c0c0ccccccccc0c0c0c0cccccccccfcfcfcfcfcfcfcfcccccccccccccccc00000000ff00ff0000000000ff00ff00cccccc0000000000cccccc00000000000000ffff0000ff000000ffff0000ff00fff0fff0fff0fff0fcf0fcf0fcf0fcf0
  | 4, 11 => 0xff33ff33ff33ff333333333333333333c8c8c8c888888888c8c8c8c888888888ffffffffffffffffff000000ff0000003333303033333030333330303333303033332222333322223333222233332222ccccc0c0ccccc0c0cccc0000cccc0000ffffccccffffcccc0000000000000000ffccffccff00ff00ffccffccff00ff00
  | 4, 12 => 0xaf00af00af00af00af00af00af00af00ffffffffffffffff3333ffff3333ffffccccccccccccccccccc0ccc0ccc0ccc0cccccccc00000000ccccccccccccccccfffffffff0f0f0f0ccccccccc0c0c0c0050505055555555505050505555555550f0f0f0f0f0f0f0f0f0f00000f0f0000ffff0000ffff0000fff00000fff00000
  | 4, 13 => 0xffccff00ffccff00cccc0000cccc0000ffffff00ffffff00ffccff00ffccff00ccccccc0ccccccc0ccccccc0ccccccc0e0e0e0e0a0a0a0a0e0e0e0e0a0a0a0a033333333333333333030303030303030f000f000ff00ff00f000f000ff00ff00ccccccccffccffccccccccccffccffccf0f0f0f0f0f0f0f0f000f00000000000
  | 4, 14 => 0xf3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3ffffffffffffaaaaffffffffaaaaaaaaaaffaaaaaaffaaaaaaffaaaaaaffaaaacccc0000cccc00000000000000000000ccccccccc0c0c0c0cccccccc00000000ffffffffffffffffffffccccffffcccccccccccccccccccccc00cc0000000000000000000000000000ff00ff00ff00ff
  | 4, 15 => 0xffff0000ffff0000000000000000fefeaaaafefeaaaafefeaaaafefeaaaaaaffaaffaaaaaaaaaaffaaffaaaaaaaafaaaaaaafaaaaaaafaaaaaaafaaaaaaafffffafafffffafafffffafafffffafacccc0c0ccccc0c0ccccc0c0ccccc0c0c00000000ffffffff0000ffffffffffffffffffff333333333333333333333333
  | 5, 0 => 0x5555000055555555555555555555e0e0a0a0e0e0a0a0e0e0a0a0e0e0a0a003030303030303030303030303030303f0f0f0f0c0c0c0c0c0c0c0c0c0c0c0c000000000000000003333000033330000fffff0f000000000ffff000000000000cccccccc00000000cccc000000000000f3f3f0f0f3f3f0f0f3f3f0f0f3f3f0f0
  | 5, 1 => 0x3333333333ff33ff3333333333ff33ffffffffffaaaaaaaaf0f0f0f0a0a0a0a0ccc0ccc0ccc0ccc0c0c0c0c0c0c0c0c0cfcf0f0fcfcf0f0fcfcf0f0fcfcf0f0ffffffcfc00000000fffffcfc00000000ffffffffcc00cc00ffffffffcc00cc00ffffaaaaeeeeaaaaffffaaaaeeeeaaaa00ff00f000ff00f000ff00f000ff00f0
  | 5, 2 => 0xfff0fff0fff0fff00000000000000000ffff0000ffff0000ffff3333ffff3333fffffffff0f0a0a0fffffffff0f0a0a0ff000000ff00ff00ff000000ff00ff00fffffcfcfffffcfcccccccccccccccccffffaaaaffffaaaaffffffffffffffffffffffff00000000f000f0000000000000000000ffffffff00000000ffff0000
  | 5, 3 => 0xcfcfcfcf00000000cfcfcfcf00000000eeeeaaaaaaaaaaaaeeeeaaaaaaaaaaaaffffffffc0c0c0c0c0c0c0c0c0c0c0c0ffffffffffffffffffccffccffccffcc00ff00ff00ff00ff0fff0fff0fff0fffccccccccccccc0c0ccccccccccccc0c00000000000000000cccc0000cccc0000aaaaaaaaaaaaaaaaaaffaaffaaffaaff
  | 5, 4 => 0xaaffaaffaaffaaffffffffffffffffffcccccfcfcccccfcfcccccfcfcccccfcfcccc0000cccc0000cccc000000000000ffffffaaaaaaaaaaffffffaaaaaaaaaaffff0000ffffffffffff0000ffffffff00000000ffff000000000000ffff0000fffffffff0f0f0f00000000000000000f0f0f0f0f000f000f0f0f0f000000000
  | 5, 5 => 0xccffccffccffccffccccccccccccccccfff0faf0fff0faf0fff0faf0fff0faf0c0000000c0000000c0000000c0000000ffffccccffff0000cccccccc00000000cf00cf00cf00cf00cf00cf00cf00cf00fffffcfcfffffcfcfffffcfcfffffcfcaaffaaffaaffaaff0000000000000000ffff0000fff00000ffff0000fff00000
  | 5, 6 => 0xfa00fa00aa00aa00fa00fa00aa00aa00ffffccccffff0000ffffccccffff000000003333000033330000333300003333eaeaaaaaeaeaaaaaeaeaaaaaeaeaaaaaffffffff00000000ffffffffffffffffccccffffccccffffccccccccccccccccf0f0f0f00000f0f0f0f0f0f00000f0f0f0fff0ff00000000f0fff0ff00000000
  | 5, 7 => 0x3333333333333333fffffffffffffffffcfcfcfcececececfcfcfcfcececececff00ff00ff00ff00ff00ff00cc00cc00fcfc0000fcfc0000cccc0000cccc0000ffffffff0f000f00ffffffff0f000f00ffffffffffffaaaaffffffff000000000000000000ff00ff00ff00ff00ff00ffffffffffaaaaaaaaffffffffffffffff
  | 5, 8 => 0xfcfca8a8fcfca8a8fcfca8a8fcfca8a800ff00ffffffffff00ff00ffffffffff33333300333333003333330033333300cccccccc00000000c0c0c0c000000000aaaaaaaaaaaaaaaaeeeeeeeeeeeeeeeecccccccccc00cc00cc00cc00cc00cc003333ffff000000003333ffff00000000fff0fff0fff0fff0f0f0f0f0f0f0f0f0
  | 5, 9 => 0xcc00cc00cc00cc00cccccccccccccccc30303030f0f0f0f030303030f0f0f0f0ccccffffffffffffccccffffffffffffccffffffccffffffccffffffccffffffccccfcfcccccfcfcccccfcfcccccfcfcccffccffccccccccccffccffccccccccaaaaafafaaaaafafaaaaafafaaaaafafcccccccc0000cccccccccccc0000cccc
  | 5, 10 => 0xffff0000ffff0000f0f0000000000000cccc0000ffffffffcccc0000ffffffffffffffffaaaaaaaaffffaaaaaaaaaaaaaaaaaaaaaaaaaaaaffffaaaaffffaaaac0c0c0c0f0f0f0f0c0c0c0c0f0f0f0f0cfcfcccccfcfcccccfcfcccccfcfccccffffffffeeeeeeeeffffffffeeeeeeeefafafafafafaaaaafafafafafafaaaaa
  | 5, 11 => 0xfffffffff0f0f0f0ffffffffc0c0c0c0cc00ffffcc00ffffcc00ffffcc00ffffff00ff00aa00aa000000000000000000333333333333ffff333333333333ffff0fff0fff0fff0fff0fff0fff0fff0fffc0c0c0c0c000c000c0c0c0c0c000c0000000ffff0000aaaa0000ffff0000aaaafff0fff0ff00ff00fff0fff0ff00ff00
  | 5, 12 => 0xccccccccc0c0c0c0c0c0c0c0c0c0c0c0afafafafaaaaaaaaafafafafaaaaaaaaffff3333ffff3333ffff3333ffff3333fffffffffffffffff000f000f000f000ccc0ccc000000000ccc0ccc000000000fffff0f0f0f0f0f0fffff0f0f0f0f0f0cc00cccccc00cccccc00cccccc00cccc00000000000055550000000000005555
  | 5, 13 => 0xffff0000ffff0000ffff0000ff000000cc00cc00cc000000cc00cc00cc000000ccccccccccccccccccffccffccffccffff00ffffff00ffffff00ffffff00ffff0000ff000000ff000000ff000000ff00cc00cc00cccccccccc00cc00cccccccceeeeeeeeeeeeaaaaeeeeeeeeeeeeaaaaf0f0f0f0f0f0f0f0f0f0f000f0f0f000
  | 5, 14 => 0xaaaaaaaaaaaaaaaaaaaaffffaaaaffffccccccffccccccffccccccffccccccfffcfcfcfcccccccccccccccccccccccccfffff0f0f0f0f0f0f0f0f0f0f0f0f0f0ffffffffc0c0c0c0ffffffffc0c0c0c0000000000000000000000000ffffffffcccccc00cccc0000cccccc00cccc0000fffffffffffffffff0f0f0f000000000
  | 5, 15 => 0x33ffffff33ffffff33ffffff33ffffff00ff00ff00ff00ff00ff00fffffffffff0f0f0f0a0a0a0a0a0a0a0a0a0a0a0a0ffffffffffffffff3300330033003300fffffffff0f0f0f0ffffffff000000000f0f0f0f0f0f0f0f0f000f000f000f0000ff00ff00ff00ff00000000000000000000ffff0000ffff0000ff000000ff00
  | 6, 0 => 0xff00ff00ff00ff00fffffffffffffffffcfcfcfcf0f0f0f0fcfcfcfcf0f0f0f03f3f00003f3f00003f3f00003f3f0000fffafffaaaaaaaaafffafffaaaaaaaaaffffffffffffffff0000000000ff00ff3333000000000000333300000000000033333333333333333333000033330000cccccccc0c0c0c0ccccccccc0c0c0c0c
  | 6, 1 => 0xffccffccff00ff00ff00ff00ff00ff00cccccccccccccccccccccccccc00cc00ee00aa00ee00aa00ee00aa00ee00aa00f0f0f0f0f0f0f0f0f0f0f0f0f000f000ffffaaaaffffaaaaffffaaaaaaaaaaaa0000333300003333333333333333333300005500000055000000550000005500ffffffffffffffffccc0ccc0ccc0ccc0
  | 6, 2 => 0xcccccc00cc00cc00cccccc00cc00cc000000000000000000ffff0000ffff00000000000000000000cccccccc00000000cfcfcfcf0f0f0f0fcfcfcfcf0f0f0f0f3fff3fff3fff3fff3fff3fff3fff3fffff0f0000ff0f0000ff0f0000ff0f0000ff00aa00aa00aa00ff00aa00aa00aa00cccccccccccc0000cccc0000cccc0000
  | 6, 3 => 0xf0f0f0f0f0f0f0f0f0fff0fff0fff0ffffaaaaaaffaaaaaaaaaaaaaaaaaaaaaaffffffffffffffffcccccccccc00cc00ffffffffffff0000ffff0000ffff000000000000ffffffff0f0f0f0fffffffffcc00cc00cc00cc00cc000000cc000000ffffaaffffffaaffffffaaffffffaafffffcfffcfffcfffccccccccccccccccc
  | 6, 4 => 0x3f3fffff3f3fffff3f3fffff3f3ffffff0f0f0f0f0a0f0a0f0f0f0f0f0a0f0a0ff00fc00ff00fc00ff00fc00ff00fc00f0f0f0f0fffff0f0f0f0f0f0fffff0f0cc00cc00cc00cc00cc00cc0000000000ffff0000ffff0000ffff0f0fffff0f0fffff0000ffff0000ffff00ffffff00ffaaafaaafaaafaaafaaafaaafaaafaaaf
  | 6, 5 => 0xffffffffffaaaaaaffffffffffaaaaaafff0fff0ff00ff00ff00ff00ff00ff0000005555000055550000000000000000000000000f0f0f0f000000000f0f0f0fffffccccffffccccffff0000ffff0000ffffffffcccc0000ffffffffcccc0000fff0aaa0fff0aaa0fff0aaa0fff0aaa0c0ffc0ffc0ffc0ffc0ffc0ffc0ffc0ff
  | 6, 6 => 0xaaaaaaaaffffaaaaaaaaaaaaffffaaaaffff0f0fffff0f0fffff0f0fffff0f0fffffffffafafafafffffffffafafafafcccc0000cccccccccccc0000cccccccc00000000ffffffff00000000ff00ff00a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0fffffffffff0fff00000000000000000ccff00ffccff00ffccff00ffccff00ff
  | 6, 7 => 0xffffffffffffffffccccffffccccffffffffff00ffffff00ff00ff00ff00ff000f0f00000f0f00000f0f00000f0f0000fcf0fcf0fcf0fcf0cc00cc00cc00cc0000cc00cc00cc00ccccccccccccccccccc0c0c0c0c0c0c0c0c0c0c0c000000000ffffffffffffffff333300003333000030003000300030003000300030003000
  | 6, 8 => 0x3f003f003f003f003f003f003f003f00fcfcf0f0fcfcf0f0f0f0f0f0f0f0f0f0afafafafafafafafaaaaaaaaaaaaaaaacccccccccc000000cccccccccc000000ffffffffffffffff00000000ffffffff00000000ffffffff000000000000000000000000ccccccccccccccccccccccccccccccccccccccccc000c000c000c000
  | 6, 9 => 0xff00ff00ff00ff00ff00ffffff00ffffffccffccffccffccff00ff00ff00ff00ffffffffffffffff00ff00ff00ff00ffffffaaaaffffaaaaffffaaaa0000000033ff000033ff000033ff000033ff00003333ffffffffffff3333ffffffffffff30300000303000003030000030300000ccc0c0c0ccc0c0c0ccc0c0c0ccc0c0c0
  | 6, 10 => 0xfafaaaaaaaaaaaaafafaaaaaaaaaaaaacfcfffffcfcfffffcfcfffffcfcfffff000f000f000f000f000f000f000f000fff00ff00ff00ff00ff00ff00ffffffffcc00000000000000cc00000000000000f0f0f0f0f0f0f0f03030303030303030ffffffccffffffcccccccccccccccccccc00cc00ffffffffcc00cc00ffffffff
  | 6, 11 => 0xfc00fc00fc00fc00cc00cc00cc00cc00333333333f3f3f3f333333333f3f3f3fffffffffffccffcc0000000000000000cc00cc00c000c000cc00cc00c000c000ffffffffffff0000000000000000000005055555050555550505555505055555ffffaaaaaaaaaaaaaaaaaaaaaaaaaaaa00005555555555550000555555555555
  | 6, 12 => 0xffff0000ffff0f0fffff0f0fffffafffafffafffafffafffafffafffafffccffccff00ff00ffccffccff00ff00ffccccccccccccccccffffffffffffffffff00ff55ff00ff55ff00ff55ff00ff55ffffffffffffaaaaaaaaaaaaaaaaaaaaccccccccccccffffccccccccccccffffaabbaabbaabbaabbaabbaabbaabbaabb
  | 6, 13 => 0xffffcccccccccccccccccccccccccccccccfcccfcccfcccfcccfcccfcccfcccfc0f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0333f333f333f333f333f333f333f333f333033303330333033303330333033300000000000000000ffffffffff00ff00cccccccccccccccccccccccccccc00000000ffffffffffff0000ffffffffffff
  | 6, 14 => 0xff00ff0000000000ff00ff0000000000000000cccccccc00000000ccccccccff33ff33ff33ff33ff33ff33ff33ff33000000000000ffff000000000000ffffffffffffffffffffcccccccccccc000033333333333333330000000000000000cfffcfffcfffcfffcfffcfffcfffcffffcccfcccfcccfccccccccccccccccccc
  | 6, 15 => 0xf0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c0f0f0000000000000f0f0000000000000ffffffccffffffccffffffccffffffccfcfcfcfcfcfcfcfcf0f0f0f0f0f0f0f000000000000000000000ffff0000fffffffcfffcfffcfffcfffcfffcfffcfffc0000ffff000000000000ffff00000000fcccfcccfcccfcccfcccfcccfcccfccc
  | 7, 0 => 0xfcfc0000fcfc0000fcfc0000fcfc0000fffff000fffff000fffff000fffff0000000000000000000ffffffff00000000f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c0ffffffffff000000ffffffffff0000000000000000000000ff00ff00ff00ff000f0f0f0f000000000f0f0f0f00000000ffffffff0f0f0f0fffffffff0f0f0f0f
  | 7, 1 => 0xffffff00ffff0000ffffff00ffff0000fff0fff0f0f0f0f0fff0fff0f0f0f0f000000000000000000f0f0f0f0f0f0f0fffffffffccccccccffffffff00000000ffccccccffccccccffccccccffccccccff000000ff0000000000000000000000ffffffffffff0000ffffffff00000000ffffccccccccccccffffcccccccccccc
  | 7, 2 => 0xf0f0f000f0f0f000f0f0f000f0f0f000fffffffff0f0f0f0f0f0f0f0f0f0f0f0f000f000f000f0000000000000000000ffffffffffccffccffffffffffccffccfffffffffff0fff0fffffffffff0fff0fff0fff0fff0fff0ff00ff00ff00ff00f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c00f000f000f000f000f000f000f000f00
  | 7, 3 => 0xf0f0f0f0f0f0f0f0000000000000000ffffffffffffccccffffffffffffccccffff0000cccc0000ffff0000cccc0000c0c0c0c0c0c0c0c00000000000000000ffffffffffffffffff00ff0000000000fffffffffffffffffffffffff0f0f0f0ffffffffffffffffffffffffff00ff00ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0
  | 7, 4 => 0xffffffff00ff00ffffffffff00ff00ffffffff00ffffff00ffff0000ffff0000fcfcfcfc00000000fcfcfcfc0000000000cc00cc00cc00cc00cc00cc00cc00ccffffff00ffffff000000000000000000fff0fff000000000fff0fff000000000f0f0f0f0f0f00000f0f0f0f0f0f00000fcfcccccfcfcccccfcfcccccfcfccccc
  | 7, 5 => 0xffffff00ff00ff00ffffff00ff00ff00ffff0000000000000000000000000000ffffffffffffffffffffffffaaaaaaaaffffffff0000ffffffffffff0000ffffffccff00ffccff00ffccff00ffccff00ffffffff33333333ffffffff33333333fffffffffafafafafffffffffafafafaffffffffffffff00ffffffffffffff00
  | 7, 6 => 0xff00ff00000000000000000000000000cccccccc000000000000000000000000fffffffffffffffffff0fff0fff0fff0ffffff0000000000ffffff0000000000ffffffffffffffff0000ffff0000ffffffffffffffffffffffffffffffff00000f0f0f0fffffffff0f0f0f0fffffffff
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xc0a05800400c0a05408400c0205013400c0a04811401c1003c0e401c0d0300b400c0a02408401c0601404400c02004004
  | 5, 0, 0 => 0xc070b01c011403028010ac00500c070182a08540301c100a421500c07028160854030402809c21500c07028260854240402507004501c2408c1c0114070881007c21500c07028200454070281007c1e500c0a074190014030281c06c00501c1a040190614070081005c0e5
  | 5, 0, 1 => 0xc020403b0854030283a0e435500c280e0310854070301c0c40b500c100c833085403008370c421500c0a0d8330854030281407035501c100d01c039403008230cc21500c070c8310854070c0060640b500c020402f00140301c060b821500c140a81c04d40301c060b4045
  | 5, 0, 2 => 0x1c48040050114030280107000500c07028470854030083808c215028060e04608540301c1003c21501c0207c3108540300810114215110070182d08544301c100300b500c0a0404210544000c0a0041c501c3f0f81c0394030083d0640050400c0703302d40301c0a0f0215
  | 5, 0, 3 => 0xc0a150190214070181f14c21501c100c8460854070285207c21500c070080108540301c5108c21500c500281508540301c0a13c1e5138070284d07d40301c100b81e501c24018190114070280603021501c0208c4608540301c0613021500c070404b1054070404a124215
  | 5, 0, 4 => 0x403f0703303940310c0a05013500c070402d1694071341f0b821501c0a0405916140309c2c0700b501c3f070310394070185711821500c0a018420854030284d0e021500c0a158010014100a0381182150081007c380854030280605021501c020404a08540a1541f070135
  | 5, 0, 5 => 0x1c2418c1c01140301c061880b500c0a0183808540301c2312421500c101841c0114030286007035501c5f0405e0854030402707004500c070184b0854030280604821500c0a0405d001403008100e435501c510401f085407170100640e516c030280100144e01c0a0181f5
  | 5, 0, 6 => 0xc070406c02d403040381ac21500c021a839085403040280e02150283d07c1c0014070401f12421501c100301c02d40301c101a421500c0204037085407040680700e501c24040191694070281f19c21500c550b81c04d4030281019800501c020405e1694031940a190585
  | 5, 0, 7 => 0x1c020407308540301c100fc4150287207c1c0d544e00c07028475040450fc1c03940a0181f0cc21500c710287008540a1341f0e021500c0a018450854030081009c21500c0a1bc1c04d40301c101b85a500c0a0183b08544e00c070182e501c0a1b41f08540301c0615c215
  | 5, 0, 8 => 0xc070187b0854070401f0c821500c070287a085403028100e408501c0207c2308540301c020f821500c071e41c0d54070c0780640b51dc070402d0854030287607013500c0a0707504d40310c0a02435500c070c8230854030f42e07000500c100a03b08547401c100301c5
  | 5, 0, 9 => 0x28450f81c03940301c2808c21501c0a0181f085410030270700b520007018050854070407f0700e501c0a1f8590854030287d05013513803028060e145b01c100fc0e501c0a0340c08547c01c10014215
  | 6, 0, 0 => 0x301c8a0705304d80000c07028102242160000301c0a0408808580000c0a0401c1d421600087218100641c03980000c070081008c2160004e01c0a0401f07180016c0301c0a11c21600003028550641c04d80000c07214100640b60000301c840b81c08580000c0a0041c0cc21600003028100e08308580000c07028640703560000301c102081c02d8001380301c102041c6
  | 6, 0, 1 => 0x3250100e01c02d80000c070081024c21600007008101b84608580000c070b81c248216000032443d0641c0018000281f0e01c0c42160000301c0a2403108580000c070081023c21600007218100e41c03980000c070288e0702160000301c102341c08580001c0a2301f0702160000310c070280108580000c0a040760702160000301c02040190d580022c0a0401f070216
  | 6, 0, 2 => 0x301c0a2701c08580001c101cc1c14c2160000326c070402e08580000c07028630700460000301c0a190210458000283d0641c11800600003028102683808580001c99028230702160009800c0a1c81907180000c7102810064216000070281025c1c08580000c710280606421600007040191244608580301c0a040960844170000a0401c0ec4608580000c0704019254216
  | 6, 0, 3 => 0x4e00c072a81006580000c07028a90702160005b01c102a05308580000c02040390840060000729c1007c1c08580000c07298a50702160000301c0a018a408580000ca3040190700460000301c0a040a208580001c0a0401c28421600003280020403908580000c02040190e02160009f0281007c1c08580000c070089e0c42160005b00c070404c08580001c020409d118216
  | 6, 0, 4 => 0x32b807008640858002d007028100641e600003028062cc3308580000cb204038070216000b100c070288a07180001c1007c1c2c02160000301caf0401908580000cae01c2a0702160005b01c240401901180000c07028010700060000302823070ad08580016c0702810030216000ac01c0a08c1c08580000c380703114c2160000302810240330858002ac0301c100b8216
  | 6, 0, 5 => 0xc070182e08540000c07008102ccbf60005b01c1007c5308580000c07040be070216000bd028100e01c08580001cbc2ec19070136000ba01c0a0181908580000c0a040b907021600003028b81801c08580000c07144102742160000a040450704608580000c07028b70702160004e16c0301c0a08d80013803028b6070336000430281007c3808580001c0a0401f2d4216
  | 6, 0, 6 => 0x301cc60641c01180030cc2008100642160000301cc50643108580000c0a0402f0ac0060000a0e0230704608580000c07040620700b600003028060b43308580000c0702810310216000030282c0703308580000c0a0f438070216000c33080a1b419085800138030281009c1c6000070286d0644608580000c07040c107021600003028722cc1c0d580001c0a040c005c0e6
  | 6, 0, 7 => 0x301c0a0401916980000c07340100642160004e00c070281033d80001c0a0401f338216000cd0281007c1c00180000c073302e0701360000301c0a0401932d80000c070641c3282160000301c100e82e0858001380702810070c960000310c100e05308580000c4301c0a0b0216000030286a0bc1c00180301c0a040c8084587000030281031c1c08580000c0a31838070216
  | 6, 0, 8 => 0x301c480402e08580000c0a040d707000600007028103581c08580001c300401c3540b60000301c510401908580000c070fc1c0c421600003028380041c08580000c070402d3502160000301c510181908580016c03028100502160000a040171141c03980001c240403907004600003028720b41c0d58002e80729c640702160000301c0a070d30d580000cd234410064216
  | 6, 0, 9 => 0x301c0a38c1908580001c0a07c3e07021600007028730702104d80001c103881f14c2160000301c020e43108580001ce1380190702160000301c0a0401710580000c02040df0cc216000070288a1cc1c04d80001c0a0401c3782160000301cdd0b81c0858003700a36c3807021600007368100641c08580000c07008103642160000301c0a040d808580016c0301c0a2d8216
  | 6, 0, 10 => 0x301c0a040eb08580000c0a0407d050216000ea01c86040190718003a4db3a019070216000030283d0642b00180000c0729c06064216000030b81c0c43308580000c43028100e43560000301cd10401939d80016c0704057118216000030403f0703308580000c0708c1c130216000033980a1801c08580016c03028101082160000301c0a040e507980000c0702806390216
  | 6, 0, 11 => 0x301cf60401908580000c02040390cc2160000310c070b83108580000c07028103d42160000301c0a018f408580016c0301c2e08c2160000301c0a018f308580000c073c8f1064216000f001c020401908580000c0717010064216000ef01c0a0181903980000c4301c100fc216000ee01c100b81c08580000c073b4230702160000301c0a040d507980001c103b01c14c216
  | 6, 0, 12 => 0xa0401f070ad08580000c070401914c1e600003028553f01c04d80001c86040fb0700e600003028062cc3808580000c073e806064216000030409a0a03808580000c07008f90642160000301cd10402e08580000c0a154f8070136000070281005c1c03980013803028380703160000301c3e0705308580000c07028103dc21600003028102403808580001c0a0403f0700e6
  | 6, 0, 13 => 0x4e16c070281007d8001f0070281017821600007028301e01908580000d03040380702160005b00c0a1541904d80000c0a40819070136000070290107c1c08580016c0301c0a1903560000301c0a0190008580001c103fc190700460004000c0a0402f07180016c0301c0a3f8216000070c0020401908580000c100b8270702160000301c0a040fd08580001c1f08c1c14c216
  | 6, 0, 14 => 0xa018190cc4608580000c070a81c0841360000721810070d503980000c070406e0841860010913803028100e180000c07040cf0b82160000301c8a0a81c04d80000c070187014c2160000301c100b90808580001c100b81c3242160000301c100710708580000c0a019060642160000310c100b83308580000c070290508c21600003028101583808580000c0700810410216
  | 6, 0, 15 => 0x3028230501c08580000c0743c1006418600007040592041c08580000c07028064382160000301c104341c08580001c0a040901182160000301c064301908580000d0b040380702160000301c021902104d80000c07018190b8216000ba01c100b81c08580000c070086a06421600007428100b81c08580000ccd028060640060000000c0a0041c0014000000301c0a11c215
  | 6, 1, 0 => 0x70401f0b81c2fd80000c104541c0cc2160000301c101b8490858001380301c020406460000301c020411408580001c101cc2a0702160000301c0a0711304d80000d120402e0702160000301c0a444190858001380301c100a81c60000301c0a2281c0d580001c0a018b31182160000a1c819070460d580016c0301c1012c2160000301d10040190858001380301c020405e6
  | 6, 1, 1 => 0x3040810702100180000c0a08c1c0cc2160000a040450702103980000c07029180703560000301c51041170858000403807053118216000070282c0704608580000c0a154390701360000301c0a0191608580000c0a190140701360000301c0a0741908580000c070281c06c2160000301c020402e08580000c07040570702160000301c060e45308580000c07008b308c216
  | 6, 1, 2 => 0x7040590705308580000c070280646c2160000301c0a0646708580016c03028100e02160000301c0a08d1a08580016c03028060e0216000033a4d10401908580000c07041190702160010900c070282308580001c100301c0840b600007028060b44608580000c070409d1242160004e00c070402e07180013807028103881f6000070405e0fc1c03980000c0a040c0114216
  | 6, 1, 3 => 0x301c0a0192208580000c0a4843807021600003029201c8190d580001c0a47c1f070216000070401f0704c08580000c0702810478216000070281f20c3108580000c0a0411d070216000072640a0181908580000c0a0409a0ec2160000301c102cc3208580000c072302e07021600007028104701c0d580000c4301c0a08c2160000322c100b81c08580000c0702806320216
  | 6, 1, 4 => 0x301c020406e08580000c07028104981e600003028100e02116180000c0a040190712560005b01c1007c2e08580000c0a0bc0107000600003028100501c04d80000c0a041240702160000301c0a0412308580001ced0401f07021600080090100e01c08580001c0a0405e0385860008001c100301c08580000c070400c0700b60008001c0a0185e08580016c0301c101880b6
  | 6, 1, 5 => 0x310c100e02e08580000c070402e2d4216000030283d0641c00180000c07008100bc2160000a0412a0703308580000c07028104a42160000301c0a0183808580000c070286d27421600003028100703b0858003bc070402e0700e600007028190712808580000c070081049c2160000301c5104019079800028bc154190701360000709010070d5011800138070281f08c1c6
  | 6, 1, 6 => 0x301c0a0413208580000c074c4230702160000301c023543108580001c0a0401c4c021600007028104141f08580000c0a040e20e02160000301c020412f08580001c2e0703111821600007090104b81c01180001c0a0412d1cc2160004e00c07028061c180000d2c04019070046000070400c0705308580000c100a0b30e02160000310c0a0403708580000c07028064ac216
  | 6, 1, 7 => 0x301c0a018050858001380301c0204134600007041370704608580000c020405506421600003008a30401908580000c07028230703560000301c0a4d81c08580000c07041350702160000301c0a08ca208580000c070280634c21600007008100e44608580000c07028064d021600003028100e01c01180000c07008104cc2160004e00c0708c1c14d80000c0a2683808c216
  | 6, 1, 8 => 0x5b01c0a0401703980001c0a0413c0700e60000301c02040cf08580000c02040d50cc2160000301c0a4ec1908580000ccd0402e0700060000310c0a1a8390858000402e0703311821600003028190041c00180001c0a08c1c4e82160000301c0a0644708580000c500287206421600003029390703308580000c070402e4e0216000070281f0703108580000c0a04045070216
  | 6, 1, 9 => 0xa0401f0703308580000c070083d0642160000301c0a1e01908580000c0a071400cc2160000301c0a134b308580001c30040640700b6000030408107033085800028102f0380702160000301c024fc640858001380a04038070466000032b80a0e83908580010c070402e1182160000a0400c09c1c08580000c07028104f82160000301c510403908580000c070293d084416
  | 6, 1, 10 => 0xe90911f0641c08580000c07028065102160000301c0a0405e07980000c0750c100641c60000707c2e08c1c08580001c0a508190702160000301c105041c01180000c0a210380702160000301cb60705308580000c07008c6064216000070281007d1a085800424070281007c2160000310c070408108580301c0a0409608458700003040140705308580013807028101641c6
  | 6, 1, 11 => 0x301c0a0194908580000c9b028100e02160005b00c070405708580000c07028065202160004e00c070401c13180000c50028060e42160008001c1051c1c08580000c0708d3814c216000dc01c0236c1908580000c0700810518216000c33080a08c1c08580001c0a07c1c3f821600007028230704608580001c0a041450700e600007264100b81c08580000c07028101901e6
  | 6, 1, 12 => 0x7218101781c03980000c07070fe14c2160000301c100a03808580000c07028cf0c42160000301c0a0041c0858001385b00c070402e6000070281c3243108580000c070414c0700b60000301cbb08c1c08580000c0a0414b070006000ab00c0a0403808580013807028100301c60005b00c0a0402f00180001c9902810064586000ac01c100b81c0858c2528db3a019070217
  | 6, 1, 13 => 0xc0a0183808540054407008100642160004e00c07008190c580000c86040380702160000301c020415008580001c86040640700e60000a0409a07c3808580000c070280622821600003154190705304d80001cdb3a019070046000074c41007c1c08580000c87440100642160000301c0a0414f16180000c070294e08c2160000301c64070530d580000c0714410534216
  | 6, 1, 14 => 0x15901c020405e08580000c0a0403a0e0216000030409a0e05308580000c07008105602160004301c0a040c908580055c07028100641c60000301d560406e08580000c07554190702160000301d540b81c08580000d53028100640060000301c0a4443908580000c0a228140701360000301c0a01952085800040380b81c1182160000310c0a0402708580000c43008100e0216
  | 6, 1, 15 => 0x15d00c0a0403808580000c070283919c216000b100c0a1541907180000c0a2281c0cc1360005b00c0a0f41900180000c072a41c14c2160000301c103003f08580000c070081045c21600007028730703108580001c100fc1c0840e60004e00c02040190cd80000c070281024021600003570510401908580000c0a33038070136000070281056c1c08580000c07568100b4216
  | 6, 2, 0 => 0x301c0a0b01c08580000c0747c2e0702160000301d642941c08580001c02040d511821600003298e80e01c08580000d63041620702160000301d1f0b41c01180000c0a041610e021600003580070402d0858001380301c02040b360000301c020415f08580000c48028100e02160015e00c070281006580001c0a0c0230702160004e00c07028b607180000c0a1c819070356
  | 6, 2, 1 => 0x70401f4e05308580000c0a0f56707000600003040c7070530858001380301c0a018d560000301c02040fc08580010c07028101cc2160004e00c07008100b580001c240405e0700460000301c020416608580000c0a1556507013600007040810704608580000c101143f0702160000301c0a08c2b08580016c03028101142160000a04073070330858002e80702864070356
  | 6, 2, 2 => 0x3028d10403808580000c07344100640460004e00c07028105b580016c030283808c2160000301c0a0416c08580000c070296b3f82160000301c0a5a81908580000c0a5a41c0cc2160000301c0a5a02308580000c07028062582160000301c020401907980001ced0405e4682160000301c51040d50858003b80a040380702160004e00c070b82307180000c0704039124216
  | 6, 2, 3 => 0x3040140a81c08580000c07029720642160000301c0a018190d580000c070a81c0c42160000301c105c44908580000cae008720642160000301cc50401908580016c0a0401f0cc2160000301c064985308580000c0a041700cc2160000301c100b83208580000c0702823084416000030296f08c1c08580000c075b80a08c21600007028101341f08580000c0702806064086
  | 6, 2, 4 => 0x301c0a3002308580000c070286d0e421600003008101783308580000c070b81c0c421600003028100e108085800028100e01c3242160000301c0a0414407980000d78028100644160000001c100301c02d40001c0a5dd760702160000301c020417508580000c075d0190700460000301c0a0189308580000c0a0417311421600007040050700e02d80000c07008640c4216
  | 6, 2, 5 => 0x301d7f0401908580000c07028105f821600007028104701c08580000c100b41c0cc0460000301c0a0197d08580000c07041370702160000310c070402a08580000c0a0183908400600003028190717c00180000003040280e021500003028725ec1c085800028100641c5e82160000a2d81c0cc4608580000c4301c105e42160000302806064380858002e80a04038070216
  | 6, 2, 6 => 0x301c0a6201916180001c0a0418707c2160000301c020418608580000c4301c100b821600007090104ac1c01180000c0a0641c61435600003028106101c08580000c4301c1060c21600003608105881c08580001d81040190700b60000301c910181908580000c070081060021600030040190703302d80000c0a008100e02160000a040e207c3308580001c1005c1c14c0e6
  | 6, 2, 7 => 0x70418f0641c03980000c070081063821600003028a308c1c08580001c02040bc064216000070281007c2b08580000c100bc810700060004e01c0204019119800110073441006421600007218105201c03980000c0a6341c63021600007040190718b02d80000c070289a08c216000030288c0e01c08580000c0700810628216000070c0102cc1c02d80000c0a04189070216
  | 6, 2, 8 => 0x301c1033c3208580000c070186414c21600007029680401f08580001c300402d0700b600003028551781c04d800138070401f0b81c600007648300401902d80000c070299106421600003028550641c0d580000c4301c0a0f821600003028100643307980000c070281c64021600007090100141c01180001c0a2281c118136000030285508c1c08580001c0a1a81f070216
  | 6, 2, 9 => 0x301c0a0199608580000c0702806654216000030280637c3308580001c106501c118216000072f40a08c1c08580000c07028d519c2160005b00c0a1c8190d580000c07008105042160000301c0a040b307980001d6e0281007c2160004e00c071441006580001c860641c0c40e60000301c0a0419308580000c65028100645860004301c0a07c230858001380301c0a019266
  | 6, 2, 10 => 0x73b4100301c08580000c070402e0703560000310c0708c5308580000c07008100c82160000301c1919c5308580016c030403814c2160000301c0a0719a08580002838070311182160000301c100b81c66580001c2447c19070046000030409a0e02e08580000c0a040382d4216000030402f0705300180000c07008106602160000304038070b008580065c0301c100b41c6
  | 6, 2, 11 => 0x1a0028100641c08580067c0a0419e0702160000301c104381c01180000c5001c0a1c021600c070299d070210d5c0000c100a0190e02160000301c020419c085800264910401907000600007218102cc1c03980000c0a040384e02160000301c100b44102d80301c0a0414108441700003028060e43308580001c0a0401f0719b600007040190301c02d80001c0a1641c0c4216
  | 6, 2, 12 => 0x99028100e01c0858003080a041a30702160000301c0a041a208580000c070284d064216000030401c13033085800028101541f0702160000a07c3808c1c08580000c07008cc064136000070402d070460118001380301c0a0185e60000301c0a0181939d80001c240641c0c40460000301c0a071a108580001c860402d0700e60000a0401f1141c08580000d6352823070216
  | 6, 2, 13 => 0x4e00c070281919d8001385b00c0a0403860000301c0a019a608580000da552810064216001091380301c0a08d80000c070407f0702160004e00c0a08c1c0cd80000c3808c1c14c216000ac028100e01c08580016c030402e0cc2160000301c0a1582308580000c07040810702160000301c6d06453085800028100301c0cc2160000301da40401908580000c0714410190216
  | 6, 2, 14 => 0x301c0a0182f08580000c0a550380702160008016c070400508580000da8028100640060007c00c070402d08580000c0a041a707021600007028061c04608580001c240402d0700460000301c810041c08580000c07008b30c42160004301c1007c5308580000c07480100b821600007028c607c1c08580030cc2028100641e600003008190c43308580000c0742c23070216
  | 6, 2, 15 => 0x30b8230703308580010c07040571182160004e01c0a07c1c0c580000c070282308458600003008100b43308580000d4a041a90702160008001c2408c1c08580000c070280607c2160000310c650286408580000c0a040270702160000301c0a0193308580000ce9028060642160000301c0a0192f08580000c0a2d81c0cc2160000715c1c0c44608580000c0704005070046
  | 6, 3, 0 => 0x301c0a0401c6b980001dad040190700e60000310c07028640d580000c07029ac0702160000301c0a1906708580000c07040060b8216000031940a1901c00180000c07028e208c21600007028101581f08580000c0a070fe0cc216000030181914c3308580000c07029ab0701360000301c101588108580000c071446d0642160000301c0a041aa08580001c0a018b307c216
  | 6, 3, 1 => 0x301c100641c6cd80000db20402e0702160000301c0a6c41c08580000c070402e20c2160000301c0a5a41c08580001c0a041b007c2160000301c101904908580001c0a2f0230702160004e01c0a08c1c11980000c07028100bdaf600003028380703108580016c070402e1182160000301c510414408580000c100b81c0ec2160000301c106501c08580000c4302855064136
  | 6, 3, 2 => 0x301c02041160858001380a0401f0e01c60000301c100b9b808580001c0a2d81c1182160000310c070406202d80000c0700810438216000070281007c2116180000c070286d1902160000301c0a041b70718002e80a1c819070356000033a4100b81c08580000db6528100642160004e00c070280107180000c076d4102742160005b01c0a0401f08580000c07041b4064216
  | 6, 3, 3 => 0xa040170703303980016c0702810324216000030294a1901c0d580000c070283d06458600007264020401908580001c30318190700b60000301c020411b08580000c4301c0208c2160000301c106e81c08580001c020402d1182160000301c3d0b81c08580000c07144102cc216000070281007c1c01180000c070281011c2160000301c0a6741c0d580000c07041b90700b6
  | 6, 3, 4 => 0x1c0a0181f08540000c0a041c10cc2160000301c2e0b01c08580000c0702864071c060000301c020400508580000c07008106fc2160000301c102402e08580000c0a0401c6f80060000301c100b9bd08580000c0702806188216000070288407c1c08580000c07028106f021600007028106ec1c08580000c50028540642160008001c480400508580000c07028100641e6
  | 6, 3, 5 => 0x301c0a0199d08580000c43028101142160004401c0a0181908580000c430283d0640060000301c02041c408580001c0a0400c07021600003040191243308580001dc3040190700e60000301c0a0411707980000c070401c1302160000302819071c208580000c0a480100e021600007144100644608580000c07028b319c21600007028064984608580000c0a0703b0c4216
  | 6, 3, 6 => 0xc07028105b42160000301c0a7181c0d580030c0a0419e0702160000301ce87141c08580010c0a0401f0cc2160000302810018380858002000304027070216
  | 7, 0, 0 => 0xc070281036c960702180005b028100643311821700000138070281007c1c60000301ced040190702170000000c0a15419070136000070281007c1c35421700007028100640c070217000032b807028090702170000302810300190cc2170000301c0a3301c3541370000301c0a5a0100b4217000ef21c0a040190700e7000070405e070531182170000371c0a040190702170000000c07028640703560000301c0a0403a354217
  | 7, 0, 1 => 0x704064070531182170000373807028102742170000301d6e028100b42170000301c0a041cd0702170005b00c07040190b821700007028107301c1182170005b00c07028061782170004e00c070281072c1970005b00ccd028100640070000301c0a0401c7282170000301c0a0402c0702170000301c0a0bc1c0c421700007040bb0641c1182170000301c103ec1c14c21700003724100641c7202170000301ca704039070217
  | 7, 0, 2 => 0x301c0a041d40702170000301c101783f0702170000301c0274c100642170000301c0a0405e7482170004e00c070281908c1c7000037440a040090702170000301c0a040060b42170008000c0747c2d0702170000301c0204072064217000ef01c0a040390700e70000301c0a040197402170000301c0a73c1c0c42170000301c0a041620702170000301c940641c0c40b70000301c0a0402d0844170000301c0a0401c6f8217
  | 7, 0, 3 => 0x301c0a5041c084137000033a40a0641c0c42170000314007028060642170000301c0a040197582170000301c0a040c02cc2170000301c48028103542170005b00c07028061902170000301c0a040b30719b70000302810064830cc2170000301c0a0401975421700003028102cc1c0ec2170000301c100e81914c2170004e01c0a040bc0641c70000301c0a040191040070000301c0a0712f0c42170005b00c0702810438217
  | 7, 0, 4 => 0x704116070531182170000702839070311182170000301d6e028102582170000301cd1040190840b70000301c0a1a819070357001da00c07028100642170000301c0a4cc1c0c42170000a040df070331182170000301c107641c14c217000032b80a1c85e0702170000314007028100642170000301c0a04019085d87000070401907c1c14c2170000301c0a0401c75c2170005b01c0a040b31182170000301c0a040392d4217
  | 7, 0, 5 => 0x310c07028101b82170008001c240405e070217000032b80a1c8640702170000339807028230702170000301c0a04019085de700003028550641c0c421700003028100e01c4102170000000c0a0409a0e02160000301c0a0414807021700003028a30641c0c4217001dd01c0a040190702170005b00c070403914c2170000301c0a770190702170000702920040191182170000301c0a041db0702170000301ca63a01c354217
  | 7, 0, 6 => 0x5b00c0702810458217000036c80a040b30702170000301c480401914c2170000310c070281049c2170000301c101882e070217000dc01c0a36de307021700003788070281006421700003028107841c0cc2170000301c0a040b320c2170000301c0a041e00702170000301c0a07c1c0c42170004e00c07028840641c700003028100bc1c0cc2170004e00c07029340703170000377c0a040390702170000301c0a0401c524217
  | 7, 0, 7 => 0x30281c354310cc2170000310c07028100bc21701cc2028db3a0190702180000301c0a040c00b42170008001c2404064070217000072500a0401f0702170000301c0a0401c7a02170000301c0a041e70702170000301c0a7981907021700003028100712f0cc2170000301c0a0405e084587000070411b070531182170004e00c07028105041c70000301c0a041e50702170000301c0a0401979021700003250100641c0cc0b7
  | 7, 0, 8 => 0x301c0a041ed0702170000358c07008100642170000301cc2028060642170005b00c070281046c2170000301c0a041ab0702170000310c07250100640b70004e00c07028107b01c70000301c0a040394e02170000301c0a041eb0702170000301c0a064316e02170008000c07344100642170005b00c070281919c2170000301c0a041ea0b42170000321c0a0405e0702170000301c0a040197a42170005b01c0a0402d118217
  | 7, 0, 9 => 0x1f500c0a040390702170000301c0a041f40702170000310c07028104bc2170000301c0a041f30702170000301c0a040567c82170000a040390703311821700007028b307c1c0c421700007028107c41c118217000037c00702810064217000037bc070081006421700003028100e42b0840070005b00c07028103202170000301c2d070310840b70000301c100241c14c21700003028104cc1c0cc2170000301c0a040197b8217
  | 7, 0, 10 => 0xef00c070402e0702170005b01c9902810064217000037e407028100642170000310ce902810064217001f801c0a36c190702170000321c0a040640702170000301c0a0408a0702170000301c100e42e0702170000310c07028d50c42170000301c0a04017070bf70000301ced040190700b7000033340a04039070007000030286a0e41c0840070000301c0a7dc1c0c4217000037d807008100642170000301c94040b30700b7
  | 7, 0, 11 => 0x301c0a064b60702170000301c0a040197f02170000000c0a04038070216001fb00c0702810064217000030641c0c4530cc2170004301c0a04039118217000033a40a040b30702170005b00c07028104882170000301c0a041fa0702170015900c07028060642170000310c07028104cc217000030281007c1c0cc217000b100c07028cc0641c70004e00c0a0413407033700cc20294a040640702180000301c0a0402d20c217
  | 7, 0, 12 => 0x301c02040b30642170000380007028190c421700003028b30e0230702170000310c0a040550642170000301c02041ff0642170000301c02040e80642170000301c100b81c0c4217000037f807028100642170000310c0a28c100642170000301dfd0401c5242170000301c0a0409a2cc217001091380301c0a0413470004e00c9b01c0a0401970000301c0a6741c084137000dc00c07028230702170008016c0702810178217
  | 7, 0, 13 => 0x302810154b30702170000302810064336e02170004e00c07028101583970000310c070643114c2170000702810071041182170008000c070b41c0c421700003028a3040b30702170000301e050401907021700003028100e02e0702170000301c0a0405e0700470000301c0a042040702170000310c070281007c217000030281080c1c0cc2170000301c0a042025242170000301c0a042010702170004e00c4301c0a041347
  | 7, 0, 14 => 0x301c0a0401c81c2170000301c0a08c1c0cc2170000301cb30703114c2170000a040b307c1c0cc2170000301c0a0402f0700070000001c0204019118216000ab00c07144100642170000301c940402d0700b70000301cd10401914c2170000000c07040620700b6000030402d070330840b70000301c0a042060642170004e2ac0301c0a040197000ef01c0a210190700e7000ab00c0702810498217000032b80a1c922070217
  | 7, 0, 15 => 0x4301c0a040b307c21700007028100642b1182170000310c070402d0840b7000033a40a0402d070217000030294a1a819070217000070281007c1c084007000070401915c1c1182170004e00c07028106741c70000301c02040190840b70000310c070281033c2170000310c0a040d50cc217000030293f1901c0cc2170004e00c07028100719c70000301c0a04064070047000a001c0a0401f07021700cc2028100b41c084008
  | 7, 1, 0 => 0x301c0a0420d070217000ba01c0a0401c354217000ea01c0a0405e0702170005b00c0702a0c0642170004e00c07218100641c70000301c02040190b42170000301c0a08c1c1182170000310c070293f1902170000301e0b0641c828217000070286a0641c1182170000001c1007c2e0702160000301c0a040b36e02170000301c0a824640702170000301c0a0401908608700003028100e01c084137000030283d0641c0cc217
  | 7, 1, 1 => 0x8000c100b41c0cc2170000301c0a0dc1c0c42170000301c100641c8482170000301c0a0641c84421700003028101542d0702170004e00c4301c020401970000301c0a1901c8402170000301c0a0401983c2170000301c0a040b3070217000072f40a040b30702170000301c0a040190860e7000001380301c0a01819600003028a30402d0702170000000c07028064982160000301c0a018193542170005b00c07028104ac217
  | 7, 1, 2 => 0x301c0a0401c85c2170000301c0a040198582170000301c2d0703114c2170000301c0a0413c0702170000301c0a0421517821700007029680401911821700007028102f05e07021700c07028103a0190844180000301c0a851410702170000000c0714410064216000030281037c1c84c2170004e01c0a0405e070467000070281007d470702170000310c10064530cc2170000310c070283d0642170000301c190b823070217
  | 7, 1, 3 => 0x75b80a040191182170000301c0a08c640702170004e01c0a040640704670008000c4301c100b42170005b00c07028104d02170000301ca736c190702170000310c07028c6064217000038680a040190700070000301e19040190702170000301c0a042180702170000301c1005c3f0702170000301c0a040600702170004e00c07028103ec1c70008000c070081006421700003040b3070530cc2170000301c0a0f4b3070217
  | 7, 1, 4 => 0x301c0a2781c87c2170021e3080a040190702170000301c0a0401c8742170000301c0a0641c3f82170000301c0a318b30702170000301c0a0402d6e02170000702810018191182170000301c0a8701907021700007028100b81c1182170000358d4a0641c0c42170005b00c070281034c2170000301c0a31a0d0702170000301c0a0421519021700007028100644608441700007028b308c1c1182170000301c0a86c06064217
  | 7, 1, 5 => 0x326c07028108982170000301c0a2105e0702170000301c0a040190722570000301c108901c14c2170005b00c0702810014217000033a40a042230702170000301c10070e40840b70000301d92028100642170000301c0a888100642170000301c0a008103542170004e00c07028100e81970000358c100641c8842170000301c0a064640703570000301c0a278830c42170022000c07028230702170000310c07040b314c217
  | 7, 1, 6 => 0x4e16c0301c0a0403970005b00c070286d064217000030402d070530cc217000038b80a040190702170000301c0a0f42d070217000ea3bc07028100641c70000301c0a0401c0ec2170000301c48028108b4217000dc028db0641c0cc2170000302a2c040550642170000301c0a0422b0702170000301c100662a14c2170000301c0a042290702170004e01c0a0401907c1c70000301c100641c8a02170000301c0a0401989c217
  | 7, 1, 7 => 0xdc10c07028db0642170004e00c071200a0401970000301c0a04096070217000ef01c86040190700e70000301c020401914c2170000310c07028105182170000301c94028060642170000301c0a0f4190700070000310c078c8100642170000301c0a8c410064217000038c00a28c1006421700003028100bc380702170000301c0a0241c0841370000301e2f0b41c0c42170000301c0a210640702170000301c0a04081070217
  | 7, 1, 8 => 0x310c07040198e02170004e00c07298e80641c70000001c0a040170700e60023701c0a040190702170000301c0a0401c8d82170000301c0204019084bf70000702810300191182170000301c0a04235070217000dc01c0a36cb30702170000301c0a0641c8d02170008000c070401c3902170008001c24040050702170000310c070402d14c2170004e01c0a0411b07046700003028100641c8cc2170000301c0a3182d070217
  | 7, 1, 9 => 0x10900c07028108f02170000301c0a040190703570000301c0a0401c8ec2170000301c0a090230702170000301c0a042230702170005b00c070291f06421700007028300423a0702170000326c07028101782170004e00c07028100241c70000358c43528100642170000301c0a0402307021700003028720641c0843570000302810268190e0217000ef01c0a040fb0700e70000301c0a8e4190701370000301d3104019070217
  | 7, 1, 10 => 0x302a410641c630217000030281007c380702170000702810064831182170015901c0a1781c0c42170000301ca7042400702170000301c0a0423f0702170000301c0a040450702170000301c0a040190863e70000301e30028100642170000301c0a158190c42170000301c103005e14c217000070405e070530840e7000038bc100b41c0cc2170000301c0a0412b0700470000301c0a5601c0c4217000038f40a04019070217
  | 7, 1, 11 => 0x301ca70401c3542170024600c07028100642170000301c0a066450c42170000301e440286407021700007028100641c4e82170005b00c073b4100642170004e00c0a0641c0c43370000301c0a040930702170000301e2f00810064217000ab00c07028101782170000301c0a042432d42170000326c07028101902170000301c0a0408f07021700007028100e4590702170004e00c07028109081c7000030286a1c819070217
  | 7, 1, 12 => 0xef01c0a0401c3540e7000dc01c0a0401f0702170000301c0a04249070217000ab00c07028101902170000301c10070e414c2170000301c0a0f4930702170000301cc20402e0702170005b00c07028105102170000301c0a92010064217001091380301c0a0643170000301c02040190845870000301c0a0408a070bf70000301c0a040620724770000310c078bc100b4217000dc01c0a36c2d0702170000301c0a45c1c0c4217
  | 7, 1, 13 => 0x301c0a018190840070000a040b307c380702170000301c0a040b32402170000301c0a3441049821700c0a528101781c0840080000301c0a93c190702170008001c2447c190702170000302a4e0401907021700007028100bc1c1182170024d00c0702a4c0641c7000435440702810064217000c300c0a040380702170004e00c4301c0a0643170000301e4b028100642170000301c0a0424a070217000032800702806064217
  | 7, 1, 14 => 0x3028105601c0cc21700007028100712f1182170000301c02040db0642170015900c070402e0702170000301c100b41c94c2170000301c0a040d52d42170000301c860405e0702170000301c0a042520702170000302810064380702170000301c0a2781c0c42170000358d4a0402d07021700003028100641c9442170004e00c07028b30703170000301c0a0e02307021700007250100641c1180b70000301e500402e070217
  | 7, 1, 15 => 0x7028101880c0702170000301c0a040b3072597000e9028100641c1182170000301c104381c0840b7000070281007c1c0cc2170000301c0a01819084117000070281c354311182170000301e580400507021700159028101781c0cc2170000301c0a0401c95c2170000310c07008101782170000302a560403807021700c07028db0641c0843580000301c0a042550702170000000c07028061782160000301c0a04254070217
  | 7, 2, 0 => 0x301c0a0401c97c2170000310c07028105602170000301c0a5a0109782170000000c0702806190216000030281045c1c0cc2170000302a5d040190700070000301c0a1a8190ac2170000301c0a0401c9702170000326c07028103202170005b00c070281052421700007028104cc1c118217000ef01c100641c14c0e70000310c070281096c2170000301c0a0425a0702170005b00c07028105202170000301c0a04019084117
  | 7, 2, 1 => 0x32b807028640702170000301e2f0401c3902170000301c0a330230702170000301c0a0641c9842170000301c0a0e4830c42170000a28c100641c1182170000301d03040b30702170000301c0a3e01c0c42170015910c0702810178217000039800a040190702170010913803028100643370000358d4a040960702170000310c07008101902170000301c10070f414c2170000302864070336302170000301c10064620700b7
  | 7, 2, 2 => 0x301c0a042650702170004e00c0a040b30703370000301c0a330190703570000301c0a3f01c0c42170000301c0a0403a1782170000310c070281045c2170000000c07040570702160000301c0a042640702170004e00c070282d0703170000301c0a042630702170000301c0a04019988217000070281007c1c1182170000310c076d4100642170004e00c43028100643370000301c0a47c390702170000a040550641c118217
  | 7, 2, 3 => 0x301c0a018194982170000a0401c35433118217000c300c0714410064217001091380301c0a040b370000301c0a9a0190702170000301ced040390702170008000c070410e070217000032b807008100642170000301c0a0401999c2170000301c0a04138354217000070281007c5e070217000070401907c2e0702170000301c91040190702170000301c0a0401c9982170000301c0a3305e07013700003028102781c0cc217
  | 7, 2, 4 => 0x301c0a0401c9ac217000070426a0641c1182170000301c100b81c3542170000301c0a042690702170004e00c4301c0a040b3700c070281036c190844180000301c0a528230702170000301c910f4190702170005b00c07028102282170000301c0a0403a190217000033b52c040190702170000301c0a47c190700470000358007028100642170000000c0a08c1c0cc2160004e2e807028100641c70000301ca602823070217
  | 7, 2, 5 => 0x39c80a040380702170000301c0a042710702170000000c070281919c2160000016c03028100e02160000301c100641c9c00b70000301c0a0426f0702170000301c104582d070217000039b80a04038070217000030293f040380702170000301c0a0426d07021700003040552ec19070217000070281007c64070217000001380301c100b81c6000070402d070460840b70000301d0b040b30702170000301c0a0426c064217
  | 7, 2, 6 => 0x301c480281019021700003334100641c14c0070000301ca63a05e0702170000301c0a37c1c0c421700003028103f01c0cc217000100641c14c33118217000070283d0641c1182170000301c0a0b42c0702170005b00c07028105482170000301c0a0402f0727470000301c0a040560b42170000000c4301c0a08c2160000301c48028101782170000301c0a042730702170004301c0a040d511821700003028103e01c0cc217
  | 7, 2, 7 => 0x8001c100b41c1182170000301c0a0417b0702170004e00c4301c0a0402d70000301c0a1881c0c42170000301c0a0405625821700007028c60641c1182170000301c0a071750c42170005b00c0a018190cc2170000310c07028105982170000301c0a9dc1c6002170027600c07028100642170004e00c07028020401970008001c240641c0c4217001091380301c0a0402d70000301c0a041c40845870000301c0a040199d4217
  | 7, 2, 8 => 0xba01ca7040190702170000301c0a040199f42170000310c07028100641e70000301c0a9f01006421700007040b307053118217000039ec070283a0642170000301c0a041cc0702170000301c0a064310845870000301c0a9e81c0c421700007028100641c9e42170000301ca63a0640702170000301c0a0401c9e02170000301c102ec190702170000310c07028103f02170004301c10064531182170000301c0a37cb6070217
  | 7, 2, 9 => 0x702810064170700e700080090100641c0cc2170000000c0a0401c0ec2160000302864070310cc217000030281037c1c0cc2170000725030040190700b70004e01c0a0405e0700e700003028100e41c0867f70000301c0a040397b82170000301c0a9f8100642170005b00c07028062cc2170000000c07008101b8216000031940a1c8190702170000321c0a0641c0c4217000030285e070310cc2170000301c0a08c1c0840e7
  | 7, 2, 10 => 0x310c07028640c42170000301c0a0401ca0c217000032b80a1c8b30702170000000c0a0f4190700060004e00c0a0403807021700003028100e41c3d021700007a080a0401907021700003028101881c0cc217000072640a0401c3542170000302810071750cc2170000301cb30b81c0c42170000301c0a34410178217000072640a042810702170000301c0aa001c354217000032b8430287206421700007028240401f070217
  | 7, 2, 11 => 0x28a01c0a0405e0702170000301c0a018190cc2170000301c0a071800c421700003a2407028100642170000301c100641ca202170000301c0a04019a1c2170000a0c0a3040190702170000301c0a042860642170000310c07028105d42170000301c103201c14c2170000301c0a0641c0c40470000301c0a1901ca142170000301c0a042840702170000301c0a344101902170008010c07090100642170004e00c0702810070e47
  | 7, 2, 12 => 0x4e16c0301c0a040d57000ab00c07008100642170000301c0a1c8230702170000302810158390840070000301c104881c14c21700003028100e41c0cc2170000310c0a0405e0cc2170000301c0a0428e0642170000301c0a041f1070217000cd01c0a0401f0702170000301c0a040b30845870000301c0a0428d0702170004e00c0729c100641c7000032800a040560e42170000301c0a0428c0702170028b01c0a04019070217
  | 7, 2, 13 => 0x702810a4419070217000ba01c0a0405e0702170004e00c0702810064b570005b00c07028102582170000301c0a1c8190703570000001c0a07c1c0c42160004e00c0702810070f470000301c0a0403946821700007028100641ca4021700003280070402e0702170000301c0a018191182170010900c07028100e42170019f01c0a0401f0702170000000c0a040450702160000321c0a040b30702170000301c0a0401ca3c217
  | 7, 2, 14 => 0x7028bc0641c0c42170000302810071800cc2170004e00c0a040b30e01c700003a580a040b30702170004e01c0a0641c0c4467000030286a154190702170000301c0a040d70702170029500c070281006421700007a50100641c1182170000310c07040b30b82170000301c0a0429307035700003028100641c0cc0470000702830040190702170000301c0a018191782170000301c0a041b90702170029200c0702810064217
  | 7, 2, 15 => 0x301c0a0429d0702170000301c100b94707021700003a700a040380702170000310c07028100640470000301c0a0402d0845870000301c100641ca6c2170000301c0a0429a0702170004e00c0702810a641c70000301c0a0401c4102170005b00c070281008c2170000301c0a0423a07021700003028102d81c0cc2170000301c0a04019a602170000301ce80641c0869770005b00c070412614c21700007028cc0401f070217
  | 7, 3, 0 => 0x70294a0401f0702170000301c0a008101782170005b00c070281024c217000ab00c0702810510217000000281007c1c0cc216000072980a0401f0702170000301c104ac1c14c2170005b00c070281023c2170000301c0a040b3070047002a3028100641ca8821700007028db0641c086a170000321c0a0402d0702170000301c0aa80190702170000310c07028106002170000301c0a0429f0702170000301c0a0429e064217
  | 7, 3, 1 => 0x301c48028100142170000301c020403a0642170000301c1006453086a97000030281908c1c0cc2170004e028100641c0cc46700003aa00a040190702170000301c0a5041c0c4217002a700c07028100642170004e00c0702810065387000032b80a1c8190703570000358c07028230702170000301c0a042a60702170000301c0a042a50702170000301c100b41c0859b700003a9007028100642170000301c0a22864070137
  | 7, 3, 2 => 0x4e00c07028104381c70000301c0a042ad0702170000301c0a042ac0702170005b00c0a040190e02170000301c02040190841370005b00c070289e0c421700007028100712f0840e70000301c10070d314c2173080a040190702103800801c0a0405e070210380080000301c0a042ab070217000032d007008100642170000301c104d01c14c217000c33080a041170702170000310c070281062821700003aa80702864070217
  | 7, 3, 3 => 0x301c0a042b4064217002b313807028101781c70000302810ac81c0cc21700007028101907307021700007028102781c118217000030296f040190702170000301c0aac4190702170000301c0a3a0230702170000702ab0040190702170000301c100141c14c2170000301c10abc1c14c2170005b00c0a040390840070000301eae008100642170004301c0a040bc0642170000301c0a0402d0700470004e10c0702810064467
  | 7, 3, 4 => 0x2bb01c0a0641c0c4217002ba00c07028100642170000326c07028190c42170004e00c07040390705370000301c100641cae421700003028105041c0cc2170000001c0a08c1c118216002b81380301c0a0401970000301c0aadc1006421700003ad80a040c80702170005b00c07028105f4217000ba01c0a041220702170000301c0a3a0190703570000702830040190700b700003028100e41cad421700003028840641c0cc217
  | 7, 3, 5 => 0x301c0a210b30702170000310c07028105042170000301c0aaf8060642170000301c1063c19070217000ab00c07028190c42170019700c07028100641c700003028100241c08400700007028103e01c1182170000301ebd040b30702170000301c0a0408a0701370004e00c07028104581c70000310c07028840642170000301c0a08c1c0840b70000301c0a042bc0702170000301c0a20cd50c4217000070281007c1c0840e7
  | 7, 3, 6 => 0x3028100641c0ec2170000301c1920c3114c2170004e00c07028103201c700003028100e19e0702170004e00c070281046c1c70000301c0a6741c0c421700007028102f02d0702170000310c07028106602170000301c0a0719c0c42170000301ced0401c35421700007028100712f5242170000301c0a0b4230702170004e01c0a0402d0704670000301c02040191b8217002bf00c07028102cc1c70005b00c07028102ccbf7
  | 7, 3, 7 => 0xdc01c0a5a0db0642170004e01c99028100641c7000c316cc2028100642170008000c07028230702170000301c0a042c20702170000301c0a2cc1c2482170000326c0a040190cc2170000301ca70406407021700003028108e4190700070000301c0a041c50702170000301c0a0401cb042170005b01c0a018191182170000301d1f0641c14c2170000333407028060642170000301ec03a0190702170000000c0702801070216
  | 7, 3, 8 => 0x302810158390cc2170000302810b201c0cc21700003250a3040190700b70000310c07008190c42170004e00c07028104881c700007028105201f070217000ef01c0a040640700e70000301c0ab1c100642170008001c100641cb182170000301c0a0401cb142170000301c0a042c40702170000301c0a0405e2d42170004e00c0702810b0c1970000301c860641c0c42170000301c102ecf8070217000036940702810064217
  | 7, 3, 9 => 0x301c0a042cd0702170000301c0a040191040b700007028101c81f070217000036c80a040190702170000301c0a3ec1c0c42170000301c0a042cc0702170000302810b2c1c0cc2170005b00c070405e14c217000032b8070288a0702170000301c100b41c0380b70000301c0a042ca070217000ab00c0a040190cc2170000301c0a04019b24217000070285e0703111821700003040b30e02e0702170000301c0a2102d070217
  | 7, 3, 10 => 0xab00c07028102cc2170004e16c0301c0a04126700007028101881c1182170000301c0ab481c0c42170005b00c070406414c217002d100c07028060642170000301c0ab40100642170000301c0a042cf07021700003028106741c0cc2170000301c0a0401cb38217000070281037c1c1182170000301c02040191242170000301c0a3300606421700003028100719c0cc2170000326c07028102cc21700003028100e01c0c4217
  | 7, 3, 11 => 0x301c0a041cf0702170000301c0a042d60702170004e00c07028100e01c70000301c0a040a80702170000301c0a0405e4e02170000301ca602806064217002d501c9902810064217000070281907c1c0c42170000702810064460845870000301c0a041e10702170000301c0a0402f0702170000301c0a850640702170000302810064450702170000310c07028106702170004e00ed401c0a0401970000702810b4c1c118217
  | 7, 3, 12 => 0x5b00c070411614c2170000301c0a042da0702170000301c0a08c1c084bf7000000281007c380702160000000c07028102402160000301c0a0401c410bf70005b00c07028390c4217000030281006433b642170000301ed83a0190702170000301c0a0401c4bc2170005b00c070281065821700087028100641c1182170005b00c0a040df0cc2170000301c100714914c2170000302810b5c190702170000301c105201c14c217
  | 7, 3, 13 => 0x4e00c070281005c1c70000301c0a0401cb702170000301ca60641cb6c2170004301c0a0405e1182170000a04064070331182170000301c48028190c42170000301c0a041330702170000702886040190700e70000301c0a0409a06421700003028720641c000137000c300c07008100642170000301ca70412207021700003028103ec1c0cc217000033a40a040190702170000301c101782e0702170000310c0721810064217
  | 7, 3, 14 => 0x301c0a0401f0702170016301c0a0401f07021700003028100e8190cc217000032b80a480720642170004e00c0702810071f270000310c070409d14c21700003028a3040190702170000301c100e53814c21700007040b30b81c1182170000301c94318190700b7000070291b07031118217000033340a040640700070000000c07028062cc2160000301d0b0401c410217000c33080a040390702170000000c0a1c819070356
  | 7, 3, 15 => 0x301c0a04019b802170000000c070282c0702160000301c102ec390702170000310c07028cc064137002df00c070282307021700c07028101781c0843580000302810b781c0cc21700007028100641c1180470008000ce90402d0702170000301c0a041164e02170000301e2f028230702170000301ced5d0190702170000301c0a04019086dd70000a0401907c1c0cc2170004301c0a040641182170022000c070402e070217
  | 7, 4, 0 => 0x301c0a0411a3542170000000c07028060b42160010900c07028103542170005b00cd2028100642170000301c105481c14c21700007028103a01f0702170000301c10b90190700b70000301c860402d0702170000301c0a042e30702170000301c0a0403a2cc21700003028a331819070217002e201c0a36c190702170000301c0a018190840e70000302810b841c0cc2170000301c0a1783e0702170000301c0a018196e0217
  | 7, 4, 1 => 0x301c0a042e7070217000072640a0405e0702170000301c024fc100642170000301c48028102cc2170005b00c070281041021700003028100241c0cc2170000301c0a0f4190702170000301c0a36c190703570000301c0a066e60c421700003298e80641c0cc2170000301c0a36c230702170000301c0a2cc23070bf700003b940a0401c3d021700c07028db0b41c0841380000301c0a041f70702170000301c108101c14c217
  | 7, 4, 2 => 0x39ec0700810064217001e22e807028100642170000301c0a042860e42170000301c0a042e9064217000070281007c2d0702170000301ca63a0b30702170024d1380301c0a1901c70000301c0a3302d0701370004e00c070281920c3170000301c0aba0190702170004e00c070281078c1c70000301c100651a14c2170000310c07298e80642170000301c0a040f1064217000070281908c1c1182170010900c070401914c217
  | 7, 4, 3 => 0x301dfd040190702170000301c0a0401c1302170005b00c0702810064e770008000c070409607021700007028840641c1182170000301c0a042ed0702170008001c0a0401f0702170000310c0a064310cc2170004e00c073b4100641c70000301c0a018720642170000301c0a042273542170000301c100661614c21700003bb0100641cbac217000032b807028230702170000702810ba81c1182170005b00c070286a064217
  | 7, 4, 4 => 0x301c0abd01907021700c07028100241c0840e8002f301c0a0419d070217000033080a040380702170000301c100e02e07021700003334070402e07021700007028100641cbc80e70000301c0a064010702170004e16c0301c0a0405e70000301c0a042f107021700003028d1040190cc2170000301c0abc0190701370000301c48028100b421700003bbc0a040190702170000301c0a042ee07021700003028100e41c000137
  | 7, 4, 5 => 0x4e00c07028105201c7002fb01c0a36c190702170000301c0a0641cbe82170000301c0a040560bc2170000301c100b41c086f9700003028100641cbe02170000000c070b81c0c42160005b00c07028100b82170000702830040390702170000301c0a04019bdc2170000310c07028b30c42170000301c0a042f60702170000301c100b41c14c2170000301c0a042f5070217000070282404019070047000ba01c0a0641c0c4217
  | 7, 4, 6 => 0x302810548390702170000301c0a040061c0217000c326cc2028100642170000301c0a2281c0841370000301c0a0401c3543570000301c0a0429e0e42170000301c0a04019bf42170000301ccc0402e07021700003028106341c0cc2170004e00c07008100642170000301c0a0401cbf021700003334070281006458700003a580a0401c4102170004e00c070401c35453700c070281036c190845880000301c94041580700b7
  | 7, 4, 7 => 0x301c0a040192402170000301c0a040b342021700003028100bc390700070000301c1008c1c14c217000ab30cc2028100642170000301c100641cbf82170005b00c07028106982170000301c0a1a839070217000070281015839118217000ef01ced040190700e70000301c0a040390ac217000070281007c1c084bf70000301c108d41c14c21700003028720641c8402170000358c07028060642170000301c0a008190c4217
  | 7, 4, 8 => 0x301c0a0401cc08217000070285e070310840e70000301c1023c1c14c2170000000c4301c100b82160000301c0a0401cc042170000301c0a04300070217000070290a040b30702170000301c0a5a0100e42170000702810228730702170000301ca63a08f0702170000301c0a05c3e0702170004e00c07028102281c7000ba10c070281006421700007028106741c1182170000301c0a0401cbfc2170000a0401907c38070217
  | 7, 4, 9 => 0x301c0a043080702170000301c0a041580702170000301c0a08c1c4102170000301d03040190702170000310c0a0402d0cc2170030700c070402d070217000ef01c0a041480700e70000301c0ac199d0702170000301c0a042b40e42170000001c0a018191182160000301c0a0401cc14217000e90281036c190702170000301d6e028100e42170000301f04028100642170000301c0a040190730370000301c0a3005e0c4217
  | 7, 4, 10 => 0x301c0a018190b42170000301c100b81c0840e7000ba01c0a0402d0702170000301c0a041170702170005b00c07028100bc2170000301c0a0401cc282170000301c0a214100642170000301c0a3f0640702170000301c0a008102cc217000070281036c1f0702170000301c0a0407307021700007028102cc1f070bf70000301c0a0642c0702170000301c0a04019c242170000301c9e0703114c21700007028103ec1c118217
  | 7, 4, 11 => 0x5b00c07028d50c4217000032b8072ec190702170000301c0ac30190702170000301d0b040190702170005b00c07028104bc2170000302810154f80702170000301c10380190702170000301c0a47c640702170000301c910401c35421700087028100641c0840e70000a0405e070330840e70004e00c07028100651a700003c2c07028100642170000301c0a190830c42170000301c0a0414b0702170000301c0a042c34d0217
  | 7, 4, 12 => 0xc33080a0401c3542170000000c07028230702160000301c0a040a50702170000301c0a064312d42170000302810070e40cc2170000301ced040640702170005b00c07028104cc2170000301c0a040c00e42170000301c0ac44100642170000301c0a043100702170000301f0f040190702170000301c0a0409e0702170000301c0a0430e0702170004e00c07028102cc1c70000301c0a0430d0e42170000301c100b962070217
  | 7, 4, 13 => 0x301c0a043170702170000301c0a0b823070217001f500f16028100641c70005b00c070281007c217000ae01c0a0401f0702170000301c0a0431507021700003028b30e01c0c4217000071200a040191182170005b00c0a040550642170000301c102cc1c14cbf70000301c0a008100b42170000301c0ac501c0c42170000301c0a0401cc4c2170000301c0a042e945c21700003028103201c08400700003c480a0641c0c4217
  | 7, 4, 14 => 0x3028100e41c08659700007028100241c118217000c3308100641c14c217000ef028100641c0cc0e70000301c910431a0702170008001c1036c2d0702170000301c102282a070217000ba01c0a04019070357000803a424040190702170000301c0a0409d0845870000301c0a0429307021700003c6407028100642170000301c0a0405e085de70000329c100641c0cc2170000301c0a043180702170000301c0a040f8070217
  | 7, 4, 15 => 0x301c0a04019c782170000301c0a0431d07021700003028b8040380702170000301ca7040b30702170000301c0a065380c42170000301c0a08c1c0841370031c3080a04019070217000ef01c0a040194680e70000301c0a2d81c0cc2170005b01c0a040b307c21700007028100641cc6c2170005b00c070402d0840b70000301c0a0181914c2170000301dad040190702170000302810070f40cc2170000301c102ec1c354217
  | 7, 5, 0 => 0x4e00c070281008c1c70005b00c07028c60642170000000c100e02e070216000070c0100641c0840b70000301c0a4381c0c421700003c880a040190702170000301c0a0401c44c21700003c840a040190702170000301c190b81c0c42170000301c0a04019c802170005b00c10064530cc217000032800a040380702170000301c0ac7c19070217000ef01c0a040b30700e70000301c100b41c084047000037c00702810178217
  | 7, 5, 1 => 0x7028840641c0840e70004e00c070281023c1c70000301c0a0427a0702170000301c390703114c217000032800a0401c7c82170000301c0a042d30702170000301c0a1901c6002170000702b240641c1182170000301c0a043230702170000301c0a0401c5d4217000030281015439070217001091380301c0a0423c700003028101901407021700007028102f2c40702170008016c0301c100b42170000301c0a040df070217
  | 7, 5, 2 => 0x301c10ca01c14c217000070282d070311182170000310ccd028100640070007400c070402d0702170000301c0a0402d2d42170008001c30040190702170000301c0a0401cc9c2170004e00c0702a480401970005b00c0702b260642170000321c0a040190702170000301c0a0419e0702170000301c0a4581c0c42170000301c30040190700b70000301f25040190702170000301c10070e45d42170000301c0a040e207c217
  | 7, 5, 3 => 0x30292c040190702170000301c0a040190841e70000702810388b307c2170000301c0a040190872d70004e00ca0028100e41c70000301c0a46c1c0c4217000037bc070281006458700007028db0641ccb021700003a580a040190702170004e00c070289e0703170000301c0a0f5670702170000a040b30703311821700003cac0a040390702170000310c07040190b82170032a01c0a0405e0702170000301f2902810064217
  | 7, 5, 4 => 0xc07040810702160000310c07028104582170004e00c07028109901c70000301f2e040190702170000301c0a040b60702170004e00cae01c0a1901c70000301c0a0402d4e02170000310c070403914c2170000301c0a318390702170000000c07008103542160004301c0a040b3118217000072640a0641c0c42170000301c0a040644682170010900c07028101902170000310c070281043821700007028300401c354217
  | 7, 5, 5 => 0x3028104881c0cc2170000301c0a5a0103542170000301c0a0e01c0c42170000310c070281046c2170000301c0a043300702170000301c0a041cb064217000c300c07028230702170032f00c07028100642170004e16c0301c0a0643170004301c0a0402d11821700007028106741c0840e7000070411b15c1c1182170008000c070402d0700470000702802040191182170000301c100710414c21700003028103201c0cc217
  | 7, 5, 6 => 0x1c0a36c19070210381380000301c0a040d50844170000301c100673214c2170000301c0a958230702170000301c6a0641c14c2170004301c990281006421700c07528db3a019070218000dc01c0a36c390702170000301cbb0641c08413700007218100641c0840e70004e30cc2028100641c70000301c100642b14c2170000301c0a06423070217000070281007c2e0702170000301c0a040190733170004401c0a040190700e7
  | 7, 5, 7 => 0x3cd807028640702170000301c0a042b20702170005b00c0a041260cc217000070281007c1c0841370000301ebd040190702170000301c0a071f20c42170000301d680401914c2170033500c07028190c42170000358d4a040390702170015916c070281017821700007028103ec1c0840e70004e00c070405e0705370000301c0a043340702170000301c0a05c1c0c421700007028100641cccc2170000301c0a14410064217
  | 7, 5, 8 => 0x33a4103a01907021700003028104ac1c0cc2170000301c0a404b30702170000301c0a0401cce02170000301c0a042b40242170000301c100b81c14c2170000301c0a041410702170000310c07008101b821700003028102cc1c2b42170000301d6e0401914c2170004400c070402d0702170000702810070e411821700c07028db3a0390702180000301c0a0405e0703570004e00c07040bb0641c7000070281006737118217
  | 7, 5, 9 => 0x3cd80a0641ccf42170000301c0a0433c0702170000702810070f411821700003028104d01c0cc21700003028101783807021700003040190e02e0702170000000c0a2d81c0cc2160000310c07008102742170000301c0a041084102170000301c0a4fc230702170000301c0a0433b0702170000301c0a040c03542170000301c0a0433a0702170000301c0a0641c2482170000729c100641c1182170000301c0a0401cce4217
  | 7, 5, 10 => 0x301c910405e070217001091380301c0a0403970000301c0a0401c6702170000310c07028100142170000301c0a043400702170022000c0a040380702170000310c070281034c2170004e16c0301c0a0402d70000328c100641c0840b70000301c0a78c1c0c42170000000c0a040270702160000302810cfc1c0cc2170010900c07028104d021700003cf94a040190702170000301ced041480702170000301c0a0403a49c217
  | 7, 5, 11 => 0x301c0ad18390702170000301c0a04019d142170000301c0a043440702170000301c0a04019b642170000301c0a065d60c42170004e00c07028230702170004e00c0702810071047000030281920c310cc21700007028100641cd0f4270008000ca3040190702170004e01c0a0c0100641c73080a5281036c1907021800c073080a040190844180000310c070286d0642170000301c0a04341070217000072640a04093070217
  | 7, 5, 12 => 0x4e00c07028640701370000301c0a040b30719c70000301c102cc1c1302170000301c10064810702170000301c0a2cc830c42170000301c0a043480702170000301c101913814c217000070281036c190700470000310c070291f0642170000301c1c3543114c217000c33080a040640702170000301c0a0400c0702170005b00c07028101882170000301c0a0401cd1c217000038780a0403907021700003028a30401c354217
  | 7, 5, 13 => 0x301c0a0f41c3542170004e00c070281006441700003028105201c0cc2170004e00c07028b308c1c70000301c0a2281c0c4217000033340a0403807021700003d3007028100642170005b00c07040b30b82170000726491040190702170000301c0a0401cd2c2170000301c0a0401cd282170004e00c07029680401970000301ced040b30702170000301c0ac186407021700003040550641c14c2170000301c0a0401cd24217
  | 7, 5, 14 => 0x310c0a0409d0cc2170000301e050641c0c42170000301ced0402d0702170000310c07028105242170000301c0a04009070217000070281046c5e0702170000301c0a08ca50702170000301c0a041484682170000301e9c028230702170000000c0a0e01c0c42160005b00c0702810064047000c33080a040c80702170000301c0a480101782170000301f4e0402d0702170000301c100641cd36f970000301c0a04006498217
  | 7, 5, 15 => 0x32b94a3a01907021700003028105481c0cc217000dc01c0a36c1c3542170000301c0a0401cd482170000301c0a043510702170004e00c0702810300197000070281007d760702170000301cc60641c14c2170000310c07028107102170000016c070281007c2160000301c0a3f023070217000070293f0401f0702170000301c0a040390845870000301c0a0435007021700007028102f0f80702170000301f4f04019070217
  | 7, 6, 0 => 0x301c0a040194202170000301c0a1a9c60702170000301c0ad5c100642170000310c07029880642170000301c0a043560702170000301ce80641cd542170010900c0a040190cc2170005b00c07028840642170000301f54040190702170000000c0700810178216000ab00c070281045c2170000302810064270702170000301c0ac90190702170000301c0a043530702170000301c0a04019124217000070281007c1c324217
  | 7, 6, 1 => 0x4e00c070641c0c4537000ab00c07028100641e70000301c0a04019d682170000301c0a040061782170000301cb30b82307021700007028102f0390702170004e01c0a040390704670000301c0a2581c0c42170008001c103fc190702170000301c0a040b3468217000070290a040190702170000301c0a04019d642170000301c0a040640ac2170010900c07028102cc2170000301c0a04019d6021700003b880702864070217
  | 7, 6, 2 => 0x15901c101781c14c2170000301c101581914c2170000301c0a0401cd782170000301c0a040190735d70000301c0a0435c0702170004e00c070293f1901c7000c2028100641c0875b7001091380301c0a040d570005b00c07028106742170000301c0a041266e0217000070281920c311182170000301c0a042062582170004e00c0a0401c3543370000301c0a0641c0c43570000301c0a0429e3202170000310c6502810064217
  | 7, 6, 3 => 0x321c86040190702170005b00c07028063542170000301ca7040190702170005b01c0a0401907c2170000301c0a043610702170000301c0a0401c390217000030281023c1c0cc2170000301c0a04019cdc2170005b00c07028103ec2170000301c0a04019d802170000301c0a330f80701370005b01c0a0405e1182170000301c0a0435f0702170000000c07028100641e6000073b4100641c1182170000301c0a04056024217
  | 7, 6, 4 => 0xc070402d070210000b800003028101546407021700003028102cc1c0ccbf70000301c0a04019d882170000301c02040191782170000310c0a04039084007000032b80a1c81c354217000033a40a0405e0702170000301c86040390702170005b01c0a0411b1182170004e00c070402d0705370000301c0a040c03202170004e37007028db0641c70000301c940405e0700b70000301c0a08c1c3f82170000301c910641c0c4217
  | 7, 6, 5 => 0x5b00c070282d0c42170004e00c070281045c1c70000000c070401c130216000ab2d007028100642170000301c0a04019d982170000301c10d941c14c2170004e00c07028105601c7000070281005c1c0840e7000c33080a040b3070217000070281007c1c0c42170000301c100645308458700007028100651a1182170036400c07028104d01c70000301f63040192d42170000301c0a041a30702170000301c0a0401c671047
  | 7, 6, 6 => 0x36a00c07028100641c70000333407008100642170000301c0a043690702170000301c0a042c3064217000030281005c45070217000032b807029410702170000301c0a040c80702170000301c0a210fb0702170000001c0a0400c0702160000304116070530cc2170000301cd152810064217000c3028100641cda0217000c300c07028100641e700003028100641cd9c2170004e00c0702810b0d3470000301c0a31864070217
  | 7, 6, 7 => 0x301c0a043710702170000301c0a041340702170000301c0a043700702170004e00c07028100717570000326c07028103542170000301c0a040010702170004e00cae028720641c70000301c0a0436f0702170000301ca63a1410702170000301c0a0436e0702170000301c10db41c14c2170000301c0a0401cdb0217000070281008c1c1182170000301c0a0401cdac2170000000c07008190c42160000301c0a04122070217
  | 7, 6, 8 => 0xc073080a041410702180000301c0a040b34d01c70000000c070b823070216000c2028100641cdd02170000301c0a5a0102cc2170000301c0a043730702170000301c0a0401c673727000ab00c0702810354217
  | 8, 0, 0 => 0x32b807028100b41c08600000c9b01cc2028100642180000301c0a4fc101901c08600020007028100641c1182180000301c0a04019072b50860000005b00c07028101782170000301c0a040193201c08600000c070293f0405e0702180000301c94028100e41c08600000c070281046c190702180000000c073b4100641c085c0016c0301c0a040190840080000301c0a040190734308600001c0a040190b41c1182180005b00ca001c0a0401908600000c07040190703114c218
  | 8, 0, 1 => 0x7028100641c14c4608600000c0702b780401907021800003028cc040550641c08600000c07028100641cddc2180005b00c07028100652608600000c0702830040190702180000301c0a040190737608600000c07dd40a0401c3542180000301c0a040c60641c086000ca80301c0a040390702180000000c070281007149085c000000301c10070d514c2170000000c07028105201c085c0000c07028100f4190702180000016c0301c0a04064085c0000c070281006522070218
  | 8, 0, 2 => 0x4e00c07028101901c08600000c07028102cc1c4102180000000003028100e01c085800370070281036c190702180000301c0a0401905c1c0860000000301c0a0408a0702170004e00c07028101781c08600000c07de80a0401907021800003334070283d0641c08600001c0a0401907046084bf8000032b807028100641c0d600000c07028100e41c0840080000000c4301c0a0409d085c0000c0a0401907033de42180000328007028100e41c08600000c070281006438070218
  | 8, 0, 3 => 0x4240301c0a04019085c0000c073080a0401c3542180000301c0a0641c0c42104e00000f7d01c0a040190702180000301c0a0401c670d508600000c0702b7c040190702180036400c07028100641c08600000c0702810064050702180008001c0a090100641c08600000c07028100641cdec2180000374407028101901c08600001e2f028100641c1182180000301c0a04019070d30860002ac0310c07028100642180000301c0a040194d01c08600000c07028100641c7c8218
  | 8, 0, 4 => 0x301c0a0401907021d6e00000c0702810065e30702180005b00c07028100643308600000c07028102cc2e0702180000301cc2040190705308600000c0702810df8190702180004e00c07028100641c0c600000c07028100641c0859b80015900c0702810070d508600000c07028100641ccb0218000dc16c0301c0a0401908600001c0a040db0641c1182180004e3bc0301c0a0401907200030c073080a040190702180000000c07028100651a085c001380301c0a040190e41c8
  | 8, 0, 5 => 0x1380301c0a0401c355c0016c0301c0a040191782180000301c0a040df0703308600000c07028102cc1c0841380000301c0a0437f0641c08600000c079600a040190702180005b00c0702810064460860002b807028100641c1182180000310c07028100642104e00000c0a904100641c0cc2180000310cb401c0a0401908600000cae0294a040190702180000301c0a82c100641c0860005640301c100641c14c2180000310c07028100e81908600000c0a0401907033084138
  | 8, 0, 6 => 0xc070281008c1c085c0000c07028100641c5242180024d00c07028100641c0860000004e00c07040190705370000301c100641c3545308600000c07028100b41c0841380000301c0a041480641c08600301c0a04019070210381390000301c0ae08100641c08600000c07028100641ce04218000dc00c07028100e41c08600016c0301c0a040191902180000000c07028102581c085c00e000301c0a0641c0c42180000301c94040190702102e00000c07028100641cd54218
  | 8, 0, 7 => 0x5b00c07028100642110600000c072500a0401c3542180000301c0a040390704608600030c0301c0a0641c0c42180000000c070281024c1c085c0000d6301c0a041330702180000301c0a040190734d0860000000301c0a0408f07021700003b940702810070d508600000c0702810e10190702180008000c07250100641c0860000000301c0a040190703570004e00c07028104d01c08600000c07028100e41c0cc2180000301c0a040190700004e000e0c0301c0a04019070218
  | 8, 0, 8 => 0x301c9404019070530860003bc0301c0a040640702180000301c0ae1c100641c08600000c07028101781c0c42180000000c0a0403907021001c0000c07028100e4640702180005b00c070282404019086000000032800a040390702170000000c0a040190e01c085c000000301c0a2781c0c4217000ef00c07028101781c08600016c0301c0a040060642180000301c0a0405e0e41c08600000f8601c0a040190702180000301c0a040192281c08600013803e1407028100641c8
  | 8, 0, 9 => 0xc07244100641c085c0000c0702968040db0642180005b00ccd01c0a0401908600030c0310c07028100642180004e00c073080a0401907200000c07028100e41c0867480000301f8b028100641c086000000032b807028640702170000301c0a0401907021e2a0007d44e00c07028100641c80000301c0a040640703108600000c07028102cc1f0702180038900c07028100641c08600030c03028100641c0cc21800003e2007028100641c08600000eec028100641c0cc218
  | 8, 0, 10 => 0xc07040194e053085c0000ca001c100641c14c2180005b00c07028cc04019086000000c33080a040190702170038c00c07028100641c08600000c0702a56040b30702180008000ce9028100641c08600000c07028100e4c80702180000016c0301c0a06431085c001395900c07028100641c80000301c0a0401c3542100200000c070293f0641c0c4218002b300c07028100641c0860000000301c0a040b3070bf70000301c0a330103e01c08600030c0301c0a040b3070218
  | 8, 0, 11 => 0x310c070293f040190860001380301c0a04019070d58000070281036c190702103a0001380301c0a0424c0641c80000000c070406407053085c0016c0301c0a528100642180000000c07040bb0641c085c003700301c0a36c190702180000016c030281006433085c0016c0301ca6028100642180000000c070405e07053085c0030c0301c0a0402d070218002d116c0301c0a0401908600000c0704019070530840080000301c0a850100b41c08600000c070282404039070218
  | 8, 0, 12 => 0x3e3c07028100641c08600000c07028100641c0865980000301c0a0401908c1c08600000e7b10c07028100642180000000c070292004019085c0000c07e380a040190702180004e00c070281907031086000000030281037c1c0cc217000039c807028102cc1c0860000005b00c07028102cc2170000301c0a040190721008600000c070293f040b30702180000301c0a040192581c08600000c07028100641ce342180000301c0a040645041c08600001c0a0401907046084138
  | 8, 0, 13 => 0x4e00c072500a0401907200000c0702810210190702180000301c0a0401907021be600013803028100641c0cc2180000016c0301c0a0402d085c0000c0702810e44190702180000301c0a0401924c1c08600000c07028100648f0702180000301c0a4fc100b41c08600000c072980a3a0190702180005b00c07028100642103a00016c0301c0a040196e02180000301c0a040190739008600000c07028cc040390702180000301c0a04039071f208600000c07028100641c614218
  | 8, 0, 14 => 0x301c0a28c100641c08600000ca002810064390702180000301c0a278190703108600000c07028101919d0702180004e00c4301c0a04019086000e4c0301c0a040190702180000301c0a0401c354f408600000c07028103fc19070218001091380301c0a0401908600000c07e480a040190702180000301c0a528100e41c08600000c073a40a040190702180000301cc2028101781c08600000003028100e41c0cc2170000301c0a0405e6741c08600000c072980a04039070218
  | 8, 0, 15 => 0xdc00c07040190705308600000cae01c0a064640702180000301c0ae58100641c08600016c0301c0a040720642180000301c0a0401c354330860000000000c07008100642160015900c07028101901c0860000000301c0a0401c4102170000301e1a028100641c08600000c07028100641c08795800003028100643907021002000e500301c0a040190702180004e00c07028102cc1c086000000070283004019070217000dc00c0702810070d508600000c073080a04064070218
  | 8, 1, 0 => 0x301f98028100641c0860000000301c0a5a010064217000001380301c0a0405e071c0000c07028101781c3542180000301c100641c14c330860001380301c0a040190700080000301c0a041580702102e00000c073080a040c80702180000000c07028640702104dc0000c07028100641cdd02180000301c0a040b30641c2fe00000c07028190703187c2180000301c0a040390702103a00000c079100a0401907021800007028cc040bc0641c08600000c0702810e5c19070218
  | 8, 1, 1 => 0x301c0ac18101781c086000e680301c0a040190702180000301c0a040640241c08600000c07040191901c14c2180000301c0a040720e41c086000e640301c0a040190702180000301c24040190702102e00016c0358c07028100642180000301c100645e0705308600000c0a04019070336302180000000c070281001819085c000000301c0a040190844170000000c07028b308c1c085c000004e00c07028101901c70000301c100641c14c4608600000c07028101901c354218
  | 8, 1, 2 => 0x301c0a040190702101200000c071200a090100642180000000c070281006483085c0000c0702a5d040190702180000301c0a09010070d508600000c072500a040640702180000016c070281006446085c003bc0301c0a0641c0c42180000000c070281030019085c0001c0a4fc100641c1182180008000c07090100641c08600000c0a040df0641c0cc2180000301c0ae6c100641c08600016c0301c0a040b30642180000301c0a330100641c04e00016c0301c0a040e8064218
  | 8, 1, 3 => 0x33080a040190702100200000c07028a7040190702180000301d4a040190702102e0000000301c94040190700b7000033340702810070d508600000ca001c0a0405e0702180000000c07028100bc1c085c002005b00c07028100642180000301c2404019070530860003bc03028100641c0cc2180000302810064390703308600000c07528103a0190702180000358c07028100e41c08600016c0301c0a040190b42180000301f9d028100641c08600000c07028101901c0879c8
  | 8, 1, 4 => 0x301c0a040190728508600000007028100e41c1182170000301c0a04064070210020000000301c0a041330702170000310c07028100643108600000c07028100641c4102180000301c0a040190737908600000c070401907053ddc2180000301c0a040620b41c086000000033a40a04019070217000ef00c07028102cc1c08600000ca001c0a040640702180000301c0a040b30e41c08600000c07028103a0390702180000000c07028100712f085c00138dc00c07028100641c8
  | 8, 1, 5 => 0x5b00c0702810064212fe00000c072980a0401c354218000ef00c07028100b41c08600000c07028191901c0841380000301c0a040390b41c086000e780301c0a04019070218000ea00c07028100641c0860000000301c190703114c2170008000c07528100641c0860000000301c0a0401f070217000001380301c0a04134071c0000c07028100e41c0840b80000000c0a28c100641c085c001380301c0a040190703380000301c0a040b3070310860001d00301c0a04019070218
  | 8, 1, 6 => 0xc070283d0641c085c0000c07298100641c14c2180000372407028100641c08600000c07028b3064230702180004e00c0702810064640720000000310c07028103542170000000c070293f1901c085c002000301c0a040390702180000301c0a0402d0703108600000007028102cc1f0702170000301c0a824100e41c08600000c07330100641c14c2180000000c0702810065b8085c0000c070294a0401c354218002bf00c07028100641c0860000000302810070d50cc217
  | 8, 1, 7 => 0x4400c07028100641c086000000dc01c0a36c190702170000301c100641c14c2103a00000c0782c100641c14c2180000301c0ae80100641c08600000c07028100e41c084bf80000301c0a904100641c08600000c07028103a1410702180005b00c070281036c1908600000c0a0401907033bac2180000301c0a0641c0c421e7e0000000301c102cc1c14c21700003cd807028190703108600001c0a04019070460874280000301d4a04019070530860000000304019070530cc217
  | 8, 1, 8 => 0x301c101c8190705308600000c07028100641c0877280000301cc2028102cc1c08600000c070281036c390702180015900c0a040190703308600000c4301cc2028100642180000301c0a040640703308600000c0721c0a04019070218000033080a040190703308600016c032b80702810064218000dc00c07028101901c08600000c07e880a040190702180000301c0a043a10641c0860001380301c0a090100641c80000000c070402d07053085c00bcc0301c0a04064070218
  | 8, 1, 9 => 0x3028100641c35433086000d904e00c07028100641c8000032b807028100e41c0860000000301c0a0415807021700007028100641c0c4460860001380301c0a040194d01c80000301c0a040190736808600000cae01c0a3a019070218000ef01c0a040190704608600000c07040190734d14c2180015900c07028102cc1c08600001c0a040190e41c1182180000301c103a0190702102e00000c07028100641c087a380000301c0a040720241c08600000c07028101901c118218
  | 8, 1, 10 => 0xc07028102781c085c000004e00c07028102cc1c70000301c0a040b3070d508600000c07028103a01c3542180000301c0a958100641c08600000d6301c100641c14c218000001380310c0702810065c0000c4301c0a040193542180000301c0a4fc191901c086000001091380301c0a04019700007028102cc1907c1c0860000000301c0a041170702170004e00c070294a0401907200000c07bb00a040190702180000013803028100641c0cdc001380301ca6028100641c8
  | 8, 1, 11 => 0x301ced028100641c08600000c072500a040b30702180000333407028101781c08600000e7201c0a040190702180008000c0702810070d50860000005b00c07028060642170000001c100641c14c46085c0000c070282404064070218000032500a04019070330860000000301c0a040f80702170000301c102cc190705308600000c07040e80641c14c2180000301c0a0401c3542102e00000c0a040190703384c218000000000301c0a08c1c08580301c0a090100641c084009
  | 8, 1, 12 => 0x3028100641c0cc2100200000c070281036d9d0702180000301c94028100b41c08600016c0301c0a04019084138000032800a04019070330860000000301c0a0401c5d42170008000c0704019070530860000000301c0a040df0702170000301c0a04152070210020009344e00c07028100641c80000301c0a040171781c086000000032b80a1c8190702170000000c070285e07031085c00a280301c0a040190702180000301c100642d0705308600000c07028100641ce90218
  | 8, 1, 13 => 0x3e9807028100641c086000334072640a040190702180000301c0a528101901c0860000000310c07028101782170000301c0a040b30702100200000003028101901c0cc2170000301ca6028101901c08600000c0702810070d5084bf8000033080a528100641c08600000ca010c07028100642180000000c87028100641c085c0000c07028101901c34c21800c073080a040e80641c08640000c0702ba5040190702180000301c0a0405e0141c08600000c0702810070d514c218
  | 8, 1, 14 => 0x3a916c0301c0a0401908600000c07028100641c087428000ef01c0a040190702103a00000c0702810278190702180004e00c07028102cc190720001380301c0a040e80641c8003a800c07028100641c08600000c07028100e41c084138003a700c07028100641c08600000c07028100b41c0840080000301c0a0401945c1c08600301c0a0401907021038009000c300c070281045c1c08600000c0702810560190702180000301e2f02810070d508600000c070401907053084bf8
  | 8, 1, 15 => 0x301c0a0645e0703108600000cae01c100641c14c2180000301c0a040721901c08600000c07eac0a040190702180004e2000301c0a0401907200037003028100641c0cc2180000000c07028105041c085c0000c0702810064830c42180000301c0a0401907021a5e00000c07028100641c630218003aa00c07028100641c0860003bc0301c0a040190700e80000301c0a040193e01c0860001380301c0a040190700b80000301c1036c19070530860000000301c0a06423070217
  | 8, 2, 0 => 0x310c07028100645e086000eb003028100641c0cc2180000000c07028100719c085c0030c0301c0a04039070218000dc00c07028100b41c08600016c0301c0a4fc100642180004e00c07028100641c2fe000000ab00c07028100642170000000c070281015839085c0000c07028102cc1c0cc21800003028100641c0cc4608600000c07028100641c5d42180000000c9b01c0a04019085c0000c0702a7704019070218000dc00c07028102cc1c08600001c94028100641c118218
  | 8, 2, 1 => 0x301c0a090102cc1c0860000000301ca63a0190702170000302824040190703308600000faf01c0a040190702180000333407028190703108600000c070293f040390702180000301c0a0402d1901c0860000000301c0a0403a0642170000001c0a0406407046085c0000c07028102cc640702180000301c0a040e81901c0860001380301e2f028100641c800007028100641c1182100200000eb601c0a040190702180000301c0a0401907021eba000eb45b00c0702810064218
  | 8, 2, 2 => 0x32b80729c100641c08600037007028100641c1182180000377c07028100641c08600000c07028101901c084bf80000301c100641c14c2104e0000000310c07028190c421700003e1407028100641c08600000c0704019070537202180000301c0a04019072eb08600000c43334070281006421800003028101c8190702100200000c07028101781c14c2180000301c0a040195041c08600000c07028100641cec02180000000c07028100241c085c0000c073b4100641c0840e8
  | 8, 2, 3 => 0x3028100641cec83308600000c070281036c640702180008000c07028104ac1c08600000c0702810070d5087728003b100c07028100641c08600000c070294a040b30702180000000c0a040b307033085c0000c072980a040b30702180000301c0a040190719c08600000c07028100642b0840080000301c0a040560643908600000ca6028100641c0cc2180000301c0a040190702191e0002acc300c07028100642180000310c07028cc0401908600000c07028104581c14c218
  | 8, 2, 4 => 0x301c94028c60641c08600000c070401907053828218000003bc07028100641c039c0000c07028100641cb6c2180000000c0729c100641c085c0000ccd01c91040190702180000000c0702810070e4085c0000c072980a0408f07021800003028101c8190703308600016c0301c0a040190c4218000032b807028101901c08600030c0301c0a0401c3542180000301fb4028100641c08600000ccd01c0a040930702180000702810064640704608600000fb301c0a04019070218
  | 8, 2, 5 => 0xc07028104881c085c000000301c0a040c80702170008000c07028102cc1c08600000c07028101901c08413800003a8c07028100641c086000138c300c07028100641c80000301c0a040e82cc1c0860001380301c0a0401c3542180000301c0a0401907021eda00001c0a528100641c11821800000028100641c0cc46085c0000c0702810b90190702180000301c0a0401907021ed600000c0a040b30641c0cc21800003028103a0190703308600000c074fc100641c14c218
  | 8, 2, 6 => 0xc070294a040db0641c0864000000301c0a041340702170000301c0a0401c3557508600000c07028102cc1c084bf8
  | 9, 0, 0 => 0xc07028100642d07021800c07028100641c0840b800c07028102cc1907021800c07028103a01907021800d6301c0a040190702180000301c0a0402d07021700c07028100641c0840e80000301c0a040b30702170000310c070281006421700c070294a0401907021800003028100641c0cc21700c072980a0401907021800c07028cc040190702180000301c0a0641c0c421700ccd01c0a0401907021800c070282404019070218
  | 9, 0, 1 => 0xc07028100641c0cc2180004e00c07028100641c700c07028100641c3542185640301c0a0401907021800c073080a040190702180000301c0a0401c35421700c0702810064390702180000301c0a040390702171380301c0a0401907021830c0301c0a0401907021800c078bc0a0401907021800c07028100641c084bf800c07028100641c14c2182000301c0a04019070218
  | 10, 0, 0 => 0x301c0a04019070217
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 44
  | 5 => 54
  | 6 => 74
  | 7 => 84
  | 8 => 94
  | 9 => 84
  | 10 => 74
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 128 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 10 0) :: stateWires n (ids >>> 10)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffff00003ffffc00ffc0000cc00000dbc0fc3ffc83f0000000000003c003c0000ffff0000fff000000000000ffff000000003fffffff000cc00000003603ff00320fff0000ff00fc0fc00f0000f000000ffff000000000000000
  | 0, 1 => 0xcc000000036003c00300000ffff00000000000000000000000cc00000db00c83eac83ffff0000000003c003c0000ff000000fff000000000000ff000000fff03ff003f0fff0000f0000000000f0000f000000ffff000d80000000000
  | 0, 2 => 0xffffffffffffc3cf33cc0000000fc00000d800f0000f000000c0000000000f0000c000000ffff0000000f0000f000000ff00fc0fc00000000000000ffff0000000f0000c000000cc00000d800000000000000ff00fc0ffc0fc3fffc3
  | 0, 3 => 0xffff0000000003cf33cc000ffffffff036d800000000000000cc00000dbc0fc000c80cccccccc036db32cab2acabffff00ff03f03ff0ffff0ffffff000000003ff00320000f0f0f0f0e38e03cf33ccf32cc000000036000000000000
  | 0, 4 => 0xffff000003c00000f30ffff33fffff27ff0fc333fd0000f0f0000003cf3000f30ff00000000003ff003f00000000ff00fc0fc00f03ccf02ff00000003603ff003e0fffffffffffffffc0000000000ffffffffffffc00f03ccc02
  | 0, 5 => 0xffffffffffffc3cf3000f30ff000000fff003c003c0f32f0000000e38003c003c0f320000ff00fc0fc00003c0f02ccccffff036db32cab2acabff000000fff0000003c0f02c0000000036003c00300fffcc000000036033e00320fbb
  | 0, 6 => 0xf0ff000003ff3c00f3c0000c000000d800f03ffc030000fffffc0fc0000000000ff000000fff0000003c0000ffff0000ffffc00003ff003cc000000036003c00300f32ffff00ff03f003f03c0003cffff000000003ff003f0000
  | 0, 7 => 0xff000000fff003c003c00000000ff00fc0fc00f03cc0000000ff00fc0ffc0fc000fc00000cc00000d800003c0c02ffff0000fffffc30cfff0cf0000ff00000dbc0fc32afc30000f0f0000003cf3000f300000ffff000003cf3000f30
  | 0, 8 => 0xcc00000d800f03ccc020000ffffffffc0000000fff0000ffff000003cf3000000ffff0000fff03fffffff000ccccffff036dbfffff2afff0000ffff000003cf3000c20ffffcccc036d80000000000ffff0000fffffffffffffff
  | 0, 9 => 0xff00e00f800f03ccf020000000000003ffffffffff0000cc00000db00f83eec8300ffffff000ffc3ffc3f0cdff000000fff003c003c0c22f3ff0000000003cfffdf00033fffffffc9fc00ffcdf000ffcccccc036dbffcabfacab
  | 0, 10 => 0xf0000000fff003c003c0fffccccfcfc036db3efbb2afbb0000ffff00003c0fc000fc00000cc0000003c0fc000c8000ffffff000fc00ffc0f0000000ff00000dbc0fc3eefc3ff00000003603ff003f0fff0000ffff000dbffffffffff
  | 0, 11 => 0xffff000003603ff00320ffff0f00000000003cf33cc000ffffcccc036d83cf3000c20ff00000003603ff003f0000ffffcccc036dbfffffffcabffff0000036000000000000ffff0000000003cf3000000ccccffff036d80000000000
  | 0, 12 => 0xffff33fffff243f03c0037cfffffcfc036d83cf3000f300000fffffc0ffffffc00ffc0000f000e00e000f03ccf020000f000fc0e000f03ccf02ffffffffffffc3c003c0f3200000000000003c00000f300000ff000000000f0000f00
  | 0, 13 => 0xffff000000000000f00c0000000030003c00300f320000ff00000dbc0fc3fffc3ffffcccc036d83c003c0c2233fffffffc9fcc1ffcdf0440000fffffc0ffc0fc3fffc3cc000000036003c00000f30ffff0000fff003c003c0000
  | 0, 14 => 0xffff000003603fffffff0000000ffff0000000f0000000ffff0000fffffff0ffff0ff00ffffff000ffffffffffffffff00000000000f03cc0000000ff0000003c0fc000fc00000ffff000dbffffc00ffc0000c000000c000f03ccc02
  | 0, 15 => 0xff000000fff003c000000000000cc00000db00f832ac83ccccffff036db32fab2afabffff000003603ffffffffffff000000fff0000003c0c020000ff00000d800f03ccf0200000000fc00000003c0f020000cc00000dbc0c83fac83
  | 1, 0 => 0xffff00003ffffc00000ff000000fff03ff003f0000ffffcccc036dbff003f0cab0000ff00fc0ffc0fc3ff000ffffccff03fdb3fcbf2acbfffffffffffffc3c00000f30ff000000fff003c00000f30ffff0000fff03ffffffffff
  | 1, 1 => 0xf000f000e38e03cf03ccf320000ff00fc0fc00f03fffc3f00f0f0fe381c3c0cfc3f320000ff00fc0ffc0fc3ccfc20000ffff00003fff3000ffcffffffffffffc00f03ccf02ffff0c0c036dbc30cfff08b00003333fc927c30cc333dd
  | 1, 2 => 0x3cf33cc00000000000000003c00000f3000fffffffc9fc00ffc0f000fffffffffffffff003f0ffff0f0f0f0e38e03cf3000f30ffff00ff03f003c03000030ff000000fff03ff00000ffcffffcccc036d83cf33ccc22
  | 1, 3 => 0x3fff3000ffcfffff0ffe3fe03ff3fccf3ec0c0f0f0030c03cf3308f320000ff00fc0fc00f03ccfc3cccccccc036dbfffff2acabccccffff036db3efbb2afbbffff000000003ffffc00000ffff000003f03ffffffffff
  | 1, 4 => 0xfc003ff003f0fffff00ff00ffffffffc3fffff00000000fc00000003c0f02fffff3fffffe43ff3fccf7e0000ffff00003ff00000ffc0000ff00000d800f0308f020f0ff0f0e38e3c30cc33f32f0f0ffffe38e3fffffccffe
  | 1, 5 => 0xff00000003603ff00000ffc0000fffffc0ffffffffffffffff0000ffffc00003cc002ffff000000003fffffff0cdffffffff036dbffffffffffcc00000003603ff003f0fff0000ff00fc0fc00fc3cff02f0ff0000000003cfffcf000
  | 1, 6 => 0xff00fc0fc00003c00000000f000fc0fc00f03fff0333330000fc92400000d5000cccc000000003fffff2a000ffffffffffffc3cf33ccf3200000000fc003fc003f0ff3ffff00ff03f03ffffffffff00ffffff000fc00f300c000
  | 1, 7 => 0xf0f0f0f0e38e00000000000ff000000fff003c003c0f30ffff000000003fff33fc000ffff000000003c0fc3ff000ff000000fff03c0003f0fc30000000000003fffffff0000000ffff000003cf0000f300000fffffc0fffcff3ffff3
  | 1, 8 => 0xffff000003cffc00f300000ff00fc0ffc0003f0fc3ff00000003f03ff00320fff0f0fcccc036dbc30cc33cabffffffff00003fffffffffc0000000000003ffffc0000000000000fff003c00000ffffcfccccc036db3efbbeecab
  | 1, 9 => 0xccccffff036d83cf3308f3200003333fc924c104411354fffffffffffffffffc00ffcfffffffffffffc0fc3fffc3ffffcccc036d80000000000ff00ff0003ffc3ffc00f03c0000fffffffffc30cc33fff00000000000003cf3000000
  | 1, 10 => 0xffffffffffffc00f0000f00ffff00000000000f00000000f0f0f0f1c71fc30cc330cdcc000000036033200320cabffff0fff1ff1fff0fc330fd0000cccc00003ffffc00ffcff00000003603ff003f0cab0000000000003ff00320fff
  | 1, 11 => 0xfffff0f0ffffc3cf33fff330000fffffffffc30cffffff00000000fc003c0fc3fff02ffffff00fc0ffffffffffc30000000000003c0fc3ff000ff00ffff000ffff003f0000c0000000000003c00300000fff0c0c0036c03cf33ccc22
  | 1, 12 => 0xffffccccfffd800000000000000fffffc0fffffffccffeffffffffe3ef83cf33ccf320fffffff1c7ffc3ffc3f0cd0000cc00000dbc0fc3ff000ffffcccc036db3efbbeecab0000000000003c0fc3ff00000000000fc003c0003f0fc3
  | 1, 13 => 0xffffffffffffffffffff000ffff000000003fffffcc000ffff0000fff03ff003f0fffffff0000000003cfffcf000f3f30000fc9243cf33dd0000000fffffffffffffffffff0000000000003ffffc00ffc00000000fc003c0003f0fc3
  | 1, 14 => 0xf0f0cccc036d83cf33cccabff00000003603ff003f0cabc0c0ffff036d83cf3308fff00000f0f00003c30cc000cc0f0f0c0c0061bc30cc33089ff00cc00fffdbfffc3fffff0000000000003c0003f0c83cccc000000003fffffff000
  | 1, 15 => 0x3c0003f0000ffff00ff03f03ff0fc330fdccccffff036d800f0308f02f0f0fff0ff8fc3cf33ccf32f0f0f0f0e38e03cf33cc000ff000000fff03ff003f0cab0000000000003c0fc3fffc3f0f0f0f0e38e000f03ccf02
  | 2, 0 => 0xfffffff000ffc3ffc3f0000000ffff00003c0fc000c80cccccccc036db32fabeecab0000000000003c30cc330cdff000000fff03fc003f0ff30000ffff00003c000000fc00000ff00fc0ffc0fc3fff0200000c000001bc00c033081
  | 2, 1 => 0xfffffffffffffff00320ffff0f0f0f0e38e03c003c0f32ff000000fff003c003c0f32ff000000fff03c0003f0c83ff000000fff03ff0cff3fffffff000000003fcff3ff000cccccccc036dbffffffffffcccccccc036dbf3cef3bcef
  | 2, 2 => 0xf0f0f0f0000003cf33ccf30f0ffffffe38fc3cfffcff32ff000000fff003c003f0f33f0f00000030003cf33ccf320000000000003ff0fc330fd0000000000003ffffc00f300000fc00000dbc0fc3fff83cc00000003603ff00320cab
  | 2, 3 => 0xfc003c0fc3fffc3ffffcccc036d83cf33cc0000000ffff000003cf3000ffcf0f00000000003cf33cc000f0f0ffffffffc3cf33ccfffffffcccc036db32cab2acabff000000fff003f003c0fff0000fffffc0fc00f03ccf02
  | 2, 4 => 0xf000000c000f0308f02f0f0c0c0030c03cf33ccc220000ffff0000000003ff0030000ffff000003ff3c00f3cccccffff036d83cf33080000000f0f0e00e03cf33ccf320000ff00fc0ffc3fcffffcfccccffcc036dbf2feb2afeb
  | 2, 5 => 0xf0ffffffffffc30cc33ffffffff0f0fffe03cf33ccf32ffffcccc036db32fabeecab0000000000003ff00000ffcf0f00000e38003cf33ccf32ffff0000000003cf33ff000ccc0f0f0036c03cf3308f32ffffff00fc0fc3f03c00fc3
  | 2, 6 => 0xfff0000003c0fff0000ff00fc0fc00f03c0f02ffff0000fff003c003c0f3200000000000003cf33ccf32f000f0f0e38003cf33c0f32cccccccc036d830f23ccc22ff000000fff03ff003c0ffe0000fffffffffff0fc33fff
  | 2, 7 => 0xf0f0fff0ff8fffcff3ffff3f0f03333fc9243cf33cc3540000fc00e00f800f03ccf02ffffffffffffc00f03cc0000000cccc000dbc0fc3ffc830000ffffffffc0000000f3200000000fc0fc00f03ff003ccffffff036ff32fff2fcab
  | 2, 8 => 0xff000000000003c003c0000c0c00000000003cf3308000fff00000fff003cf33cc000f0f0f0f0030c03cf33ccf3200ffffff000ffff003f0fff000000ff03f03c0fc3ff03c00000000e000000003c0f02ffff0fff03f03ff0fc000fc
  | 2, 9 => 0xffffffffffffc3cf3308f32ccccffcc036db32fab2afabf0000000030003c003c0f32ffffffffffffc3c003c0000ffffffffffffc3cf30000000000000000003ff00000ffc0f0f000000003c30cc33000fffff0f0e38e03cf33ccf32
  | 2, 10 => 0xffffffffffffffff000fcf0f0f0e3ee3fff33ecfff00ff00fffc003c003ff0fc30000ff00fc0ffc0f03fcfc3ffffffff036dbffffc00ffcf0f0ffffe38e03cf33ccf32ffff000000003fffff2a0003ffffffffcfffc3ffcff0cd
  | 2, 11 => 0x300f0200000000fc927ffffffffffffffffff036dbffffffffbb0000cccc00003ffffc00ca8ffff00000000000003c0000ccc0f0f0036c3fff3328ffffffff0f0e38e3ffffffff32fff0f0f0fffe03cf33ccf32
  | 2, 12 => 0xf000e00e000f0000f00c0c0f0f0e30e03cf33ccf320000f0f00000000f0000f00ff00ff00ffffffff03fcfffff00fffffff03ffffff0fff00000000000003c00000f30cccccccc036db3efbb2acabcccc000003603fffff2afff
  | 2, 13 => 0xffff00003fcff000ff0cccccccc036dbffcab2afffcccccccc036d83cf33ccf32ffffffff036d83cf33ccf32ffffccff03fdbffcff3bcff0000cc00000dbc0fc3fffc30000f000fc0fc00f03ccf02cccccccc036dbf2febffcab
  | 2, 14 => 0xffffff00fc0fffcff3fffc3000000000000000f03cc0000f0000001c703c3000300cd00000000fc003c0003f0fc3ccccffff036db3efbb2acab0000cc00000dbc0fc3fffc3f3ffffffff9fc3cfffdff32ccccf0f0036d83cf332af33
  | 2, 15 => 0x3ff003f0ffffcfcffff036d83cf33cc000f0f0f3f3ff9e43cf33ccf76ffff00ff03f003f03fff03f0000fffffc0fc3cf33ccf32ffffffff0000000003ffffcfc000000e3e003c003c0f320000ffff00003ffffc00ca8
  | 3, 0 => 0xffcccccc036db3ecabeacabfcf0f0f0e3ee03cf33ccf32ffff00ffffffc3f03fff03f0000ffff000003cf3000f30ff000000fff003c00300f32ff00fffffff03fffffc0ffeffff000000003ff0000000000000f001c01fc00c0330c1
  | 3, 1 => 0xff000000fff03c0003f0000f0f0f0f0e38e03c00300f32fffff000ffffc00f03fff0300000000fc0fc00003ff0030000ffffffffc00ffc0ffff3f3f0f0ffcf3fc30ccf70cd0f0ff0f01c71c3cf3033f310000ff00fc0ffc0fc32afc3
  | 3, 2 => 0xffff000ffffffffffffffffffffffffc3cf33ccc22f000c000e38c03cf03ccf32ff000000fff003c003c0fffccccffff036dbc30cc220cdffffcccc036dbffcabfacab0000ffff000dbc0fc3ffc83ffff00ff03f03ff0fc33fff
  | 3, 3 => 0xffffffff00003fffffccffc00000000000003cf3000000000000000000000f03cc000fffffffffffffc30cc330cdfff0f0f0fffe00000000000ffff00ff03f03ffffc3f0fdfffff0f0e38e00000000000f0c0f0f0e38c03cf33c8f32
  | 3, 4 => 0xffff000003ff3c00ffcf0f0f0f0e38e03cf33ccc22ff00cccc03603ffffff0cabff00000003603ff00320fffffffffff000003cf33ccf30ffcccccc036d83cc23c8c22f0f00ff01f81ffc0f0330f100000000fffffffffc00003
  | 3, 5 => 0xccccfcfc036d80000000000f0f0f0f0e38e3c30cc330cdff000000fff03ff000000000000ff00fc0fc0000000f000000ffffe00e000f03ccf02ccccffff036d83c00300f32ff00fffffff003cf33c0f32ffffcccc036dbffffc00ca8
  | 3, 6 => 0xf0f0f0f1c71c3cf33ccf32ff00ffff03603ffffff0ffffc000000e3e03ff003e0fffcc00000003603c000320fc3ff000000fff0000ffc0f0000000ffff00003ffffc00f3000000000fc00000f03ccf02ff000000036033e003e0cab
  | 3, 7 => 0xffffffffffffc3c00300f320000000000003c30cfff0cfccffffff036fff3fff3fcefcccccccc036d83cf3308c22ffff0000000003cf33c0000f0000000ff8003c003c0f32ffffffffffffc00003c0f0200003333fc9240000000354
  | 3, 8 => 0xffff00003ffffc00ffc0000f0f0e00e000f03ccf02ff00ff00ffffc3cf03ccf32fcfcffffe3ef83cf33ccf32ffff0000fff03ff003f0000000000fffc0fc3f03fff03fffffc0c0036d83cf33ffc23f0f0ffffff8fc0000000000
  | 3, 9 => 0xfffff0f0e38e03ff3fccf32fcfcffffe3efbfffffeeffff0f0f0f0e38e03cf33c0f320000ffff000003cf3000ffc0000cc00000dbc0fc3fffc30000000000003c3000300cd00ffffff000ffffffc0fffc0000ffff0000000ffc00000
  | 3, 10 => 0xf0f0f0f1c71fc3ffc3f0cdffcccccc03fdb3fcab2acbf00000000fc9000000000354f0f0f0f0e38e03cf3000000cc00000000003ff00320000fcfccccc036db32cab2acab0000ffffe00e3fffffccffeff000000036033200320cab
  | 3, 11 => 0xf000ffffe3803fffffc0ffefcfccccc036d80000000000ffff000000003fffffff00300000000fc0ffc0fc3fffc3ffffffffe38e03cf33ccf32ffffffff036fffffffffcab0000ffff000003cffc00f30cccccccc036d80000000000
  | 3, 12 => 0xff00e00e000f03ccf020000ff00fc003c0fc3fffc3f0f0fff0e38e03cf33ccf32ccccccff03fdb32cab2acbff0f0f000e00e03cf33ccf02cccccccc036dbfffffffcabfff0f0f0fffe03cf33fcf33ffffffffffffc3cf33c0f32
  | 3, 13 => 0xffffffffffffffffff2afff33330303fc924c1044d5044f0f0f0f0e38e03cf33ccfff00000000000003c003c0f32f0f0f0f0e38e03c00000f30fccccccc036db3ecabeacab00fffffffc9fc00ffc0f3540f0f0f0f00003c30cc330cc
  | 3, 14 => 0xf0f000f0e38003c033c0f32ffccfffffffdbffffffafff0000ffff00003ffffffffffffffffffffffc3cf33ccfff0000ffffffffc00f03ccfffffff0f0ffffffc30cfff0cff0f0ffffe38e03cf33ccffefcfcffff036dbfffffeefff
  | 3, 15 => 0x3c000320fc3ffccffff036dbffffffafffff0f0000fff03ff0cff3fffccccfcfc036db32cab2acab00003333fc927ffffffffff0000f0f0000003cf3000f300000fffffc927ffffc00ffcffff0000fc003ffffffffc3
  | 4, 0 => 0xf0f0f0f1c71fc30cc33fffcccccccc036db3ecab2afbbffff0000fff03ff03ff0fffffffffffffffc3cfffcff32ffff0000ffffc3cf33ff003cfcfcccc036dbf3cef3bcab0000f0f0000003cf3000f30ffffffff03fdbfffff2afff
  | 4, 1 => 0xccccffcc036db32cab2acabccccffcc036d800000000000000f000e00e000003c0f020000ff33fc9ffc0fc3fffd700fffffffc0ffc0ffffffc30000ff00000fc00fc00f0000000fff0fc0fffcff3ffff3ffffccff03fd80000000000
  | 4, 2 => 0x3c3000000ccccfcfcfc036fb32fbb2ecabcccccccc036db32fabeecabf000ff00ff8fffcfc3ffff3f0f00000e38e000003cc00200ffffff000fc00fffff003ffff00ff03f003f03c00000ffff000003f000000000000
  | 4, 3 => 0xf0f000f0038003c030000300000ffff00003fffffffffcffff000000003c30cc330000000ff00fc0ffc0fc3fffc0fffffffffffffc0fc3ffc83fffffffffffffffffc00000ffff0000fff03ff003f0ffff000f000e38003cf03c0f32
  | 4, 4 => 0xcccccfcf036dbf3cef2acefc0c0c0c0030c03cf3308c22fffffffffc0fc000000000000f0f0f0000e03cf300cf3000000000000003cf3000f30cc00000003603f200320febffffffffffffc00fffff003fffffffffffffffffffff32
  | 4, 5 => 0xfff0f0f0fffe3fff33fcfff0000ffff000ffffffc00ffcf0c0c0c0030c03cc23c8c22ccccffff036dbf2feb2afeb0000fff0fc0fc3cf3000f30ccffffff036ff32cab2acabffff00ffe3f003f03fc0f3effffffff03ffc00ffc0f000
  | 4, 6 => 0xffff000000003ffffff00000f000000fff03c300030ffff0f0fff0e38fc3cff3cff32ffffffff03f003f03c0003cffffffffffffc00003ff003ff000000fff03ff00320ffff0f0ccc0030dbfcff3ffca3ccccffff036dbffcab2afff
  | 4, 7 => 0xf0f0f000e38e000f03ccf02cccccccc036d800000000000000ffff000ffffffc0fffcc0c0c0c0030c03cf33ccf320f0f000f00703c30cc330cdf0f00000000003c003c0000fffffffffffffc0fc000fc000ccffff000d800ffc0a000
  | 4, 8 => 0xf0000000e38000000000000cccccccc036dbfffffffcabccccccff036db3fcbf2acbf0000ff00fc0fffffc3ffffff3f3f0f0ff9e43cf33ddf320000f000e00e03cf33ccf32ffffff00fffffc0fc3fffc300000000e00003c003c0f32
  | 4, 9 => 0xfc0ffc0003fffc30000ffff00003ff000000000000ff00fc0ffffffffffff0000000000003c0fc3fffc3ccccfcfc036dbfffbb2affff0f00000e00003cf33ccf02000000000000000f03ccf02cccccccc036dbf2febfffeb
  | 4, 10 => 0xfffffffffffffff0fc330fdffffffffffffffcff3ffff30000f0f0e38e000f03ccf32fffff0ffe3fe03cf33ccf3200000000fff000000000ffff0000000000003cf33c0000ffff0000fff0000003ff003ff00ff00ffffffcfc3ffff3
  | 4, 11 => 0xff0f0f0ffff1fc30cc330cdc0c0c0c0030c030f23ccc22fffffffffffffff00000ffc00000f0f1c01fc30cc330cd0c0c0f0f0061bc30cc220cd0000f0f0e00e03cf3000f30f0f0ffffe38e00000000000fff00000fff03fff33fcfff
  | 4, 12 => 0xff00000003f033f00320cbffffffffffffffc30cfff0cff0f0f0f0e38e03cf03ccf32f0f00000000003cf33ccf32ffffff00fc0fc3cf33ccf0233333333fc9240d01400354ffff00ff03f003f03c0003c0000ffff00003fffc000ffc
  | 4, 13 => 0xff00f0f0fff003cf3000f30ff00fffffff03fff33f0ffff000f0f0e38e03cf33ccf320000cc00000db00f83eec830f0f0f0f1c71fc00c0330c100000000fff03c0003f0ffff0f0f0f0fffe03cf33ccfff0000ff00fc0ffc0003f0000
  | 4, 14 => 0xf0fff0ffc7ffc3fcffffcfffffffff036dbfffffffcabccccffff036db32fff2acab0000f0f0000000000000000f0f0f000e00e03cf33cc000ffffffffffffffffffccffef0f0f0f0e38e03c003c0000000000000000000ffc0f000
  | 4, 15 => 0xffff0000ffffc0000000000ccccfffc036dbfeffb2affbccffcccc036db32fff2fcabcccccccc036dbf2cab2afebccccffffff6fffffffffffff0f0f0f0038003cf3000f300000ffffffffc00003fffffffff0f0f1c71fc30cc330cd
  | 5, 0 => 0x33330000fc924cd354d53540000fc00000db00f832af830f0f000f007000300c0000c0000f000e00e000f03ccf020000000000003c30cc000cc0000000000003ffffc00000f0f00000000003cf30000000000ff0ffc0ffc3fcffffcf
  | 5, 1 => 0xf0fffff1c7ffc30cc330cdffffcccc036dbc0fc3ffc83f000f000e38e000f03ccf02fffff0ff03f003ff3c00f3cf0f0000000003fffffff000ffff0000e3803ffffffff32ccccfcfc036dbfffff2afbb0000ffff000fc00ffc0f000
  | 5, 2 => 0xff00ff00ffffc00000000000000ffff00003ffffc33ffdffffff00000dbffffffffc300000000fff03ff00000ffff0f0ffffff8fc3cf33ccf32ccccffff036dbffffffffffffff000000003c0003f00000000ffffffffc0000000ffc
  | 5, 3 => 0xffff0000000003ff3fcc000cccccccc036db3efbb2acabfffff000e00e000f03ccf02ffffffffffffffff33fcfff00ffffff000fc3fffc0f03cf0f0f0f0e00e03cf33ccf3200000000000003cf3000f30cccccccc036db32fff2fcab
  | 5, 4 => 0xccffffff036fffffffffffffffff0f0e3fe03cf33ccf320000f0f0000003cf3000000ffcccccc036dbffffffacab0000fffffffffffffc00fff0000ffff000000000000ffcffffff00fc0fc000000000000000000fc003c0fc3ff000
  | 5, 5 => 0xf0ffffffe38fc3cf33ccf32cc00ff00ff6fffffc3fffff00000000000000000000f00f0f0ffff000003cf33cc000ff000000e3f003f003c0f3ef0f0ffffff8ffffffffffffccffffff036fc00000000000000ff0000003ffffc00ffc
  | 5, 6 => 0xcc00000003603f2003f0cabf0f0ffff00003fffffccffc0f0f00001c71c0000033001ccccfccc036db32fab2afabffff000000003fffffffffffffff0f0ffffc3cf33ccf3200000000fc0ffc0fc3ff00300ff000000003c0fffff000
  | 5, 7 => 0xf0f0f0f1c71ffffffffffff0f0fcf0e38fbfcff3fffb3ff000000fff03ff003f0f320000fff0000003cf3000f30ffff000003f03fffffff03cffffffff036dbfffffff0000000ffff000fc00ffc0f000ffffcccc036dbffffffffff
  | 5, 8 => 0xc0c0fff0030dbfcff32aff300ffffffffffc00ffc0ffff0f000f0f1c703c30cc300cdf0f000000000000f03cc000cccccccc036db3efbbeefbbf0f00000e38003c003c0f32ffff000000003c30cfff000ff00ff00fffffc0fc3fffc3
  | 5, 9 => 0xf0000000e38003cf33ccf320000ff00fc0ffc00c033fc3ffffffffffffc3cf33fffffffffffffffffc3cffffff33f0f0f0f0ff8fc3cf33fff33f0fff0f0e38e03cfffcff32ffffcccc03fdb32cab2acabf0f00000e38e03cf33cc002
  | 5, 10 => 0xffff00003c0fc0000000000ffffffffc3cf3000fffffffcccc036dbfffff2acabcccccccc036dbfffff2afff0000ff00fc0fc00f03ccfc3f0f0f0ffe38e03ff3fccf3efffffcfce3efbffffffffbbccccffcc036dbf2febfffeb
  | 5, 11 => 0xffffff00fc0ffffffffff02ffff0000ffffc3c003fff33ff0000000360000000000000f0f0f0ffffffc30cc330cfffffffff03ffc3fffc0f03c00000000e000000f03ccf02ffff0000036d800003ff003ff000000fff03fffc3fffff
  | 5, 12 => 0xf0f0f000e00e000f03ccf02ffffcccc036db3fcbf2acab0f0fffff1c71fffffc33ffdfffffffffffffc0003f0fc3f0000000000003cf03cc0000000ff00fc0ffffffffffc3f0f00000e38e03c003ccf3200000000fc9240000000000
  | 5, 13 => 0xffff00003ffffc00ffcf0000000000003c003c0f30f0f0f0f0e38e03cfffcff32ffff0000fffffff003fffffff000000fff0000003f0003f000f0f0e38e03c003c0f32fcfcfcfc036db3efbbeefbb0000ff00fc0ffc0fc3f0fc3
  | 5, 14 => 0xcccccccc036db32cabffcabf0fff0f0e38fc3cf33cff32f0f0f0f0e38e03cf33ccf320000ff00fc0ffc0fc3fffc3fffff000e00e3ffffffff0200000000000000000000ffff000f0f0000003cf33c0f30fffffffffffffc0fc3ff000
  | 5, 15 => 0xfffffffffffffc3fffff0cf00ffffff000fc00ffc0ffff0000cc00000db00c832ac83fffffffffffffc3000300cdffffff00fc0fffffffff000ffff00ff03f003f0000003c00ffffff000fc0000000000ffff0000ffffc00003f0003
  | 6, 0 => 0xff000000fff03fffffffffff0f0ff00fc0fffcff3fffc300000fff00003ff0fc000fcffcccccc036dbfffebffcabffffffffffffc00000000000000000000003c30cc000000f0f0f0f1c71fc30cc000ccf0f000f0038003cf33cc030
  | 6, 1 => 0xfff00000fff03ff003f0ffff0f0f0f0e38e03cf33ccf32cc000000036033e00320fbb0000ff00fc0ffc0fc3fffc3ccccffff036dbfffff2acab0f0f00001c71fc30cc330cd33000000fc90000000d0000ffffffffffffc3cf03ccf32
  | 6, 2 => 0xf0000000e38003cf33c0f320000000000003ffffc00ffc00000000000003cf33cc000ffff00ff03f003ff3fcc03cffffffff1ffffffffc3f0fd000000ff00003ff03c00ffccc00000003603ff00320cabf0f0f0f0000003cf3000f30
  | 6, 3 => 0xff00fc0ffc0ffffffc3cccccccc036db32cab2acabffffffffffffc3cf33ccf32ffffffff00003ffffc00ffc0000ffffffffc3f03c00ffff0000000e38003c00000f30ccffffff036fffffff2fffffff0fff0ffffc3cf33ccf32
  | 6, 4 => 0xffff0ffffffffff0ffff0ff0000cc00fc0dbc0fc3fffc3f0000000ff803ff003f0fff0000fffffc0ffc0fc3ffffff0000000e38003c003c00000000ffff00003ffffc00ffc0000ffff00003ffffc0fffcccffccff036db32cbf2acab
  | 6, 5 => 0xffffcccc036dbffffffffffff000000fff03ff003f0fff33330000fc9240000000000000000ff03f00000000003cf0f0ffffe38e3ffffc00ffcfffff0f000003ffffffff30cc00ff00036dbfffc32afff00ffffffe00fc00fffcff02
  | 6, 6 => 0xccccffff036db32cab2afffffffffff03f03ffffc00ffcffffccff03fdbfffffffcbf0000f0f0e38e03cf3000f320000ffffffffc0000000fff0000ff00000ff00fc32fc83ffffff00ffffc000000000000ffffff000fc3cffc0ff30
  | 6, 7 => 0xffffffffffffc3cf33fff33ff00fffffff03ff003f0fff000000ff000003f03c0003cf000ff00ff8fc3c003c0f3200f0f0f0000e03cf33ccf320000f000e00e000f03cc000fffffffffffffc30cc000cc000000001c003c0000300c1
  | 6, 8 => 0xff0000001ff03ff000300fd0000fff0fc0ffc0fc3fffc3ffffccff03fdb32cab2acabf0f00000000003cf33ccf30ffffffffffffc0000000fff0000ffffffffc00000000000000f0f0e38e03cf33ccf32f0f0f0f0e38e000003c0f02
  | 6, 9 => 0xff000000fff03ff003ffffffff0f0f0fffe3ff003f0fffffffffffffffc00ffc0f000ccccffff036dbfffff2a0000000ffff00003c3ffc000ccfffffffffffffc30cffffff00000f0000003c00c0000c00000f000e00e03cf03ccf32
  | 6, 10 => 0xcccccccc036dbf2feb2acabfffff0ffffffc3ff3ffff3f00ff00ff000000003c00000ff000000fff03ff003f0fff00000000000003c000000000000ff00fc0ffc00c0330c1fff0fffffffe03cf33ccf32f000ffffffffc3c003c0fff
  | 6, 11 => 0xf0000000ff8003c003c0f320f0f0fff1ff1fc30cc330fdfffff0f0fffe00000000000f0000000e00003c003c0f02ffffffff00000000000000033330033fc9240d014d5014cccccccc036db32cab2acab33333333fc92400000d5354
  | 6, 12 => 0xffff0000ffffc3f03fff03fffffffff03fff3ffff2fcbff0ffffff000fc3cfffcf000f0f0f0f0e38e3ffffffffffff330000fff27ff003f5fffffffffff036db32cab2acabf0f0f0f0ffffc3cf33ccf33cccfcfcf036df32cef2bcab
  | 6, 13 => 0xf0f0f0f0e38e03cf33ccf32f0fff0ffe38e03cf3fccf320000ff00e00fc00fc3cff020fff0fff1c71fc30fc330cd0f000f001c71fc30c0330cd0000000000003fffffffffff0f0f0f0e38e03cf33ccf30ffffffffffffc00003fffff
  | 6, 14 => 0xff00000000000ffc0f0000000f0f0e38e00000000f32ff0f0f0ffff1fff0cff3fff00000000ffffc0000000003ffffffffffffc3cf33ccf300f0f0f0f1c71c0000000000ffffffffe3ffc3ffffcff3ef0f0f0f0ff8e03cf33ccf32
  | 6, 15 => 0xf000e00e3c0fc3fff020000000000003c0fc000000fff0fffffffe3ffffffcffff0f0fff0ff8ffc0fc3fffc3000000000000000003ff003fff0fff0fffffffff3fffffffff00000000000003ff000f0f0f0f0ff8e3fcf33fcff3
  | 7, 0 => 0xfff000003fcff000ff00000fffffc003ffffff0fff0000000000003fffffff0000000ff00e00e3c0fc3ccfc2ffff000000003fffffffffc0000000000003ff003f0fffffff0000000003f03c00000ffff00ff03f03fffffff03c
  | 7, 1 => 0xff00ffff00003ffffff0ffcff00ff00fc0fffffc3fffc300000000000003f03c0003cfffff0f0e38e3fffffff000f0f0f0f0e38e3fff33ccffe00000000000000000000000ffffffff00003fffffff000f0f0f0f0e38e3fffffccf32
  | 7, 2 => 0xff00fc003c0fc3f0fc3ffffff00fc0ffc0fc3fffc300000000fc0000000000000fffff0f0fffe3ffffffffffffffff00fffffffffffffffff00ff00fffffff003f0fff0000f000fc0e3c0f03fcfc3ff00000003f003f0000003c
  | 7, 3 => 0xffff00ff03f000000000000ffffffffe38e3fffffffffe0000f0f000003ffffc00f300000f000e00e00000000000fffffffffffffff003f0000fffffffffffffffffffffc3fffffffffffffffffffffffff00f000fffe3fff03fcfff
  | 7, 4 => 0xffffffff000fffffffff000ff00fffffff03ffffc00ffcf0f0000000003fcff3ff00000f0f0f0000e000f300c000ff00fffffff000000000000ff00000000003fffc3ff0000000ff0000003c0fc3fffc0f0f0fff0e38e3fcff3ccff2
  | 7, 5 => 0xff000000fff03ffffff0fff00000000000000000000000ffffffffffffffffffffcabffff0000ffffffffffff003ff00f0f0fff03fff33f0fffffff0f0f1c71ffffffff0cdffffffccff6ffffffffffebfffffffffff03ffffffffff
  | 7, 6 => 0xff000000000000000000000f0f00000000000000000000ffffffffffffffffc3fffffff00000000003ffffff0000ffffffffffffc00003ff003ffffffffffffffffffffffcffffffffffffc3f03c00fff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xaaaaffff4ad03ffffd40ffc5555ee00b52ffd4fc3ffd83f0000000800017c503c0500ffffffffffffeabafebfaffffffaaaa900b7fffffff500ee0055556ff4bff50360fff5555ff00fd2ffd4fc3fffc3aaaaffff4ad02abafc00afc
  | 0, 1 => 0xee0055556ff4bff50360fffffffaaaa900b6abafebf0005555ee00b52ffd4fc3ffd83ffffaaaa900b7fffffff500ff005555fff4aab002b0affff005555fff4bff503f0fff0000f0004000154f0140f00ffffffffffffeabafebfaff
  | 0, 2 => 0xfffffffffffffffffffffff5555fe00f52ffd4fc3fff830000e0000000154f0140d00aaaaffff4ad03ffffd40ffc5555ff00fd2fe80ac2bfac3aaaaffff4ad03ffffd40ffc5555ee00b52fe80ac2bf8835555ff00fd2ffd4fc3fffc3
  | 0, 3 => 0xffffaaaa900b7fffffff500ffffffffffffeabafebfaff5555ee00b52ffd4fc3ffd83cccccccc276db32cab2acabaaaa00ff02d002b03c0003cffffaaaa900b7fffffff500f0f0f0f0e38e17cf33ccf32ee0055556ff4aab00220aff
  | 0, 4 => 0xaaaaffff4ad03ffffd40ffcaaaa11ff4ad002b03c0027caaaaffff4ad03ffffd40ffcff00000090003ff503f05005555ff00fd2ffd4fc3fffc3ff005555fff4bff503f0fffffffffffffffeabafebfafffffffffffffffffffffffff
  | 0, 5 => 0xfffffffffffffffffffffffff005555fff4bff503f0ffff0005050e38417c503c0f325555ff00fd2ffd4fc3fffc3eeeeffff6ffdbbbeff2aeffff005555fff4bff503f0fffe00055556ff497c50340fffee0055556ff4bff50360fff
  | 0, 6 => 0xaaaaf0ff42d017ff3d40f3c5555e000b52fd54f03ffd03ffffffffffffeabafebfaffff005555fff4bff503f0fff55550000b52fc00002bf003ee0055556ff4bff50360fffaaaa00ff02d002b03c0003cffffaaaa900b7fffffff500
  | 0, 7 => 0xff005555fff4bff503f0fff5555ff00fd2ffd4fc3fffc35555ff00fd2ffd4fc3fffc35555ee00b52ffd4fc3ffd8355550000b52fc00002bf0034444ff006d2dbd4fc36afc3a0a0f0f0428017cf3140f30aaaaffff4ad03ffffd40ffc
  | 0, 8 => 0x5555ee00b52ffd4fc3ffd83000055556ff480000000affaaaaffff4ad03ffffd40ffcfffffffffffffffffffffffeeeeffff6ffdbfffff6afffaaaaffff4ad03ffffd40ffcffffeeeeb76feabafebf8ab55550000b52fd54503ff503
  | 0, 9 => 0x5555ff00fd2ffd4fc3fffc3000000000000154501405005555ee00b52ffd4fc3ffd8300ffaaaa000b400afc0f000ff005555fff4bff503f0ffff1ffaaaa900b57cfffdf50011ffaaaa900b400afc9f000ffccccccb76dbffdabfadab
  | 0, 10 => 0xf0005555eff497c503c0fffececfcfc67edb7efbb6afbbaaaaffff4ad03ffffd40ffc0000ee0000003d4fc140d8000ffaaaa000b400afc0f0005555ff00fd2ffd4fc3fffc3ff005555fff4bff503f0ffffffffffffffffffffffffff
  | 0, 11 => 0xffffffffffffffffffffffff0f0a0a0800a17cf33cc500ffffeeeeb76fffffffffdabff005555fff4bff503f0fffffffeeeeb76fffffffffdabffffffffffffeabafebfaffffffaaaa900b7fffffff500eeeeffff6ffdaabafe2aaff
  | 0, 12 => 0xaaaa11ff4ad002b03c0027cfffffefef7effffffffffbbfffffffffffffffffffffff5050f000e10e154f03ccf025555ff00fd2ffd4fc3fffc3fffffffffffffffffffffffaaaaffff4ad03ffffd40ffc0000ff0048003d4fc140fc0
  | 0, 13 => 0xaaaaffff4ad03ffffd40ffce0005050638417c50340f325555ff00fd2ffd4fc3fffc3ffffeeeeb76fffffffffdab11ffaaaa900b400afc9f000fffffffffffffffffffffffee0055556ff4bff50360ffffffffffffffffffffffffff
  | 0, 14 => 0xfffffffffffffffffffffffaaaaffff4ad03ffffd40ffc55550000b52fc00002bf00300ffaaaa000b554ffd4f500ffffaaaa900b7fffffff5000000ff0048003d4fc140fc0fffffffffffffffffffffff5050e000a10e154f03ccd02
  | 0, 15 => 0xff005555fff4bff503f0fff5555ee00b52ffd4fc3ffd83eeeeffff6ffdbfffff6affffffffffffffffffffffffffff005555fff4bff503f0fff5555ff00fd2ffd4fc3fffc3ff005555fff4bff503f0fff5555ee00b52ffd4fc3ffd83
  | 1, 0 => 0xaaaaffff4ad03ffffd40ffcff005555fff4bff503f0fffffffeeeeb76fffffffffdab5555ff00fd2ffd4fc3fffc3eeeeccff27fdb3bcbf2acbffffffffffffffffffffffffff005555fff4bff503f0ffffffffffffffffffffffffff
  | 1, 1 => 0xf050f050e38e17cf03ccf325555f500fd2fd54f03fffc3f00f5a5ae38557c5cfc3f325555ff00fd2ffd4fc3fffc3aaaaffff4ad03ffffd40ffcfffffffffffffffffffffff5f5f0e0eb56fe830cebf08b00001111489000000000254
  | 1, 2 => 0xffffaaaa900b7fffffff500a0005050428017c50140f3000ffaaaa000b400afc0f000ffffffffffffffffffffffff0f0f0f0e38e17cf33ccf32aaaa00ff02d002b03c0003cff005555fff4bff503f0fffffffeeeeb76fffffffffdab
  | 1, 3 => 0xaaaaffff4ad03ffffd40ffcfafaf0ffe3de17ff3fccf3ee0e0f0f0638c17cf3348f325555ff00fd2ffd4fc3fffc3eeeeeeee276dbfffff6adabeeeeffff6ffdbfffff6afffffffaaaa900b7fffffff50000000000000015450140500
  | 1, 4 => 0xff005555fff4bff503f0fffff55ff55ffffffffc3fffff55005500fd24bd4503f0fc3fafaf1ffebde17ff3fccf7eaaaaffff4ad03ffffd40ffc4444ff006d2dbd4fc36afc30f0f5a5a73856830cc33a32fafaffffebde3fffffccffe
  | 1, 5 => 0xff005555fff4bff503f0ffffffffffffffffffffffffff55550000b52fc00002bf003ffffaaaa900b7fffffff500fffffffffffffffffffffffee0055556ff4bff50360fff5555ff00fd2ffd4fc3fffc3f0ffaaaa800b57cfffcf500
  | 1, 6 => 0x5555ff00fd2ffd4fc3fffc35555f000f52fd54f03fff0311110000900240000095000eeeeaaaa00093fffff6a500fffffffffffffffffffffffff005555fff4bff503f0fffaaaa00ff02d017f53d4053c00ffaaaa000b400afc0f000
  | 1, 7 => 0xf0f0f0f0e38e028a328ca32ff005555fff4bff503f0fffffffaaaa900b7fffffff500ffffaaaa900b7fffffff500ff005555fff4bff503f0fffffffaaaa900b7fffffff500aaaaffff4ad03ffffd40ffcfffffffffffffffffffffff
  | 1, 8 => 0xaaaaffff4ad03ffffd40ffc5555ff00fd2ffd4fc3fffc3ee0055556ff4bff50360fff0f0f4e4e3765e830cc338abffffffffdadb7fffffffffcaaaaaaaa00003ffffd40500a00055556ff497c50140ffffcfcececa76fb7efbbeedab
  | 1, 9 => 0xeeeeffff6ffdbfffff6afff00001111489000000000254ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeabafebfaffaa55aa5502db42bac00f03c000055556ff480000000affa0a0a0a0000017cf3140500
  | 1, 10 => 0xfffffffffffffffffffffffffffaaaa900b7fffffff5000f0f0f0f1c71e830cc330cdee0055556ff4bbb40320effafaf0fff1ef1eab0fc330fdaaaaffff4ad03ffffd40ffcff004444b764bff503f0dabee0055556ff4bff50360fff
  | 1, 11 => 0xf5f5f0f0f7afd7cf33fff33000055556ff480000000aff5555ff00fd2ffd4fc3fffc3ffffffaafd2ffffffffffc35555aa00900b7d4fc3ff500ff00000090003ff503f0500e0000000000017c50340500fff0e4e4b76ebfff33fcdab
  | 1, 12 => 0xffffffffffffeabafebfaffffffffffffffffffffffffffffffffffffffffffffffff0fffafaf1c7be83afc3f0cd5555ee00b52ffd4fc3ffd83ffffeeeeb76fffffffffdabffffaaaa900b7fffffff500ff005555fff4bff503f0fff
  | 1, 13 => 0xfffffffffffffffffffffffffffaaaa900b7fffffff500fffffffffffffffffffffffffffaaaa900b7fffffff500f1f1a0a0900a57cf33dd500000055556ff495450140fffaaaaffff4ad03ffffd40ffc55005500fd24bd4503f0fc3
  | 1, 14 => 0xf0f0e4e4a76e97cf33ccdabff005555fff4bff503f0fffe0e0f5f56ffc97cf3348fff0a0a0f0f08502830cc000cc0f0f0e0e1461e830cc33089ff55ff55ffffffffc3fffff55004400b524bd4503f0d83ffffaaaa900b7fffffff500
  | 1, 15 => 0x5500000090003d4503f0500aaaa00ff02d002b03c0003ceeeeffff6ffdbfffff6affff5f5fff0ffafffcff3ffff3f0f0f0f0e38e17cf33ccf32ff005555fff4bff503f0fff5555ff00fd2ffd4fc3fffc3f0f0f0f0e38e17cf33ccf32
  | 2, 0 => 0xfffaaaa100b683afc3f000aaaaffff4ad03ffffd40ffcddddeeccb76fff6febffdab00000000000000000000000ff005555fff4bff503f0fffaaaaffff4ad03ffffd40ffc5555ff00fd2ffd4fc3fffc305050e001421e800c033081
  | 2, 1 => 0xffffffffffffffffffffffff0f0f0f0e38e17cf33ccf32ff005555fff4bff503f0fffff005555fff4bff503f0fffff005555fff4bff503f0fffffffaaaa900b7fffffff500cccccccc276db76dab6adabcccccccc276db32cab2acab
  | 2, 2 => 0xf0f0f0f0c28a17cf33ccf30f0fffafae38f57cfffcff32ff005555fff4bff503f0ffff0f0f0f0e38e17cf33ccf3200000000000000000000000aaaaffff4ad03ffffd40ffc5555fe00f52ffd4fc3fff83ee0055556ff4bff50360fff
  | 2, 3 => 0x5555ff00fd2ffd4fc3fffc3ffffeeeeb76fffffffffdabaaaaffff4ad03ffffd40ffcffffaaaa900b7fffffff500f0f0f5f5effe97cf33ccfffffffeeeeb76ffbbeffbfcabfa005555eff497f503c0ffffffffffffffffffffffffff
  | 2, 4 => 0x4040f000610c154f0348f02f0f0e0e0a30e17cf33ccd22aaaaffff4ad02abafc00afcaaaaffff4ad03ffffd40ffceeeeffff6ffdbfffff6affff0f0f0f0e38e17cf33ccf325555ff00fd2ffd4fc3fffc3ccccffcc6f6dbf6feb6afeb
  | 2, 5 => 0xf0f5f5f7ff5e830cc33afffffffffffffffffffffffffffffeeeeb76fffffffffdabaaaaffff4ad03ffffd40ffcf0f0f0f0e38e17cf33ccf32ffffaaaa900b7fffffff500eee0f5f56ffcbfff3368fffaaaa55aa6d2482b03c00ac3
  | 2, 6 => 0x50005555eff4954503c0fff5555ff00fd2ffd4fc3fffc3fffffffffffffffffffffff00000000000015450140500f0a0f0f0e38417cf33c0f32ddddeeccb76fff6febffdabff005555fff4bff503f0fff000055556ff480000000aff
  | 2, 7 => 0xf5f5fff0ffafffcff3ffff3f0f0b1b1c89a17cf33cc7545555fe00f52ffd4fc3fff83fffffffffffffffffffffffffffeeeeb76fffffffffdab000055556ff480000000aff5555a000b52fd54f03ff503ccffeeee276ff32eff2fcab
  | 2, 8 => 0xff00000090003ff503f0500e0e0a0a0000817cf3348500fff0f5f5fffebfff33fcffff0f0f0f0e38e17cf33ccf3200ffaaaa000b554ffd4f5005555aa5592db7d4fc3ff53c50005000e104154503c0f02aaaa0fff0ad02ab0fc000fc
  | 2, 9 => 0xfffffffffffffffffffffffccccffcc6f6dbf6feb6afebf0005050e38417c503c0f32ffffffffffffffffffffffffffffffffffffffffffffffaa0055554ad03ff50140ffc0f0f0a0a10016830cc33000fffffafaf38f7ffffffff32
  | 2, 10 => 0x55556ff495450140ffffef0f5f5effebfff33ecfff55aa55aafd24bd453ff0fc35555ff00fd2ffd4fc3fffc3ffffffffffffffffffffffffafaffffebde3fffffccffeffffaaaa900b7fffffff5001fffafaf9c7be83afcbf0cd
  | 2, 11 => 0x40005000610415450340f0200000000000015450140500fffffffffffffffffffffffaaaaeeee02403ffffd40da8ffffaaaa900b7fffffff500eee0f5f56ffcbfff3368ffffffffafaf38f7ffffffff32fff0f5f5fffebfff33fcfff
  | 2, 12 => 0x5050f000e10e154f03ccf02f0f0f0f0e38e17cf33ccf32a0a0f0f0428017cf3140f30ff55ff55ffffffffc3fffffffaafffffff4bffffff0fffaa0055554ad03ff50140ffceeeeeeee276dbfffff6adabeeeeffff6ffdbfffff6afff
  | 2, 13 => 0xaaaaffff4ad03ffffd40ffceeccdddd6ffdbffdab6afffcccccccc276db76dab6adabfffffffffffffffffffffffeeeeccff27fdb3bcbf2acbf5555ff00fd2ffd4fc3fffc35555f000f52fd54f03fff03ddddeeccb76fff6febffdab
  | 2, 14 => 0xffffffaafd2ffffffffffc35555aa00900b7d4fc3ff5000f0005051c70a83000300cd5555ff00fd2ffd4fc3fffc3eeeeffff6ffdbfffff6afff5555ee00b52ffd4fc3ffd83f1fffafaf38f57cfffdff32e4e4f0f067ad97cf336af33
  | 2, 15 => 0xff005555fff4bff503f0ffffefeffffefffbfffffeeffff0f0f1f1eb9e17cf33ccf76aaaa00ff02d002b03c0003cfffffffffffffffffffffff55555555dadb400002bfafcfe005555eff4bff503e0fffaaaaffff4ad03ffffd40ffc
  | 3, 0 => 0xffccccccb76dbffdabfadabfef0f5f5effebfff33ecfffffff00ffb7ffc2b03ebf03faaaaffff4ad03ffffd40ffcff005555fff4bff503f0fffffaafffffff4bffffff0fffffffaaaa900b7fffffff50005050f001c21e800c0330c1
  | 3, 1 => 0xff005555fff4bff503f0ffff0f0f0f0e38e17cf33ccf325555f000f52fd54f03fff0355550000b52fc00002bf003000055556ff480000000aff1f1f0f0f9c73e830ccb70cda5a5f0f056a1d7cf3173f315555ff00fd2ffd4fc3fffc3
  | 3, 2 => 0x15450140500ffffffffffffffffffffffff050f050e38e17cf03ccf32ff005555fff4bff503f0fffeeeeffff6ffdaabafe2aaffffffeeeeb76fffffffffdabfffffffffffffffffffffffaaaa00ff02d002b03c0003c
  | 3, 3 => 0xffffffffdadb7fffffffffcaaaaaaaa00003ffffd405005050a000800a154f03cc500ffffffffffffeabafebfafffff0f5f5fffeaaba32bcaffaaaa00ff02d002b03c0003cfffffafaf38f6abafebfa32f0e0f0f0e38c17cf33c8f32
  | 3, 4 => 0xaaaaf5ff4ad017ff3d40ffcf0f0f0f0e38e17cf33ccf32ffaaeeeeb764bffffff0dabff005555fff4bff503f0fffffffffffdadb7fffffffffcffccccccb76dbffdabfadaba5a50ff01ea1ea80f0330f1aaaaaaaa2524bffffd40503
  | 3, 5 => 0xececfcfc67eda2aaba2aabbf0f0f0f0e38e028a328ca32ff005555fff4bff503f0fff5555ff00fd2ffd4fc3fffc3fafaffffebde3fffffccffeeeeeffff6ffdbfffff6afffffaafffffff4bffffff0fffffffeeeeb76fffffffffdab
  | 3, 6 => 0xf0f0f0f1c71fd75cd735cdffaafffffff4bffffff0ffffe005555eff4bff503e0fffee0055556ff4bff50360fffff005555fff4aab002b0affaaaaffff4ad03ffffd40ffc5555ff00fd2ffd4fc3fffc3ff004444b764bff503f0dab
  | 3, 7 => 0xfffffffffffffffffffffff00000000000000000000000ccffeeee276ff32eff2fcabeeeeeeee276dbfffff6adabffffaaaa900b7fffffff500ff005555fff4bff503f0ffffffffffffffffffffffffff00001111489000000000254
  | 3, 8 => 0xffffffffdadb7fffffffffcf0f0f0f0e38e17cf33ccf32ff55ff55ffffffffc3ffffffefeffffefffbfffffeeffffffffffffffffffffffffffffff00ffb7ffc2b03ebf03ff5f5e0e0b72fd7cf33ffd23ffffffffffffeabafebfaff
  | 3, 9 => 0xfafaf0fae38e17ff3fccf32fefeffffefffbfffffeeffff0f0f0f0e38e17cf33ccf32a0a0f5f54ad017cf3140ffc4444cc00252db54d836ad8300000000000000000000000aaffffff4adb7ffffd4fffc00aaaaaa0000000afc00000
  | 3, 10 => 0xf0f0f0f1c71e830cc330cdeeccccdd27fdb3bcab2acbf00001111489000000000254f0f0f0f0e38e17cf33ccf32ee00000000003ff50360500fcfcececa76fb3aebbaecabfafaffffebde3fffffccffeff004444b764bbb403b0cab
  | 3, 11 => 0xfaaaffffebd43fffffc0ffefcfcececa76fa2aabaae8abffffaaaa900b7fffffff50055550000b52fd54503ff503fffffffffbdf7fffffffffeffffeeeeb76fffffffffdaba0aafafa428017cffd40f30ddddeeccb76fea2aeabf8ab
  | 3, 12 => 0x5050ff00e90e3d4fc3ccfc25555ff00fd2ffd4fc3fffc3f0f0fff0eb8e3fcff3ccff2ccccccdd27fdb32cab2acbff0f0f0a0e10e17cf33ccf02ffffeeeeb76fffffffffdabf5f0f0f0f7ae97cf33fcf33fffffffffffffffffffffff
  | 3, 13 => 0xfffffffffffffffffffffff13130303981248104495044f0f0f0f0e38e17cf33ccf3200000000000015450140500f0f0f0f0e38e17cf33ccf32fccccccca76db7edabeadab00ffbbbb489b400afc0f2540f0f0f0f18516830cc330cc
  | 3, 14 => 0xf0a050f0e38417c533c0f32ffeefffffffdbffffffafffaaaaffff4ad03ffffd40ffcfffffffffffffffffffffff5050f555effe954f03ccfff5f5f0f0fbd7fe830cebf0cff0f0f5f5ebde17cf33ccffefefeffffefffbfffffeefff
  | 3, 15 => 0x440055006d24bd450360fc3ffeefffffffdbffffffafffff0f5f5ffff5fff5cff3fffececfcfc67edb3aebb2aebb00001111489015450140754aaa0f5f54ad03fff3140ffcaaaaffff4ad03ffffd40ffcffffffaafd2ffffffffffc3
  | 4, 0 => 0xf0f0f0f1c71e830cc330cdecccdcdc67edb7edab6afbbffaa55fffff4bff53ff0fffffffffffffffffffffffffff5f5a0a0b52fd7cf33ff503cfcfcece376dfb3cef3bcabaaaafafa42803ffffd40f30eeeeffff6ffdbfffff6afff
  | 4, 1 => 0xccccffcc6f6dbb2eeb2aeebccccffcc6f6daa2aea2aaeb5050f000e10e154f03ccf025555ff11fdbffd4fc3fffd755ffffaafd2ffd4ffffffc30055aa00000b400ac00f000f5f5fff0ffafffcff3ffff3eeeeccff27fda2b8be2a8bf
  | 4, 2 => 0xa0005050850283000000ccccfcecec276fb32ebb2ecabdcdceccca76fb76fabeedabf555ff50ffafffcfc3ffff350500000a10e0000028c00200ffaaaa000b400afc0f000aaaa00ff02d002b03c0003c00000000000000000000000
  | 4, 3 => 0xa0a000f0028002803000030ffffffffdadb7fffffffffcffffaaaa900b6abafebf0005555ff00fd2ffd4fc3fffc3ffffffffffffffffffffffffffffffffffffffffffffffff005555fff4bff503f0ffff000f050e38417cf03c0f32
  | 4, 4 => 0xcececfcf2f7dbb3cef2acefe0e0e0e0230c17cf3348d22ffffffffffffeabafebfaffa0f0f0f0428a17cf314cf30a0a0f0f0428017cf3140f30cc0055446f64bf650360feb55ffaaaab52fc00afebf003fffffffffffffffffffffff
  | 4, 5 => 0xfff0f5f5fffebfff33fcfffaaaaffff4ad03ffffd40ffcf0c0c0c0a30c17cd23c8d22eeeeffff6ffdbfffff6affff5f5fff0ffafffcff3ffff3ccffeeee276ff32eff2fcabfaaa50ffe3d417f53fc0f3e00ffaaaa000b400afc0f000
  | 4, 6 => 0xffffaaaa900b7fffffff5000f0055557ff4a8300030afff0f5faf0e38f57cff3cff32aaaaffff4ad02abafc00afc55550000b52fc00002bf003ff005555fff4bff503f0ffff5f5eee0b72fffcff3ffda3eeeeffff6ffdbfffff6afff
  | 4, 7 => 0x5050f000e10e154f03ccf02eeeeeeee276daabafe2a8abaaffffff4adb7ffffd4fffcc0c0c0c0230c174d2348d220a0a000f005000300c0000cf0f0a0a0800a17cf33cc500fffffffffffffffffffffff00eeaaaa0009000afc0a000
  | 4, 8 => 0xf0005050e38402800280a32cccccccc276db76dab6adabeeeeccff27fdb3bcbf2acbfff55ff55ffffffffc3ffffff1f1f0f0f38e57cf33ddf325050f000e10e154f03ccf025555ff00fd2ffd4fc3fffc3f0005050e38417c503c0f32
  | 4, 9 => 0x55555500fd2ffd4503fffc3aaaaffff4ad03ffffd40ffc5555ff00fd2ffd4fc3fffc300000000000015450140500eeecfdfd6ffdbfffbb6affff0f0f0a0e10e17cf33ccf0200000000000015450140500cccccccc276db76dab6adab
  | 4, 10 => 0xffffffffffffeabafebfafffffffffffffffffffffffff5050f050e38e154f03ccf32fafaf0ffe3de17ff3fccf3e000055556ff480000000afff0a0a0a0800017cf33c050055550000b52fc00002bf003ff55ff55ffffffffc3fffff
  | 4, 11 => 0xff0f5f5ffff5eab0ceb3affd0d0e0c0a30e174f23ccd22fffffffffffffffffffffff0f0f0f0f1c71e830cc330cd0e0e0f0f0c71a830cc220cdf0f0f0f0e38e17cf33ccf32fafaffffebde2abafe8cafefff0f5f5fffebfff33fcfff
  | 4, 12 => 0xee00445527f4b3b40320cbfffffffffffffeabafebfafff0f0f0f0e38e17cf33ccf32f0f0a0a0800a17cf33cc500ffffffaafd2ffffffffffc322221133489000901400254aaaa00ff02d002b03c0003caaaaffff4ad03ffffd40ffc
  | 4, 13 => 0xffa0f5f5fff4bfff33f0fffffaafffffff4bffffff0ffff0f0f0f0e38e17cf33ccf325454ec00a52fb54f83eed830f0f0f0f1c71e830cc330cd55005555fff4bd4503f0ffff0f0f5f5effe97cf33ccfff5555ff00fd2ffd4fc3fffc3
  | 4, 14 => 0x5f5fff0ffd7ffd7fcffffcffffffffffffffffffffffffcceeeeee276db32eff2acaba0a0f0f04280028a3000a30f0f0f0a0e10e17cf33ccf02ffffffffffffffffffffffff0f0f0f0e38e17cf33ccf3200000000000000000000000
  | 4, 15 => 0x55550000b52fc00002bf003ececfffc6fedbfeffb6affbccffeeee276ff32eff2fcabccccddcc6f6dbf6dab6afebfffffffffffffffffffffffa0a0f0f0428017cf3140f30000055556ff480000000affffffafaf9c7beabafebf0cd
  | 5, 0 => 0x111100009002444100d51004444fc00652db54f836af830a0a000f005000300c0000c5555fa00f10f7d4fc3fff0200000000000000000000000ffffaaaa900b7fffffff500f0f0a0a0800a17cf33cc5005f5fff0ffd7ffd7fcffffcf
  | 5, 1 => 0xf0f0f0f1c71e830cc330cdffffeeeeb76fffffffffdabf050f050e38e17cf03ccf32aaaaf0ff42d017ff3d40f3cffffaaaa900b7fffffff500fffffafaf38f7ffffffff32eeeefefe67edbfffff6afbb00ffaaaa000b400afc0f000
  | 5, 2 => 0xff55ff55ffffeabac2bfaffaaaaffff4ad03ffffd40ffcffffffaafd2ffffffffffc3aa0055556ff4bff50140ffffffffffffffffffffffffffeeeeffff6ffdbfffff6afffffffaaaa900b7fffffff500000055556ff480000000aff
  | 5, 3 => 0xfafaa0aa800a17ff3fcc500ecececec276db7efbb6adabfffffaaaf10f7ffffffff02fffffffffffffffffffffff00ffaaaa000b400afc0f000f0f0f0f0e38e17cf33ccf3200000000000015450140500cccccccc276db32cab2acab
  | 5, 4 => 0xccffeeee276ff76fff6fdabf0f0f0f0e38e17cf33ccf32a0a0f0f0428017cf3140f30ffeeeeeeb76dbffffffadabaaaaffff6ff4bffffd40fff000055554ad000000000afcffffffaafd2feabafebfac35555ff00fd2ffd4fc3fffc3
  | 5, 5 => 0xf0fffafae38f57cfffcff32ff55ff55ffffffffc3fffff00005000400015450140f00fafaffffcada3fffffccffcfa005055e3d417f503c0f3efffffffffffffffffffffffccffeeee276fe22afe2f8abaaaaffff4ad03ffffd40ffc
  | 5, 6 => 0xdd004444b764bf6503f0dabfafaffffcada3fffffccffc050500001421c0000033001ccccfccc676db76fab6afabffffaaaa900b7fffffff500f5f5f0f0f7afd7cf33fff335555aa00b52ffd4fc3ff50355ffaaaa900b7d4fffff500
  | 5, 7 => 0xf0f0f0f1c71fd75cd735cdf5f5fef0f7afffcff3fffb3ff005555fff4bff503f0fffa0a0fff04a803fcff140ff0ffffaaff92db7fffffff53cfffffffffffffffffffffff00000000000000000000000ffffeeeeb76fffffffffdab
  | 5, 8 => 0xe4e4fff06fadbfcff36aff300ffffff6fffc00afc0faff0f0a0f0f1c70a830cc300cdf0f0a0a0800a17cf33cc500cccccccc276db76dab6adabf0f0f0f0e38e17cf33ccf325f5f0a0a900b6830cebf000ff55ff55ffffffffc3fffff
  | 5, 9 => 0xf0005050e38417c503c0f3205055f007d25e800c033ac3f5f5f5f5ffffd7cf33ffffff5fffafaf7afd7cffffff33f5f5f0f0f7afd7cf33fff33f0fffafae38f57cfffcff32cccccccc276db32cab2acabf0f0a0a0a10e17cf33cc502
  | 5, 10 => 0xaaaaffff4ad03ffffd40ffca0a0f5f56ff497cf3140fffffffeeeeb76fffffffffdabcccccccc276db76dab6adab5050f500ed2e954f03ccfc3fafaf0ffe3de17ff3fccf3efffffefef7effffffffffbbddddffccff6fff6febfffeb
  | 5, 11 => 0xffffffaafd2ffffffffffc3f5555050f7afd7c503fff33ff004444b764aab002b08ab0f0f0f0f3d75e830cc330cfaaffaaff02db42bafc0f03c5050f000e10e154f03ccf0255550000b52fc00002bf003ff55ff55ffffffffc3fffff
  | 5, 12 => 0xf0f0f0a0e10e17cf33ccf02eeeeccee276db3bcbf2acabafafffff5ef1fffffd73ffdffffffffffffffffffffffff050a000800a17cf03cc500ffffffaafd2ffffffffffc3f0505050e38e17c503ccf3200000000000000000000000
  | 5, 13 => 0xaaaaffff4ad03ffffd40ffcf0005050c28017c503c0f30f0f0f0f0e38e17cf33ccf32ff555555fffffff503fffff55000000b524800002b0003f0005050e38417c503c0f32fcfcfcfce7efb7efbbeefbb5555ff00fd2ffd4fc3fffc3
  | 5, 14 => 0xcccccccc276db32cab2acabf0f5f0f0e38f57cf33cff32f5f5faf0f38f7fcff3fff32ffffffaafd2ffffffffffc3fffffaaaf10f7ffffffff0200000000000000000000000f0a0f0f0c28017cf33c0f30fffffffffffffffffffffff
  | 5, 15 => 0x5fffafafbd7fe83afebf0cf00ffaaaa000b400afc0f0005555ee00b52ff90ec3bfc83ffffffffffffeabafebfaffffffffaafd2ffffffffffc3aaaa00ff02d002b03c0003c00ffaaaa000b400afc0f00055550000b52fc00002bf003
  | 6, 0 => 0xff005555fff4bff503f0ffff5f5ffa0fd2fffcff3fffc3aaaa0fff0ad02ab0fc000fcffddeeccb76fffffebffdabffffffffffffeabafebfaff0a0a0a0a00002830cc000000f0f0f0f1c71e830cc330cdf0f0a0f0828a17cf33cc530
  | 6, 1 => 0xfff0f5f5fffebfff33fcffff0f0f0f0e38e17cf33ccf32ec00545467e4b7e50360fbb5555ff00fd2ffd4fc3fffc3eeeeffff6ffdbfffff6afff050500001421c000003300111000000900000000090000fffffffffffffffffffffff
  | 6, 2 => 0xf0a0f0f0e38417cf33c0f320000000000001545014050000000000000015450140500fafaa0ff82da17ff3fcc53cafffafff1efbeabafc3f0fdaaaa55ff4ad03ff53d40ffcee0044442764bff50360dabf0f0f0f0c28a17cf33ccf30
  | 6, 3 => 0x5555ff00fd2ffd4fc3fffc3eeccdddd6ffdbbbcab2aefffffffffffffffffffffffffffffffffdadb7fffffffffc000055556ff480000000afff0005050e38417c503c0f32eeffffff6fffffffff6fffffff5fff5fffffffff3fffff
  | 6, 4 => 0xffff0fffbfffeab0febf0ff5555ff00fd2ffd4fc3fffc3ff005555fff4bff503f0fff5555ff55fffffd4fc3ffffff0005050e38417c503c0f32aaaaffff4ad03ffffd40ffcaaaaffff4ad03ffffd40ffccceeccee276db32cbf2acab
  | 6, 5 => 0xfffffffffffffffffffffffff55ff55ffffffffc3fffff111100009002400000950000000005502d00000000003cfafaffffebde3fffffccffefffffafad28b7ffffffff30ee44ff556ffdbfffc36afff50fffaaae10f554fffcff02
  | 6, 6 => 0xccccdddd6ffdb32cab2aeffaaaaffff4ad03ffffd40ffcffffeeffb7ffffffffffdbfa0a0f0f0638417cf3140f32000055556ff480000000aff4455ee00252ff10ec32fc83ffffffffffffeabafebfaffa0fffafa428b57cffd4ff30
  | 6, 7 => 0xfffffffffffffffffffffffffaafffffff4bffffff0fffaaaa00ff02d002b03c0003cf555ff50ffafffcfc3ffff300f0a0a0000a154f314c5005050f000e10e154f03ccf02ffffffffffffeabafebfaff050005001c20a80000300c1
  | 6, 8 => 0xaf0005551ef0aab000300fdf5f5fff0ffafffcff3ffff3eeeeccff27fdb3bcbf2acbff0f0f0f0c28a17cf33ccf30ffffffffffffeabafebfaff000055556ff480000000aff00005050638415450140f32f0f0f0f0e38e17cf33ccf32
  | 6, 9 => 0xff005555fff4bff503f0ffffff0f5f5fffebfff33fcfffffffffffffffeabafebfaffeeeeffff6ffdbfffff6afff0aaaafaf0850283afc000cc5f5f5f5fffffe830cebfaff00000f0008002800c0000c0f050f050e38e17cf03ccf32
  | 6, 10 => 0xcccceecc276dbf6feb6adabfffff0fff7ffd7ff3ffff3f00aa00aa000000003c00000ff005555fff4bff503f0fffa0000000000017c501405005555ff00fd2fe80ac2bfac3fffafffffffebffffffcffff0005555eff497c503c0fff
  | 6, 11 => 0xf5005550ffa4bfc503f0ff30f0f0f5f1ef1e830cc330fdffffffffffffeabafebfafff0005000e10417c503c0f02ffffffffdadb6abafebfafc33330033909240901495014eeeeeeee276dbbbeff2acab11111111d89240000095254
  | 6, 12 => 0x55550000b52fc00002bf003eeffeeff27fff3beff2fcbff0ffaaaa800b57cfffcf500f0f0f0f0e38e17cf33ccf32ff115555fff6fff503f5ffffffffffffffffbbeffbfefff0f0f0f0e7ae97cf33ccf33cccfcece276df32cef2bcab
  | 6, 13 => 0xfafafafae38e3fffffccf32f0faf0fae38e17cf3fccf325055fa00e10f554fc3cff020faf0faf1c71e830fc330cd0f050f051c71e830c0330cd00000000000015450140500f0f0f0f0e38e17cf33ccf3255555555ffffc00002bfaff
  | 6, 14 => 0xffaaaa000b400afc0f00000005050638400000000a32ff0f5f5ffff5fff5cff3fff00000000252480000000003fffffffffffffffffffffff0f0f0f0f1c71e830cc330cdfafffaffe3df57ffffcff3ef5f0f5f0ffaebfcf33fcff3
  | 6, 15 => 0x5555fa00f10f7d4fc3fff020000aa0000003d4fc140500fffafffffffebffffffcffff5f5fff0ffafffcff3ffff300000000000000000000000fff5fff5fffffffff3fffff55550000900b400002bf000f5f0f5f0ffaebfcf33fcff3
  | 7, 0 => 0xa0a0fff04a803fcff140ff0ffaafffffff4bffffff0fff000000000000154501405005050ff00e90e3d4fc3ccfc2ffffffffdadb7fffffffffc00000000000015450140500aaaa00aa000002b03c00000ffffaaff92db7fffffff53c
  | 7, 1 => 0xffaaffffdad03ffffff0ffcff55ff00fd2fffffc3fffc300000000000000000000000fffffafaf38f7ffffffff32faf0f5f5ebde3fff33ccffeaa0055554ad02ab00000afcffffffffdadb7fffffffffcfafafafae38e3fffffccf32
  | 7, 2 => 0x5500ff00fd24bd4fc3f0fc3ffffffaafd2ffffffffffc355005500fd24a80002b0ac3ffffffffffffffffffffffffffffffffffffffffffffffff55ff55ffffffffc3fffff5550f500fd2ebd4f03fcfc3aa00005502d002b0000003c
  | 7, 3 => 0xaaaa00ff02d002b03c0003cfffffffffbdf7fffffffffeaaaafafa42803ffffd40f305050f000e10e000a028ca02fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff50f555fffebfff03fcfff
  | 7, 4 => 0xffffaaaa900b7fffffff500ffaafffffff4bffffff0ffff5f5aaa0900b7fcff3ff50000f0a0a0000a000a300c000ffaafffffff4aabafeb0affff55aa00900b7fffc3ff5005555ff00d80b7d4fc3fffc0f0f0fff0eb8e3fcff3ccff2
  | 7, 5 => 0xffaafffffff4bffffff0fffaaaaaaaa00002abafc00000fffffffffffffffffffffffffffaaaab52fffffffff503ffa0f5f5fff4bfff33f0fffffffafaf9c7bffffffff5cdffffffeeff6ffffffffffebfffffffffffffffffffffff
  | 7, 6 => 0xff00000090002ab002b0000f0f0a0a0800a028a328c000fffffffffffffffffffffffffaaaaaa90003ffffff0500ffffffffffffeabafebfafffffffffffffffffffffffffaaaa55ff6ff482b03c00aff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 92 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 92 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 951 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 951 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 951 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 951 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 10 0) :: stateWiresD n (ids >>> 10)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 10 0) :: stateWiresS n (ids >>> 10)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 12 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 16
  | 6 => 265
  | 7 => 658
  | 8 => 271
  | 9 => 13
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xb11bdb7baa1f0bdb94577035907cde2965276d4b64db33bf64052e9e5800e3a053b0a2d340f972112ab4c61025beb6901fe3952f10a4c4840d8c445a0cca3278
  | 6, 0 => 0x26bd2d722554cb7b2506bd7c24f4e31b241d934523acc999232f8d6f231ed2ca22bfe61321ef7448218ab9fa20b6d16c208ad6f71d6388311d2e67211c866cca1c7d50e51af98aac1aa026e11a800cfa1a7621ae1a0339a819c87e3819bd6b5619a327f318d7a5ef183fd18d183d510b157a87e4149dbdfb1486977c1457a24413dda07512b4010611a722e91176bde111614ffe0ebb94940e2f11280e1b86440dbb7c320c5b3f400c1602680bd96eb70b9256320a33eef8097b244a0979196308c87f3d08c6927907756f5c066829e90641cbc4060ea4070546d4e30425aabe03a05b530207ef2c01f9d0e401e21a6a0164b52c0138ac99012cd39a011484c8
  | 6, 1 => 0x4483c76c446364a843312f5d43177fb642bda47140e917f3406b17813f06a8db3eb0b1da3e88c29f3e1406363ddbb5d13d5666663d02861c3bf041633bbdfa3f3b91ec243b653dbb3b2df99e3aded1123a9cdda33a96a10f39de84f1399cb21c395c2de238cda44a389a1c00387b11c2383c884f37ea9a4a3788f9e63725dc0036ca0a3d353e5abe32de056a3220f9fa31a2ea15315b969b3131c435304bfece2fb0e3eb2f84db582e698fb62d86e9d22c0913932b3df2ae2a90e0792a7dbc5d2a6b61242a65975d2a4f9a832a3a29d82a05236b29677c8f291e85f928eb16c028687856285562fc2805420927e7fc842755386f273c58fb271469c026f9ce3a
  | 6, 2 => 0x742a1754739490047225048371c99b31708015506fc4af2f6f3546b26eb93b606e3ab97d6df823236c0c08506b872e0c6b1ff3266a5de144688ec9e668763e92674b41986719d3096657884a64d6f556630aa0d862d8219e62a121d36187eb5e60e140b15f7df2f45ebcc88f5dc782455d37701d5c75f1265c5f69695ae1088659ff00a55966900f5927519958dd0f385857cace584f8e38576654355683ca44567b01ba55f7757a541aac6653d56f8e521615f65152ddd05085ff9f501213c54ed0e8384e70b7f34d3f6f4d4ca5bd8b4b5fc8794b2f7d184b2cc8f44adf19f94a9360694826130b4707c17745ecf75e45dde89545c5bdb74548614544e69770
  | 6, 3 => 0xdaf649ced9ce0a43d5c4644cd4a51f1dcf8b83b2cedf74a5cbe69b4bc26f75ddc1091217c0bb27cabf2e0c2ebd366c42bd10509cbcaa8974bc4cc7b1bb974e30b6ea31f2b443fe9eb2536edab18baf0daed9402faca7f892a73d601aa6b2ebaca5407afaa43d82a8a3a28cbea09c7c5e9ef69f359e80bd7e9b5590059aabe5bb99124af694916fd6943b82379169d3778fe3936d8fd6b8898f71a4c18f0dd28f8efd5c218de69aa98ccd730f8abd5c47898812068826c30687fa7ef68515d38c8484b6c58266db2580af1c648094de5f7f058baf7dcbe1297dc542da78fb8b3078e835257834c3c77770511177498a917744487e76d4eba27653352b7481af65
  | 6, 4 => 0xf4e6e661ee7258d2ecf4ddb2e9c453bae6aa2290e3785c0ee06e57e1e00f1eecddc84783
  | 7, 0 => 0xdb22c3a0cd5dd230c970ea40c51f0e90c18ba750bc14fd20b8ad0ed0b20270b0ae9daa00a9bb57a0a61ec200a448bfe0a3ba75e09fcc3120998f671095ced4b08ff05a508facc2e08c87f3d086fcdea080d9ecc079c6dbe076ca8b507538b61072b8fbc06d5952e069d839306931115066829e9062a64c905f4b6be05b46d4f05a9839f0538722e052b320004f27c6e04e120b904c9cdcd04bc78390469870f03a05b53038ed979038c13ee030e74a702df34f902bf725f02bb12e202b1e7b602af43b602a8b1740286d2bd0218019b0210f54d01c8edaf019d61e401986d0c0133703400fe0bba00e7463600bfe9160075e4c3006f4674002483ea00053e41
  | 7, 1 => 0x1fd811c61fc4db351fb48d941e6fda161e4bb9171e42d59d1e164d8a1d6063d91d1043301cd9d5571cadccc41c1b4f211c0f84c21bb5f8361b86f3c51b8667f21b6db82a1acd78dd1abab8251aa030a61a7a907b1a5bc94b19c44b9919269e71190d62d618b7cc6718780cfb1874ded017bf34b4178e88c9175808f016792ffd1666cf1b166030cc16577713165041cd1581e159153e33c3152e337514f44be614a27132146759381455064213db80c4137d159a13525e1412f79db512344f221217d218120d0f3e11bef239119b4df5115b86231145afce1105c6a51101aadf1050cf87104b6eaa10215d4f0f944e600f544ec70ed0b87e0ea00bde0ddfc2d8
  | 7, 2 => 0x2d36a8552c76e7bc2c5b9b5e2c46766c2c0bc31d2be83dee2bbc8b712b92157d2b4fb9e82aee3edf2a01efe629bec3c12931c029291bb89a28fb3b4428aeba1c2899f5ac28727a44285c4dd9283e128928370b7228124cda27e6f2c8278b7ca5278a8ea827848d5327658a0526cf67d326464a642604df5825fbf88525f71a8025e3487a25c8bcd825c807b925be996724dbb8c0249782d9248f15d7241e76af23e5f51023dc85f723d89a0723bd7fd6234cbabb2303c0fb2273fc40226f297822508b892238671a222530892206bbbd21aab8b821811b9d216f51192141864720ec656720e5525020b904b820a24590208cfc25205b4efb202c095d1ff03635
  | 7, 3 => 0x397b149c3927368d3926d0fb39170b0e38fe333737e6fc043734ec33370cfcf836ee023836e9b4de367e9fd23652973f3605e44435c4d8d83580e82b3521c3ed34f43fd534e232f434cc2cbc3416267d340361eb33b233f73300750432a3d4e2327d376f3233e70f3202a67731fa49f931e4291431cb1f3231b1172131aae3a531a26fa2316ec9ce3164e7e830cdbf4d30c2c5b130bb446530ba657c30b1fb2c3070eca33052d7e030437f8e2fc5c9d62fc3c1782f96fda92f890e292f30353c2eecde952ea36f902e8bd2fe2e669ccc2e51cea52e516d002e4893422e3cf7822e2d98992e17c79a2e10974f2dc2b55f2d9f33e42d8598e42d7813492d457aa5
  | 7, 4 => 0x4bf6ce9c4becba3f4bda97b44bcddd2b4bc883e84b5fc8794af7ca634abd17144a8dc97d4a4638e34a1cc89e49d8bf4949a2a2694969bd20495d7fa1495b22a549597aea49485ef2492d7257490a59da47b7d86d4711c5bb46d36b8c468b8dc1463687bd45cebaee449cab7f4483c76c446036eb444e344d4434ab20440e2e5c44019ca943d63269424d757f4238d4a841fd432741f4c3ec41add9084192373f404261af3fed202b3fe06fdc3fd65ae43f9cedd33f0b15ba3ed9253f3ea0d5ee3e4151ca3e22b2093db910c83d5666663d0d0d823c7613233c711df53c5ebc873c01a6cb3bc25cb53b8dcaae3b7ba0d23b56b80b3a9d51493a5f686b3a15bdcf
  | 7, 5 => 0x5ddd122b5dd98a345d8657255d414e7f5cb9cc0e5c8581a55c5e381e5c4423e25c35b7855c19f3645b75f5885b4f15a35b255c2c5ae63bb05a82492a5a3f1ea55a25d20559fde2ca59e968a859e5781759c5b10e597b1e44594ea5405821f3d65801c42a57e148c157bbc01057b36da457896fd05785f1eb578522c357655bba57070c4f56c64e4356b3893556a319c956650c995627727b55deb7e255d15a3455be50ef559a7529555b6abc549851f05463fdb55442c47554323c22541a0ac3537e628e533ce560531d9966529eb81251f84f4f51b9b56f50ffbcde502f3b1050163bdf4ea8df604d68f0c54d3931b74d3320ad4cdeec904cd089404c5c6bea
  | 7, 6 => 0x72378e61722e46e572226be572186c6170f2bb8470dfdc7e70abd6ca7047e4446ee49ddb6eaa4ae86e295eb96dff6f096dbdcfcb6d438a076cd6c8606cb680176c0ef7276b2975c86af397156ac05b686aab71546989a0f669840b4f69031bbb68e3348068dd93a06889e07368631a7e6861b2b667ba188f6748e19f669d7bca66991e53667c5d7c6604f7c46602c52a64e7d4c564cfb05664bc79c563e0daa3633cdcc762ec72d162ccf2c4627dd0fd625000bf62369c9161f528b4615a5d37614187b86107235260ad96c65fc444005fad25935faad75a5f7e12cc5f722f0b5f2c42f95ef28c9d5ea479365e91c3d35e861e9a5e7a48b85e1e3d015e050166
  | 7, 7 => 0x88cdd0f988a5e1be87c41d708774572287629a46868ac88b85caad4c85af0b43854b18bd8515d38c8511eb4f84e4bebb847a429d846045eb841b59318411c8bc840eb8c683bdb7d7838eca5c8338b34d8285c691821fca338141899c8114bdd580c26a0880b9fb457f0d5c5f7f05c65f7ec36c387e5e499c7e1f40d17e09bf007ded75287d86fec27caee35a7c8e66227c049b887b0f8c157af6e92c7aa4048c79804da5791d8ecf78e835257897571878860f8278645c80785591a87753c4ef771ff85176cf6a3a76501b82760eb67b75fda0f175a999bc759330d27567283f753b1e1e7516bf667514a6477497e3b5746f14e67415c86473a2ad457263b161
  | 7, 8 => 0xad3c9579acbe40f2abc4f88bab951a5aaafa63baa920185fa78f31a8a76b286fa7699ab9a75735b5a7149313a6f4aca9a651fbc7a637c91aa626a7f1a2d128c4a17419bfa13bc272a106e3f1a0b572eaa0649b209fdc26a59fa4c3b19f9a0f0a9ef5ef599ef5815a9e85bb699d94ea5e9d693aad9d3f32d69d2030b59d1992669c60dd669c5cfa4a9bab27c59abd2e659ab5ef7f9a3d755e9941015498f0df7497a2982a979656a2950e31d4950520b694b4569094916fd692581d02919a97cf90a7af9c8f9ae3e38f1371988ed7b53c8e4e612b8def5db18d4c72af8cc4c84d8c22799b8b7232308b4205528ac96ee18a6c67b389a8159288f93b3988ddddb1
  | 7, 9 => 0xdb8b9fa6db89aee9db640746d723b091d632cc66d4f9c91cd4d75b0cd42cda16d40fa247d409145fd3e1e6c1d3c8e790d22c0c31d0675f12cf5d67b2ce85770acdd1fc9ccd3d5fe9cd203388ca5cb037c9f3fa85c909674cc639282cc62dc337c627700cc57678aac506b13dc3f6374ac257be03c1e6d52bc18604b2c10ff2eac1091217c05b82abc023c9a6c0116838bfe8fc01be4a9776bd343ab3bc1796e1bbefa7a6b98de3f4b966b376b8f8d12bb89a4bd5b894dea5b88be143b8154242b7abe818b7a087e6b7599c14b739b4d9b72f2cf1b5179399b4acccbbb398956eb2e5cbcfb10fec96b0a24d24aff5c5edaf5fa4cfaef18a41ae0157b3adb2e3d5
  | 7, 10 => 0xffdf9f6afb32c630f9e8ef85f5ef83e5f3e928d1ee08d674eaeedd06e5fe8281e3a2571ce0ff7bf0e06c77bfded807ddde635fcddd99ddf7dc9a36badc3ecb7bdbdf2e83dbb46fdb
  | 8, 0 => 0x1aea0a4d1ab270b818f6971718d249fc1566e6f21472a59a14577e261398ef50133beb4813172ba71306919e127e0843121250461207000811aa665d1148f4dd1082a12f1023c85f0fd78a7a0f597a970f3ad1d20f0eb80d0e5a47ce0df8ccb50dd52f760dcb36fc0dc3730b0d82bce40d1f0d050ca67d530c96cc030c8c6ab90c773f860abeb7b10ab35a530a7b81a90a6e173a0a4627ff0a39349c0a332f510a2c15650a165c040958a757078e7200074f616d074f5184072b442106f8520306eb5efe069910f8068a0226053879fc05133d1404c06354048b09aa02b2e7c002aad2c5029f3d0301dbcf08012c952500e490f200e34df100ddf2a30028e6e6
  | 8, 1 => 0x3bef7fd43b6203c23ac240543a93fdb63a4adc8f3a3de66b39def1f939b9f00638e13390375cae6737599ab236b8da2f36749073357b370535758c3a353ad8eb351f28e7340a2dc3321af598315b8c383152d1b92f2a78582efb36e42ee480802ed6cecf2d3e919c2c76797b2c6412602b7606152b57d14a2adb030f2a7f57d22a4383fa2a03bd0c29c1469029bd37e22993b03c298a64c9294880552770017727335ae826e82b012629e4ba252c39f924ebbc022406283b23771c9922cbe4a5224ab5592192b39b217a73ff20fe59dd20413c611f714bb31f6c42e51f598dcd1f521a9e1e0615001d48f2521d12c60c1cb620801c4f9d401bfa5e071b7a5e6c
  | 8, 2 => 0x6fdeeb236fbcfbd86efb5b9c6ecdba586c3fb0cc6c2af9786c21c35c6bdfc9916bd100ab687be4eb670c27f9658d4dec649c97a1642c250c63e0daa3632cf898611f4c955f0070025ec4e5225e6fdd7c5d9313835c99a7b05a07587a57b36da457071c3856fefd6554b439e8547a381d52bb119b50f2b44d4fb656414f3dc68f4f23b3f54eca5aec4ddd2f934b8bd0864a225d60498946894982a83a490f85aa48729a874824f9f147fa03ff47aa8650465f8381460f73274518904744bce07c4424224d43ef3faf43cc67174273a13c4231548841f729fd41063c87404f1c0b403c12c63ef803273eaffdf93dc259163d421e443ceb48163c7335f03c554816
  | 8, 3 => 0xc541960cc51ebd74c1c961a3c1a17268beaa9bedbe46a967bda79e73bb314856ba193071ba0d321fb917cd8fb6e1f9a3b5f3d32aaec60e88ac0707d9abd1ae2fab24231ea854886da8249728a729c84aa641cd3da637c91aa250b03aa1798e489fe86e8d99601a5b98a02c33976cea5a92e93b1e920cf37f91d4f78c91b43b4190bff9e990bdf752904481bd8d6196138916220788e0c85d887d9a7e85a5fba68533b15684cb225e843c7a358338b34d82af41db8160916380bf2f29808328c38059a2527f3218677f19460a7e1a41d17ddf8e827d6c23487cd1c3137c5139427a72d59579eac4a4768084537433b9e774202eff73f2d574722f1a60706ee542
  | 8, 4 => 0xff86af3af4ea3e47f4d53b27f0c94cbfed235708e955a311dbed03a1cfe18f39cd75390ecd087d4bcb4cccc0cb0bf4d2caada87dc5abd254c57678aa
  | 9, 0 => 0xd292fa8ebe137c31b2f317faa11191f47b9511f563e0daa35e7a48b85c4f4d0e5c19f364586cdc5d3dd5d1c115d5932113753dcd
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0xb80a81460000000c8048800006e02a09180001c4354d430000138ca9806000046098054c00004e02a071800011816015300000b8caa006000075480250c00004e02a091800011936015300003b2601a86000037099450c00008e18a641800005c65480300002384a9286000076480250c000040328849800009d4601530000218ca21a6000020518054c00008aa300a980000c4650c5300001b04c02a6012075480251001902032862a000009c36015300703aa8022880060754c035100140eaa008a200381d510054400
  | 1 => 0x822004000027195400c00004c0b00a980001d51005430000210ca2126000047195200c00004e03209180000c5160153000013a2c02a6000073115450c00000f1300a980000dd26015300001b22c02a6000007918054c00006e32a40180000dc154543000010a6c02a60000078d8054c00008e18a201800011c654c0300000b80c81c6000005898054c00002c8b00a9800001d16015300000b80a81c6000075500450c00000002c82100001c8455143000002c2c02a60000300d4450c00002e0328a1800010526015300
  | 2 => 0x3aa4c02a6000036118054c00008e0b00a980000003200e2000023a4c02a6000005918054c00004e02a03180000c546015300000002c18040000410c0450c00004e32a20180000dc65500300000b80a8246000017518054c0000641b00a9800005946015300002380a81c6000020498054c00008a9300a980000d816015300001b80a80c6000015458054c00008e32a201800011c05406300000008208040000254d8054c00000f0b00a9800000005500200001b80a8a860000754c0350c00008e02a05180000c936015300
  | 3 => 0xb2641a86000041098054c0000861a88a180000484601530000000820244000076440150c0000409b00a98000040650c53000022a6c02a6000016098054c00002a9300a9800000036015200002128c02a6000037195100c00006e02a4a180000d926015300001082c02a60000001042008000064328629800001636015300000b24c02a6000000015410800006e02a0518000109410803000020a6c02a6000042458054c00008c1b00a980000dc0540e300003aa8c02a6000027058054c00006e1300a9800005c654c0300
  | 4 => 0x4c0044000000000400400000020a0510000000640c52000000084a1040000001180088000000004051000000006514200000002000c4000000019038800000002a0710000000654c020000000421004000000080018800000000c071000000046015200000006400c4000045458054c0000209300a9800005c0549430000000000000000041458054c00000019080100000c8460153000012a8c02a60000164d8054c000000328801000000032002200002328c02a60000000c932080000428b00a9800000060104200
  | 5 => 0x4c0aa4000000098038800000002c091000000006880200000008c82a400000000225080000002088a1000000006900200000008022840000000d510080000000b001100000001601520000000ca212400000000002840000001b02a9000000035500200000006a9a8400000001935080000003088a900000001000e200000002c81c4000000109048800000010007100000000000e100000006408040000000d84548000000200071000000065440200000000a90040000000980548000000218641000000065480200
  | 6 => 0x60980400000001901880000003004a9000000060049200000000c8a84000000081008800000022a0110000000600d520000000c010a400000001504880000000920310000000650c520000000ca8044000000016028800000002c82900000000541420000000c022a4000000048048800000000c091000000036080200000002c100400000001600880000003108a9000000036002200000008c1aa400000011545080000000000b08000000620c5200000000901c400000000a25080000002302a90000000164d4200
  | 7 => 0x70a840000000c5310800000019207100000001040e2000000080014400000009930080000001a26810000000415002000000084a08400000010d430800000010a40100000006241620000000862284000000180314800000012a031000000015454200000000b128400000011830080000003106a9000000006412200000004002440000000400488000000132031000000031440200000000a90a4000000019028800000020009100000003000a20000000601a84000000081028800000022a05100000002140e200
  | 8 => 0xca81c4000000184354800000002a6410000000058c0200000006001c4000000095200800000002c40900000000591520000000400a84000000118200800000002a031000000010480200000006298040000000c001880000003000b10000000068c020000000c62124000000015254800000032a801000000005454200000000d1904000000000410400000002a649000000010415200000000002420000000d8100800000012a0710000000600552000000020014400000008521080000000340a9000000041440200
  | 9 => 0x100c40000000d0350800000002a051000000025494200000002c82440000000950488000000328869000000004854200000000022820000000c904880000000820910000000315042000000040a00400000011540080000003088690000000000c8100000006a9004000000016100800000002c8010000000600c8200000002c9004000000040150800000002a6a9000000030114200000004ca2840000000c820080000002124010000000154c0200000006a81c400000018041480000002004a1000000046095200
  | 10 => 0xc41824000000104008800000003420100000006540a20000000c02124000000099054800000002a0b100000004640e2000000040014400000000625080000002126010000000414802000000082a08400000005825480000000aa01100000000280e20000000401284000000041100800000018a05100000000180a200000006a82440000000020388000000014031000000041406200000004ca0040000000c500880000001b04a9000000000006100000006002440000001003508000000300649000000003812200
  | 11 => 0x21a2000000085300800000002a01100000002100a200000004200440000000803508000000212051000000026402200000002aa004000000180210800000020003100000000588020000000050244000000002048800000002a60100000000585520000000c01a240000000843008000000308849000000026012200000004080c4000000115018800000020280100000006010d200000000b01c40000000c812080000000324a100000006500e20000000001802000000016314800000002c031000000020480200
  | 12 => 0x108200000000045440000000004a8800000000040100000000010020000000004244000000000248800000000085100000000002a200000000015440000000006a880000000000210000000002022000000000430400000002a4210000000204c0200000006012840000000d8028800000020a601000000005885200000006282440000000c900880000001a88a100000001548020000000820a84000000085008800000002a629000000042440200000002a80c4000000016054800000002c4210000000000c4100
  | 13 => 0x4110000000001a2200000000015040000000006088000000000c51000000000210200000000020440000000000a08000000001051000000000128200000000012040000000006488000000000d4100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 51 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x180200030080602008140803010040000
  | 6, 0 => 0x11084401f0f0683a1c0d86832160c0542e1609854281309044200f07034180b050241007
  | 6, 1 => 0x1e0ec74391c0dc6c2e1a8d0660e190746230178b84c2d160ac54291409c4c1d128344823
  | 6, 2 => 0x1c870382b288b8a04f27134984b251249047188a88c452210c8441200fc543e1c88c4e3d
  | 6, 3 => 0x2e16c2e3e0c93c484c2d13c360f07164720d2c01090572a0ac7a562a920aa4c2a0eca652
  | 6, 4 => 0x819c4e590401c2e6632820bc64318683a621e858c02b099843e602f94c5a2e2f14c305d
  | 6, 5 => 0x39d8d8751c9b0324c3a1cc4e16391c87c7138164de12371b4826c1c9ac746a130d4d268
  | 6, 6 => 0x2f039088329981041b4085500531c858fe131601ca67e3e9f0907b3d0c0f2783b9145c27
  | 6, 7 => 0x4622c84081a87d1418072241e4f068e4aa882a21c6c1c258c10c2a428c8724b080c4560d
  | 6, 8 => 0x3d3623d1c3d18a347435
  | 7, 0 => 0x512994a8b5228d168b5128512a045a7ce89e4ea71169b4d26530974b22d2a9449a492290
  | 7, 1 => 0x45ae570915bad96a8b5a2cd2cb258ab9609557a40e8a245ab95aac55a40e8aa3a2a550a7
  | 7, 2 => 0x6733598cb512b5947464a2d90c763315168b6230d847460b0168bd5fa817cbd5e2ed52ba
  | 7, 3 => 0x3a379a6d86eb11b8db51369b2c36c35d68cd692a5acd56a289a6b46933116d1683299e74
  | 7, 4 => 0x3a3b5d8a575ba9a6e974395ce8b71b9992e56f9d1bcb445a2dc8c371a2dc4a270b8116df
  | 7, 5 => 0x5fbf9d8fd7e3edf4f97c3b1d6f77b3d5e8f3793c5a08b45bc158c745bbd168b743a9a0ee
  | 7, 6 => 0x5a43522968642d169681c29688f84afe110745c1916b945a89f67482c12068b8140600ff
  | 7, 7 => 0x4847d171e8ea52391b8d22e33188bad0b8a28b45629137344a22b48843d16b245b5d650e
  | 7, 8 => 0x5a4ba548b6022e5b2c95ca952b4604a65127934064aa245c80e89c92406468b912564320
  | 7, 9 => 0x9c28a6ec45a1d26d359a22d16a46a42a448b99a4264bc482d145319730517304ccbd312d
  | 7, 10 => 0xa328a8b3f57d1170c3a1d0a830fa04fc3c945c4fa7b3c48a52767466b34e890634ea730a
  | 7, 11 => 0xa847a9e74733c2954e45a2d20cc72536994b65529489088ac5ad496eb5a82a8a451d2111
  | 7, 12 => 0xab556a9536f9d1bc8b484a9172579549173d63b61ae8b77289d8d488d469ceb4822d68d2
  | 7, 13 => 0xb2afec890b1beec561b0459ed5faf5751711ae209a0ed5a2ceb75aacba117533a5611757
  | 7, 14 => 0x9da418b738ddca0971acad169707628988deacdbedd6db625ad76a5a5a69f65b43b6cf66
  | 7, 15 => 0x972b170b412a9936e84b9d2ed2a8da2d689fb054949444b241fc8bbac0640dbba2692d4e
  | 7, 16 => 0x814468ad8a18fef6ad65cf182cc5ea8968c5a1c2916f259deaf378515dd168245a2d68a5
  | 7, 17 => 0x45c0de157a9a2dcb4abfbaac6829ea2d931e9ed39a68b5150db6e3bf528e97d45a2ef949
  | 7, 18 => 0x514b4e89c5a30117594aa2ed185b3c551784c1a2d1782b2a46794ac0cef01064b4094495
  | 7, 19 => 0xc622d16c34822d178b45d04e8cd5c25190c6c559d88bcc4a7dfc8bc4316048bc3e1ae767
  | 7, 20 => 0x18b91c85ca0511c7b4de4ee73391178e65a2f1add
  | 8, 0 => 0x62cc20ea862aa3289ecc65f2d63ca22d8b96a22a1648bcad128995ca64d510a45a2e8992
  | 8, 1 => 0x45e032ea8cdcdf3f9ecdd13379d9ba79659cce65f279b45aa13d9745e532f44982a33599
  | 8, 2 => 0xcbe8d519ccba2f44c5cbe7d65a145d1289a1ca66f3963cc6720eb24f4293d80cfb174194
  | 8, 3 => 0x62e9b4d444f41f25a5ce22f4a9e45ac9168b62b15519ace27b35a4cde5f37a3d0c1f2b94
  | 8, 4 => 0xcc2791744ce22e899b83ea13d95d2e59168b62e532fa7cdc2916a8b1a2e61a6596933993
  | 8, 5 => 0x45e5f47075465f4f9f5422d6594cbea917945441eff6345e4b36a8ca27b52b2cbe7260a8
  | 8, 6 => 0x9be518a8bb1d8d8b96b1eab2f44cde5551acd3315168b45e5d8ba55966b5744bfe69169e
  | 8, 7 => 0xca65d8aa845d132792cb27aff97a222f2994cdb172944d522ec7a1d66020f6345a7b399b
  | 8, 8 => 0x65d508bca2a33197b1b1729949bb158ac5
  | 9, 0 => 0x8b45a2d168b45a2d168b45a2d168b
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 11 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_126 roots_126 9 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 9 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_127 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_127 == dom_127) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_127 goalM u ys) : RunD dom_127 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_127 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 9 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 9 0 = true)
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
private theorem z5_144 : ∀ i, 144 ≤ i → i < 156 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 12 144 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 156 → Z 5 i = true := (range_split (range_split (range_split z5_0 z5_16) (range_split z5_32 (range_split z5_48 z5_64))) (range_split (range_split z5_80 z5_96) (range_split z5_112 (range_split z5_128 z5_144))))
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
private theorem z6_848 : ∀ i, 848 ≤ i → i < 864 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 848 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_864 : ∀ i, 864 ≤ i → i < 871 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 7 864 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 871 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split z6_48 (range_split z6_64 z6_80))) (range_split (range_split z6_96 (range_split z6_112 z6_128)) (range_split (range_split z6_144 z6_160) (range_split z6_176 z6_192)))) (range_split (range_split (range_split z6_208 (range_split z6_224 z6_240)) (range_split (range_split z6_256 z6_272) (range_split z6_288 z6_304))) (range_split (range_split z6_320 (range_split z6_336 z6_352)) (range_split (range_split z6_368 z6_384) (range_split z6_400 z6_416))))) (range_split (range_split (range_split (range_split z6_432 (range_split z6_448 z6_464)) (range_split (range_split z6_480 z6_496) (range_split z6_512 z6_528))) (range_split (range_split z6_544 (range_split z6_560 z6_576)) (range_split (range_split z6_592 z6_608) (range_split z6_624 z6_640)))) (range_split (range_split (range_split z6_656 (range_split z6_672 z6_688)) (range_split (range_split z6_704 z6_720) (range_split z6_736 z6_752))) (range_split (range_split z6_768 (range_split z6_784 z6_800)) (range_split (range_split z6_816 z6_832) (range_split z6_848 z6_864))))))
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
private theorem z7_528 : ∀ i, 528 ≤ i → i < 544 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 528 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_544 : ∀ i, 544 ≤ i → i < 560 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 544 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_560 : ∀ i, 560 ≤ i → i < 576 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 560 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_576 : ∀ i, 576 ≤ i → i < 592 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 576 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_592 : ∀ i, 592 ≤ i → i < 608 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 592 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_608 : ∀ i, 608 ≤ i → i < 624 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 608 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_624 : ∀ i, 624 ≤ i → i < 640 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 624 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_640 : ∀ i, 640 ≤ i → i < 656 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 640 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_656 : ∀ i, 656 ≤ i → i < 672 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 656 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_672 : ∀ i, 672 ≤ i → i < 688 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 672 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_688 : ∀ i, 688 ≤ i → i < 704 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 688 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_704 : ∀ i, 704 ≤ i → i < 720 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 704 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_720 : ∀ i, 720 ≤ i → i < 736 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 720 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_736 : ∀ i, 736 ≤ i → i < 752 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 736 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_752 : ∀ i, 752 ≤ i → i < 768 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 752 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_768 : ∀ i, 768 ≤ i → i < 784 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 768 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_784 : ∀ i, 784 ≤ i → i < 800 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 784 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_800 : ∀ i, 800 ≤ i → i < 816 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 800 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_816 : ∀ i, 816 ≤ i → i < 832 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 816 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_832 : ∀ i, 832 ≤ i → i < 848 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 832 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_848 : ∀ i, 848 ≤ i → i < 864 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 848 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_864 : ∀ i, 864 ≤ i → i < 880 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 864 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_880 : ∀ i, 880 ≤ i → i < 896 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 880 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_896 : ∀ i, 896 ≤ i → i < 912 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 896 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_912 : ∀ i, 912 ≤ i → i < 928 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 912 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_928 : ∀ i, 928 ≤ i → i < 944 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 928 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_944 : ∀ i, 944 ≤ i → i < 960 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 944 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_960 : ∀ i, 960 ≤ i → i < 976 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 960 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_976 : ∀ i, 976 ≤ i → i < 992 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 976 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_992 : ∀ i, 992 ≤ i → i < 1008 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 992 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1008 : ∀ i, 1008 ≤ i → i < 1024 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1008 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1024 : ∀ i, 1024 ≤ i → i < 1040 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1024 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1040 : ∀ i, 1040 ≤ i → i < 1056 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1040 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1056 : ∀ i, 1056 ≤ i → i < 1072 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1056 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1072 : ∀ i, 1072 ≤ i → i < 1088 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1072 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1088 : ∀ i, 1088 ≤ i → i < 1104 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1088 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1104 : ∀ i, 1104 ≤ i → i < 1120 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1104 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1120 : ∀ i, 1120 ≤ i → i < 1136 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1120 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1136 : ∀ i, 1136 ≤ i → i < 1152 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1136 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1152 : ∀ i, 1152 ≤ i → i < 1168 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1152 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1168 : ∀ i, 1168 ≤ i → i < 1184 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1168 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1184 : ∀ i, 1184 ≤ i → i < 1200 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1184 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1200 : ∀ i, 1200 ≤ i → i < 1216 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1200 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1216 : ∀ i, 1216 ≤ i → i < 1232 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1216 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1232 : ∀ i, 1232 ≤ i → i < 1248 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1232 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1248 : ∀ i, 1248 ≤ i → i < 1264 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1248 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1264 : ∀ i, 1264 ≤ i → i < 1280 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1264 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1280 : ∀ i, 1280 ≤ i → i < 1296 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1280 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1296 : ∀ i, 1296 ≤ i → i < 1312 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1296 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1312 : ∀ i, 1312 ≤ i → i < 1328 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1312 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1328 : ∀ i, 1328 ≤ i → i < 1344 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1328 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1344 : ∀ i, 1344 ≤ i → i < 1360 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1344 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1360 : ∀ i, 1360 ≤ i → i < 1376 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1360 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1376 : ∀ i, 1376 ≤ i → i < 1392 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1376 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1392 : ∀ i, 1392 ≤ i → i < 1408 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1392 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1408 : ∀ i, 1408 ≤ i → i < 1424 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1408 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1424 : ∀ i, 1424 ≤ i → i < 1440 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1424 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1440 : ∀ i, 1440 ≤ i → i < 1456 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1440 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1456 : ∀ i, 1456 ≤ i → i < 1472 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1456 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1472 : ∀ i, 1472 ≤ i → i < 1488 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1472 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1488 : ∀ i, 1488 ≤ i → i < 1504 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1488 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1504 : ∀ i, 1504 ≤ i → i < 1520 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1504 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1520 : ∀ i, 1520 ≤ i → i < 1536 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1520 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1536 : ∀ i, 1536 ≤ i → i < 1552 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1536 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1552 : ∀ i, 1552 ≤ i → i < 1568 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1552 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1568 : ∀ i, 1568 ≤ i → i < 1584 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1568 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1584 : ∀ i, 1584 ≤ i → i < 1600 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1584 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1600 : ∀ i, 1600 ≤ i → i < 1616 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1600 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1616 : ∀ i, 1616 ≤ i → i < 1632 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1616 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1632 : ∀ i, 1632 ≤ i → i < 1648 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1632 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1648 : ∀ i, 1648 ≤ i → i < 1664 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1648 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1664 : ∀ i, 1664 ≤ i → i < 1672 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 8 1664 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 1672 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split z7_48 (range_split z7_64 z7_80))) (range_split (range_split z7_96 (range_split z7_112 z7_128)) (range_split (range_split z7_144 z7_160) (range_split z7_176 z7_192)))) (range_split (range_split (range_split z7_208 (range_split z7_224 z7_240)) (range_split z7_256 (range_split z7_272 z7_288))) (range_split (range_split z7_304 (range_split z7_320 z7_336)) (range_split (range_split z7_352 z7_368) (range_split z7_384 z7_400))))) (range_split (range_split (range_split (range_split z7_416 (range_split z7_432 z7_448)) (range_split z7_464 (range_split z7_480 z7_496))) (range_split (range_split z7_512 (range_split z7_528 z7_544)) (range_split (range_split z7_560 z7_576) (range_split z7_592 z7_608)))) (range_split (range_split (range_split z7_624 (range_split z7_640 z7_656)) (range_split z7_672 (range_split z7_688 z7_704))) (range_split (range_split z7_720 (range_split z7_736 z7_752)) (range_split (range_split z7_768 z7_784) (range_split z7_800 z7_816)))))) (range_split (range_split (range_split (range_split (range_split z7_832 (range_split z7_848 z7_864)) (range_split z7_880 (range_split z7_896 z7_912))) (range_split (range_split z7_928 (range_split z7_944 z7_960)) (range_split (range_split z7_976 z7_992) (range_split z7_1008 z7_1024)))) (range_split (range_split (range_split z7_1040 (range_split z7_1056 z7_1072)) (range_split z7_1088 (range_split z7_1104 z7_1120))) (range_split (range_split z7_1136 (range_split z7_1152 z7_1168)) (range_split (range_split z7_1184 z7_1200) (range_split z7_1216 z7_1232))))) (range_split (range_split (range_split (range_split z7_1248 (range_split z7_1264 z7_1280)) (range_split z7_1296 (range_split z7_1312 z7_1328))) (range_split (range_split z7_1344 (range_split z7_1360 z7_1376)) (range_split (range_split z7_1392 z7_1408) (range_split z7_1424 z7_1440)))) (range_split (range_split (range_split z7_1456 (range_split z7_1472 z7_1488)) (range_split (range_split z7_1504 z7_1520) (range_split z7_1536 z7_1552))) (range_split (range_split z7_1568 (range_split z7_1584 z7_1600)) (range_split (range_split z7_1616 z7_1632) (range_split z7_1648 z7_1664)))))))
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
private theorem z8_448 : ∀ i, 448 ≤ i → i < 464 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 448 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_464 : ∀ i, 464 ≤ i → i < 480 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 464 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_480 : ∀ i, 480 ≤ i → i < 496 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 480 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_496 : ∀ i, 496 ≤ i → i < 512 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 496 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_512 : ∀ i, 512 ≤ i → i < 528 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 512 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_528 : ∀ i, 528 ≤ i → i < 544 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 528 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_544 : ∀ i, 544 ≤ i → i < 560 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 544 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_560 : ∀ i, 560 ≤ i → i < 576 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 560 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_576 : ∀ i, 576 ≤ i → i < 592 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 576 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_592 : ∀ i, 592 ≤ i → i < 608 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 592 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_608 : ∀ i, 608 ≤ i → i < 612 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 4 608 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 612 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 z8_48)) (range_split (range_split z8_64 z8_80) (range_split z8_96 (range_split z8_112 z8_128)))) (range_split (range_split (range_split z8_144 z8_160) (range_split z8_176 (range_split z8_192 z8_208))) (range_split (range_split z8_224 z8_240) (range_split z8_256 (range_split z8_272 z8_288))))) (range_split (range_split (range_split (range_split z8_304 z8_320) (range_split z8_336 (range_split z8_352 z8_368))) (range_split (range_split z8_384 z8_400) (range_split z8_416 (range_split z8_432 z8_448)))) (range_split (range_split (range_split z8_464 z8_480) (range_split z8_496 (range_split z8_512 z8_528))) (range_split (range_split z8_544 z8_560) (range_split z8_576 (range_split z8_592 z8_608))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 30 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 14 16 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 30 → Z 9 i = true := (range_split z9_0 z9_16)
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

def target (x : Fin 7 → Bool) : Bool := (340282061496063241557004156449631240192 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 3]⟩, ⟨.and, [7, 1]⟩, ⟨.or, [6, 8]⟩, ⟨.and, [6, 3]⟩, ⟨.or, [0, 4]⟩, ⟨.and, [10, 11]⟩, ⟨.or, [5, 12]⟩, ⟨.and, [9, 13]⟩, ⟨.and, [6, 4]⟩, ⟨.or, [2, 15]⟩, ⟨.and, [14, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_102264__k11_aux

theorem PEqualNP.Outside.V_meta_102264__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282061496063241557004156449631240192 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282061496063241557004156449631240192 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_102264__k11_aux.upper, PEqualNP.Outside.V_meta_102264__k11_aux.lower⟩
