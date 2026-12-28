during the writing and development of this thesis, LLM's where used in the following way: 

- Concerning code base, explicit read and write of code by ai was expressely avoided. Instead, use was accessed in a tirtiary manner primarly through llm driven search tools like https://leansearch.net/ [give paper link], https://www.leanexplore.com/,  and matlass [link]; in other cases, chatgpt or gemini (via google search) where used for 

In regards to the writing proofs, chatgpt or gemini (via google search) where used for the purposes of finding 

- found [Gopalan, section 2.2, proposition 2.12, page](https://sites.cc.gatech.edu/people/home/parik/RESEARCH/thesis.pdf).

- three subtype coercion statements, to soften the burden of type dependent programming, where generated completetly by chatgpt in vectorspace.lean 'coe_esymm_basis', 'coe_symm_mln_basis', this is the only place where an LLM was explictily used to generate code. All other usage pertained to "no read, no write qeuries." meaning, llm was not queired explicitly with code but rahter treated as a way to find theorems, whenever the alternative (manual searh) proved unfruitfull.

- Chatgpt astra was used to find example lean4 submodule/vector basis implementation as a matter of reference for the author during development.

-- Chatgpt astra was used to find other impelementations