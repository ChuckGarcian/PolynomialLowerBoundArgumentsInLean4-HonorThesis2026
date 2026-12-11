MAIN = Main_Report

DEPS = $(shell find Chapters 00_Intro_Pages Appendices -name '*.tex' | sed 's/ /\\ /g') \
  ref.bib

# MetaPost figures
MPFILES  = $(shell find Figures -name '*.mp')
MPSTAMPS = $(MPFILES:.mp=.mpdone)

all: $(MAIN).pdf

# Run mpost on each .mp file when it changes
%.mpdone: %.mp
	cd $(dir $<) && mpost -interaction=nonstopmode $(notdir $<)
	touch $@

$(MAIN).pdf: $(MAIN).tex $(DEPS) $(MPSTAMPS)
	pdflatex -interaction=nonstopmode $(MAIN)
	biber $(MAIN)
	pdflatex -interaction=nonstopmode $(MAIN)
	pdflatex -interaction=nonstopmode $(MAIN)

clean:
	rm -f *.aux *.bbl *.blg *.log *.out *.toc *.lof *.lot *.bcf *.run.xml */*.aux
	rm -f Figures/*.mps Figures/*.mpdone Figures/*.log Figures/*.mpx

.PHONY: all clean